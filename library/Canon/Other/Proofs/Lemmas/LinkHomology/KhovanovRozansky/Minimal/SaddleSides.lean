import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Circles
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Rotation

/-!
# A side with two arcs inside

On a diagram with no crossing and no mark inside a least replacement, arcs inside and outside
alternate along each edge and circle with more than one mark, and all its marks have an end inside.
So two such replacements with their two arcs inside on the same edges or circles mark the diagram
alike, and turning the circles takes the arcs inside of one to those of the other.

## Main definitions

* `DiagramMatching.IsArcSide`: such a side of a least replacement.

## Main results

* `LinkMarking.exists_relabelling_of_alternating`;
* `DiagramMatching.IsArcSide.exists_relabelling`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

namespace LinkMarking

variable {μ : LinkMarking D}

/-- The marks of an edge of the diagram. -/
lemma card_toMark_inl {y : Fin D.numCrossings × Fin 4}
    (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) :
    Nat.card {m // μ.toMark m = .inl ⟨y, hy⟩} = μ.edgeMarks ⟨.inl y, hy⟩ := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun k : Fin (μ.edgeMarks ⟨.inl y, hy⟩) =>
      (⟨.inl ⟨⟨.inl y, hy⟩, k⟩, rfl⟩ : {m // μ.toMark m = .inl ⟨y, hy⟩}))
    ⟨fun k l h => ?_, ?_⟩)).symm.trans (Nat.card_fin _)
  · exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).2
  · rintro ⟨⟨⟨z | i, hz⟩, k⟩ | ⟨f, k⟩, h⟩
    · obtain rfl : z = y := congrArg Subtype.val (Sum.inl.inj h)
      exact ⟨k, rfl⟩
    · exact i.elim0
    · exact absurd h Sum.inr_ne_inl

/-- The marks of a circle of the diagram. -/
lemma card_toMark_inr (f : Fin D.numFreeCircles) :
    Nat.card {m // μ.toMark m = .inr f} = μ.circleMarks f := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun k : Fin (μ.circleMarks f) =>
      (⟨.inr ⟨f, k⟩, rfl⟩ : {m // μ.toMark m = .inr f}))
    ⟨fun k l h => ?_, ?_⟩)).symm.trans (Nat.card_fin _)
  · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg Subtype.val h))).2
  · rintro ⟨⟨⟨z | i, hz⟩, k⟩ | ⟨g, k⟩, h⟩
    · exact absurd h Sum.inl_ne_inr
    · exact i.elim0
    · obtain rfl : g = f := Sum.inr.inj h
      exact ⟨k, rfl⟩

/-- A marking is given by the numbers of its marks on the edges and circles. -/
lemma eq_of_card_toMark {ν : LinkMarking D}
    (h : ∀ κ, Nat.card {m // μ.toMark m = κ} = Nat.card {m // ν.toMark m = κ}) : μ = ν := by
  have he : μ.edgeMarks = ν.edgeMarks := by
    funext x
    obtain ⟨y | i, hy⟩ := x
    · rw [← card_toMark_inl hy, ← card_toMark_inl hy, h]
    · exact i.elim0
  have hc : μ.circleMarks = ν.circleMarks := by
    funext f
    exact (card_toMark_inr f).symm.trans ((h _).trans (card_toMark_inr f))
  obtain ⟨a, b, c⟩ := μ
  obtain ⟨a', b', c'⟩ := ν
  obtain rfl : a = a' := he
  obtain rfl : b = b' := hc
  rfl

/-- A mark with another on its edge or circle is at an arc between two different marks. -/
lemma exists_arc_of_ne {m l : μ.InternalMark} (h : μ.toMark l = μ.toMark m) (hne : l ≠ m) :
    ∃ j a b, μ.arcs.get j = (X b, X a) ∧ a ≠ b ∧ (m = a ∨ m = b) := by
  rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
  rotate_left
  · exact i.elim0
  · obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := .inr ⟨f, k⟩) trivial
    refine ⟨j, _, _, hj, fun e => ?_, .inl rfl⟩
    have hk : (k : ℕ) = ((k : ℕ) + 1) % μ.circleMarks f :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)
    rcases l with ⟨⟨z | i, hz⟩, i'⟩ | ⟨g, i'⟩
    · exact Sum.inl_ne_inr h
    · exact i.elim0
    · obtain rfl : g = f := Sum.inr.inj h
      have : (i' : ℕ) ≠ k := fun e => hne (by rw [Fin.ext e])
      have := i'.2
      have := k.2
      rcases Nat.lt_or_ge ((k : ℕ) + 1) (μ.circleMarks g) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hk
        omega
      · rw [show (k : ℕ) + 1 = μ.circleMarks g by omega, Nat.mod_self] at hk
        omega
  rcases l with ⟨⟨z | i, hz⟩, i'⟩ | ⟨g, i'⟩
  · obtain rfl : z = y := congrArg Subtype.val (Sum.inl.inj h)
    have : (i' : ℕ) ≠ k := fun e => hne (by rw [Fin.ext e])
    by_cases hk : (k : ℕ) = 0
    · have := i'.2
      obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark
        (m := .inl ⟨⟨.inl z, hy⟩, ⟨1, show 1 < μ.edgeMarks ⟨.inl z, hy⟩ by omega⟩⟩) one_ne_zero
      refine ⟨j, _, _, hj, fun e => ?_, .inl ?_⟩
      · exact Nat.zero_ne_one (congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2))
      · exact congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext hk)
    · obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := .inl ⟨⟨.inl z, hy⟩, k⟩) hk
      refine ⟨j, _, _, hj, fun e => ?_, .inr rfl⟩
      have : (k : ℕ) - 1 = k := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2)
      omega
  · exact i.elim0
  · exact absurd h Sum.inr_ne_inl

/-- Two alternating properties of the marks that agree at the first mark of each edge correspond
after turning circles. -/
theorem exists_relabelling_of_alternating {ν : LinkMarking D} (e : μ = ν)
    (hμ : ∀ k, 0 < μ.circleMarks k) (P : μ.InternalMark → Prop) (Q : ν.InternalMark → Prop)
    (hP : ∀ j a b, μ.arcs.get j = (X b, X a) →
      (P a → a ≠ b) ∧ (a ≠ b → (P b ↔ ¬P a)))
    (hQ : ∀ j a b, ν.arcs.get j = (X b, X a) →
      (Q a → a ≠ b) ∧ (a ≠ b → (Q b ↔ ¬Q a)))
    (hfirst : ∀ y (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true),
      P (.inl ⟨⟨.inl y, hy⟩, ⟨0, μ.edgeMarks_pos_of_link _⟩⟩) ↔
        Q (.inl ⟨⟨.inl y, hy⟩, ⟨0, ν.edgeMarks_pos_of_link _⟩⟩)) :
    ∃ R : Marking.Relabelling μ ν,
      Follows R D.identityRelabelling ∧ ∀ m, Q (R.mark m) ↔ P m := by
  classical
  subst e
  let first : Fin D.numFreeCircles → μ.InternalMark := fun f => .inr ⟨f, ⟨0, hμ f⟩⟩
  let r : Fin D.numFreeCircles → ℕ := fun f => if P (first f) ↔ Q (first f) then 0 else 1
  refine ⟨μ.rotation r hμ, μ.follows_rotation r hμ, fun m => ?_⟩
  change Q (μ.rotateMarks r m) ↔ P m
  rcases m with ⟨⟨y | i, hy⟩, k, hk⟩ | ⟨f, k, hk⟩
  rotate_left
  · exact i.elim0
  · induction k with
    | zero =>
      by_cases h : P (first f) ↔ Q (first f)
      · have hr : r f = 0 := if_pos h
        have : μ.rotateMarks r (first f) = first f :=
          (μ.rotateMarks_inr r f _).trans (congrArg (fun i => Sum.inr (Sigma.mk f i)) (Fin.ext (by
            show (0 + r f) % μ.circleMarks f = 0
            rw [hr, Nat.zero_mod])))
        exact (Iff.of_eq (congrArg Q this)).trans h.symm
      · have hr : r f = 1 := if_neg h
        have e : μ.rotateMarks r (first f) = μ.neighbour (first f) :=
          (μ.rotateMarks_inr r f _).trans (congrArg (fun i => Sum.inr (Sigma.mk f i)) (Fin.ext (by
            show (0 + r f) % μ.circleMarks f = (0 + 1) % μ.circleMarks f
            rw [hr])))
        obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := first f) trivial
        have hne : first f ≠ μ.neighbour (first f) := fun e' =>
          h (iff_of_false (fun hp => (hP j _ _ hj).1 hp e') fun hq => (hQ j _ _ hj).1 hq e')
        refine (Iff.of_eq (congrArg Q e)).trans (((hQ j _ _ hj).2 hne).trans ?_)
        change ¬Q (first f) ↔ P (first f)
        tauto
    | succ k ih =>
      have hk' := Nat.lt_of_succ_lt hk
      let a : μ.InternalMark := .inr ⟨f, ⟨k, hk'⟩⟩
      have hb : μ.neighbour a = .inr ⟨f, ⟨k + 1, hk⟩⟩ :=
        congrArg (fun i => Sum.inr (Sigma.mk f i)) (Fin.ext (Nat.mod_eq_of_lt hk))
      have hne : a ≠ μ.neighbour a := fun e => by
        rw [hb] at e
        exact k.succ_ne_self
          (congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)).symm
      rw [← hb, ← μ.neighbour_rotateMarks]
      obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := a) trivial
      obtain ⟨i, hi⟩ := μ.exists_get_eq_arcOfMark (m := μ.rotateMarks r a)
        ((μ.hasArc_rotateMarks r a).2 trivial)
      have hne' : μ.rotateMarks r a ≠ μ.neighbour (μ.rotateMarks r a) := fun e => by
        rw [μ.neighbour_rotateMarks] at e
        exact hne ((μ.rotateMarks r).injective e)
      exact ((hQ i (μ.rotateMarks r a) _ hi).2 hne').trans
        ((not_congr (ih hk')).trans ((hP j a _ hj).2 hne).symm)
  · induction k with
    | zero => exact (hfirst y hy).symm
    | succ k ih =>
      obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := .inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩)
        (Nat.succ_ne_zero k)
      have hne : (.inl ⟨⟨.inl y, hy⟩, ⟨k, Nat.lt_of_succ_lt hk⟩⟩ : μ.InternalMark) ≠
          .inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩ := fun e => k.succ_ne_self
        (congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2)).symm
      have hP' := (hP j _ _ hj).2 hne
      have hQ' := (hQ j _ _ hj).2 hne
      exact hQ'.trans ((not_congr (ih (Nat.lt_of_succ_lt hk))).trans hP'.symm)

end LinkMarking

namespace DiagramMatching

variable (L : DiagramMatching D D')

/-- An arc is inside when the mark at its tail has an end inside at which a strand runs out. -/
lemma arcs_eq_none_iff_tail {j : Fin L.marking.arcs.length} {a b : L.marking.InternalMark}
    (e : L.marking.arcs.get j = (X b, X a)) : L.arcs j = none ↔ L.IsInnerAt a false := by
  refine ⟨fun hj => ⟨.inr (j, false), hj, congrArg Prod.snd e, rfl⟩, ?_⟩
  rintro ⟨e', he', hv, hin⟩
  obtain rfl := (L.marking.existsUnique_end L.circleMarks_pos a false).unique
    (y₂ := .inr (j, false)) ⟨hv, hin⟩ ⟨congrArg Prod.snd e, rfl⟩
  exact he'

/-- An arc is inside when the mark at its head has an end inside at which a strand runs in. -/
lemma arcs_eq_none_iff_head {j : Fin L.marking.arcs.length} {a b : L.marking.InternalMark}
    (e : L.marking.arcs.get j = (X b, X a)) : L.arcs j = none ↔ L.IsInnerAt b true := by
  refine ⟨fun hj => ⟨.inr (j, true), hj, congrArg Prod.fst e, rfl⟩, ?_⟩
  rintro ⟨e', he', hv, hin⟩
  obtain rfl := (L.marking.existsUnique_end L.circleMarks_pos b true).unique
    (y₂ := .inr (j, true)) ⟨hv, hin⟩ ⟨congrArg Prod.fst e, rfl⟩
  exact he'

/-- A least replacement has two arcs and nothing else inside the first diagram, with their heads
on the edges or circles at `z` and `z'`. -/
structure IsArcSide (z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) : Prop where
  isLeast : L.IsLeast
  crossings_ne_none : ∀ c, L.crossings c ≠ none
  marks_ne_none : ∀ m, L.marks m ≠ none
  hasDistinctBoundary : L.HasDistinctBoundary
  card_eq : Nat.card {j // L.arcs j = none} = 2
  hasInnerArcsAt : L.HasInnerArcsAt z z'

namespace IsArcSide

variable {L} {z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} (S : L.IsArcSide z z')
include S

lemma end_unique {e e' : L.marking.End} {m : L.marking.InternalMark} (he : L.IsInnerEnd e)
    (he' : L.IsInnerEnd e') (hv : L.marking.endVariable e = X m)
    (hv' : L.marking.endVariable e' = X m) : e = e' := by
  obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 (S.marks_ne_none m)
  exact HasDistinctBoundary.end_unique L S.hasDistinctBoundary he he' hm' hv hv'

lemma not_isInnerAt_both {m : L.marking.InternalMark} (h : L.IsInnerAt m true) :
    ¬L.IsInnerAt m false := fun ⟨e', he', hv', hin'⟩ => by
  obtain ⟨e, he, hv, hin⟩ := h
  obtain rfl := S.end_unique he he' hv hv'
  rw [hin] at hin'
  cases hin'

/-- An arc inside joins two different marks. -/
lemma ne_of_inner {j : Fin L.marking.arcs.length} {a b : L.marking.InternalMark}
    (e : L.marking.arcs.get j = (X b, X a)) (hj : L.arcs j = none) : a ≠ b := fun h =>
  S.not_isInnerAt_both ((L.arcs_eq_none_iff_head e).1 hj)
    (h ▸ (L.arcs_eq_none_iff_tail e).1 hj)

/-- Both marks of an arc that is no loop have ends inside. -/
lemma isBoundary_of_arc {j : Fin L.marking.arcs.length} {a b : L.marking.InternalMark}
    (e : L.marking.arcs.get j = (X b, X a)) (hne : a ≠ b) : L.IsBoundary a ∧ L.IsBoundary b := by
  by_cases hj : L.arcs j = none
  · exact ⟨L.isBoundary_iff_exists_isInnerAt.2 ⟨_, (L.arcs_eq_none_iff_tail e).1 hj⟩,
      L.isBoundary_iff_exists_isInnerAt.2 ⟨_, (L.arcs_eq_none_iff_head e).1 hj⟩⟩
  · exact (S.isLeast j a b hj e).resolve_left hne

/-- Along an arc that is no loop, ends inside and outside alternate. -/
lemma isInnerAt_next {j : Fin L.marking.arcs.length} {a b : L.marking.InternalMark}
    (e : L.marking.arcs.get j = (X b, X a)) (hne : a ≠ b) :
    L.IsInnerAt b false ↔ ¬L.IsInnerAt a false := by
  refine ⟨fun hb ha => S.not_isInnerAt_both
    ((L.arcs_eq_none_iff_head e).1 ((L.arcs_eq_none_iff_tail e).2 ha)) hb, fun ha => ?_⟩
  obtain ⟨q, hq⟩ := L.isBoundary_iff_exists_isInnerAt.1 (S.isBoundary_of_arc e hne).2
  cases q
  · exact hq
  · exact absurd ((L.arcs_eq_none_iff_tail e).1 ((L.arcs_eq_none_iff_head e).2 hq)) ha

/-- A mark has an end inside just when it is not alone on its edge or circle. -/
lemma isBoundary_iff_exists_ne {m : L.marking.InternalMark} :
    L.IsBoundary m ↔ ∃ l, L.marking.toMark l = L.marking.toMark m ∧ l ≠ m := by
  constructor
  · rintro ⟨(y | ⟨j, q⟩), he, hv⟩
    · exact absurd he (S.crossings_ne_none y.1)
    · obtain ⟨b, a, e, hba⟩ := L.marking.exists_arc_eq j
      have hne := S.ne_of_inner e he
      cases q
      · obtain rfl : a = m := X_injective ((congrArg Prod.snd e).symm.trans hv)
        exact ⟨b, hba, hne.symm⟩
      · obtain rfl : b = m := X_injective ((congrArg Prod.fst e).symm.trans hv)
        exact ⟨a, hba.symm, hne⟩
  · rintro ⟨l, hl, hne⟩
    obtain ⟨j, a, b, e, hab, rfl | rfl⟩ := LinkMarking.exists_arc_of_ne hl hne
    exacts [(S.isBoundary_of_arc e hab).1, (S.isBoundary_of_arc e hab).2]

/-- An edge or circle has as many marks as arcs inside have ends on it, or one if none has. -/
lemma card_toMark (κ : Mark D) :
    Nat.card {m // L.marking.toMark m = κ} =
      max 1 (Nat.card {p : Bool × Bool // pointMark D (cond p.1 z z') = κ}) := by
  classical
  obtain ⟨j₁, j₂, m₁, m₂, hne, hj₁, hj₂, h₁, hz₁, h₂, hz₂⟩ := S.hasInnerArcsAt
  let arc : Bool → {j // L.arcs j = none} := fun b => cond b ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
  have harc : Function.Bijective arc := by
    refine (Fintype.bijective_iff_injective_and_card arc).2 ⟨?_, by
      rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, S.card_eq]⟩
    intro b b' h
    cases b <;> cases b'
    exacts [rfl, absurd (congrArg Subtype.val h).symm hne, absurd (congrArg Subtype.val h) hne,
      rfl]
  have hhead : ∀ b, ∃ m, L.marking.endVariable (.inr ((arc b).1, true)) = X m ∧
      L.marking.toMark m = pointMark D (cond b z z') := fun b => by
    cases b
    exacts [⟨m₂, h₂, (L.marking.markLiesOn_iff _ _).1 hz₂⟩,
      ⟨m₁, h₁, (L.marking.markLiesOn_iff _ _).1 hz₁⟩]
  have hend : ∀ p : Bool × Bool, ∃ m, L.marking.endVariable (.inr ((arc p.1).1, p.2)) = X m ∧
      L.marking.toMark m = pointMark D (cond p.1 z z') := by
    rintro ⟨b, q⟩
    obtain ⟨m, hm, hκ⟩ := hhead b
    cases q
    · obtain ⟨u, v, e, huv⟩ := L.marking.exists_arc_eq (arc b).1
      obtain rfl : u = m := X_injective ((congrArg Prod.fst e).symm.trans hm)
      exact ⟨v, congrArg Prod.snd e, huv.symm.trans hκ⟩
    · exact ⟨m, hm, hκ⟩
  choose mark hmark hκ using hend
  have hb : ∀ p, L.IsBoundary (mark p) := fun p =>
    ⟨.inr ((arc p.1).1, p.2), (arc p.1).2, hmark p⟩
  have hcard : Nat.card {p : Bool × Bool // pointMark D (cond p.1 z z') = κ} =
      Nat.card {m // L.marking.toMark m = κ ∧ L.IsBoundary m} := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun p => ⟨mark p.1, (hκ p.1).trans p.2, hb p.1⟩) ⟨fun p p' h => Subtype.ext ?_, ?_⟩)
    · have h' : mark p.1 = mark p'.1 := congrArg Subtype.val h
      have := Sum.inr.inj (S.end_unique (e := .inr ((arc p.1.1).1, p.1.2))
        (e' := .inr ((arc p'.1.1).1, p'.1.2)) (arc p.1.1).2 (arc p'.1.1).2 (hmark p.1)
        ((hmark p'.1).trans (congrArg X h'.symm)))
      exact Prod.ext (harc.1 (Subtype.ext (congrArg Prod.fst this))) (congrArg Prod.snd this :)
    · rintro ⟨m, hm, (y | ⟨j, q⟩), he, hv⟩
      · exact absurd he (S.crossings_ne_none y.1)
      · obtain ⟨b, hbj⟩ := harc.2 ⟨j, he⟩
        have hj : (arc b).1 = j := congrArg Subtype.val hbj
        obtain rfl : mark (b, q) = m := X_injective ((hmark (b, q)).symm.trans (hj ▸ hv))
        exact ⟨⟨(b, q), (hκ _).symm.trans hm⟩, rfl⟩
  rw [hcard]
  by_cases hsingle : ∀ m l : {m // L.marking.toMark m = κ}, m = l
  · have : Subsingleton {m // L.marking.toMark m = κ} := ⟨hsingle⟩
    have : Nonempty {m // L.marking.toMark m = κ} :=
      ⟨⟨_, L.marking.toMark_firstMark L.circleMarks_pos κ⟩⟩
    have : IsEmpty {m // L.marking.toMark m = κ ∧ L.IsBoundary m} := ⟨fun m => by
      obtain ⟨l, hl, hne'⟩ := S.isBoundary_iff_exists_ne.1 m.2.2
      exact hne' (congrArg Subtype.val (hsingle ⟨l, hl.trans m.2.1⟩ ⟨m.1, m.2.1⟩))⟩
    rw [Nat.card_unique, Nat.card_of_isEmpty, Nat.max_eq_left zero_le_one]
  · have hall : ∀ m, L.marking.toMark m = κ → L.IsBoundary m := fun m hm =>
      S.isBoundary_iff_exists_ne.2 <| by
        by_contra h
        refine hsingle fun u v => Subtype.ext ?_
        have key : ∀ w : {m // L.marking.toMark m = κ}, w.1 = m := fun w =>
          by_contra fun hw => h ⟨w.1, w.2.trans hm.symm, hw⟩
        rw [key u, key v]
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun m =>
      (and_iff_left_of_imp (hall m)) : {m // L.marking.toMark m = κ ∧ L.IsBoundary m} ≃ _)]
    exact (Nat.max_eq_right (Finite.card_pos_iff.2
      ⟨⟨_, L.marking.toMark_firstMark L.circleMarks_pos κ⟩⟩)).symm

/-- At the first mark of an edge a strand runs out inside just when the edge has another mark. -/
lemma isInnerAt_first {y : Fin D.numCrossings × Fin 4}
    (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) :
    L.IsInnerAt (.inl ⟨⟨.inl y, hy⟩, ⟨0, L.marking.edgeMarks_pos_of_link _⟩⟩) false ↔
      1 < L.marking.edgeMarks ⟨.inl y, hy⟩ := by
  constructor
  · intro h
    obtain ⟨l, hl, hne⟩ :=
      S.isBoundary_iff_exists_ne.1 (L.isBoundary_iff_exists_isInnerAt.2 ⟨_, h⟩)
    rw [← LinkMarking.card_toMark_inl hy]
    exact Finite.one_lt_card_iff_nontrivial.2 ⟨⟨l, hl⟩, ⟨_, rfl⟩,
      fun e => hne (congrArg Subtype.val e)⟩
  · intro h
    obtain ⟨q, hq⟩ := L.isBoundary_iff_exists_isInnerAt.1 ((S.isBoundary_iff_exists_ne
      (m := .inl ⟨⟨.inl y, hy⟩, ⟨0, L.marking.edgeMarks_pos_of_link _⟩⟩)).2
      ⟨.inl ⟨⟨.inl y, hy⟩, ⟨1, h⟩⟩, rfl, fun e => Nat.one_ne_zero
        (congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2))⟩)
    cases q
    · exact hq
    · obtain ⟨e, he, hv, hin⟩ := hq
      obtain rfl := (L.marking.existsUnique_end L.circleMarks_pos _ true).unique
        (y₂ := .inl y) ⟨hv, hin⟩ ⟨L.marking.slotVariable_of_isSource hy, hy⟩
      exact absurd he (S.crossings_ne_none y.1)

/-- Turning circles takes one such side to another, and the arcs inside to those inside. -/
theorem exists_relabelling {M : DiagramMatching D D'} (T : M.IsArcSide z z') :
    ∃ R : Marking.Relabelling L.marking M.marking,
      LinkMarking.Follows R D.identityRelabelling ∧
        ∀ j, M.arcs (R.arc j) = none ↔ L.arcs j = none := by
  have e : L.marking = M.marking :=
    LinkMarking.eq_of_card_toMark fun κ => (S.card_toMark κ).trans (T.card_toMark κ).symm
  obtain ⟨R, hR, hmark⟩ := LinkMarking.exists_relabelling_of_alternating e L.circleMarks_pos
    (fun m => L.IsInnerAt m false) (fun m => M.IsInnerAt m false)
    (fun j a b ej => ⟨fun ha => S.ne_of_inner ej ((L.arcs_eq_none_iff_tail ej).2 ha),
      S.isInnerAt_next ej⟩)
    (fun j a b ej => ⟨fun ha => T.ne_of_inner ej ((M.arcs_eq_none_iff_tail ej).2 ha),
      T.isInnerAt_next ej⟩)
    fun y hy => by
      rw [S.isInnerAt_first hy, T.isInnerAt_first hy, ← LinkMarking.card_toMark_inl hy,
        ← LinkMarking.card_toMark_inl hy, S.card_toMark, T.card_toMark]
  refine ⟨R, hR, fun j => ?_⟩
  obtain ⟨b, a, ej, -⟩ := L.marking.exists_arc_eq j
  have ej' : M.marking.arcs.get (R.arc j) = (X (R.mark b), X (R.mark a)) :=
    (R.get_arc j).trans (by rw [ej, Prod.map_apply, rename_X, rename_X])
  exact (M.arcs_eq_none_iff_tail ej').trans ((hmark a).trans (L.arcs_eq_none_iff_tail ej).symm)

end IsArcSide

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
