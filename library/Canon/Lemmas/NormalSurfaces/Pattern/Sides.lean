/-
The two sides of a curve on the boundary of a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.SphereTree
import Canon.Lemmas.NormalSurfaces.Pattern.Edges

/-!
# The sides of the curves of a state

The components of a state and of its other side on the boundary of a tetrahedron form a tree: a
coloured point next to an uncoloured one gives a function that is constant on all components of
both sides and changes exactly between neighbours from these two components.

## Main definitions

* `NormalSurfaces.State.faceRegions`: the regions of both sides on the four faces of a tetrahedron.

## Main results

* `NormalSurfaces.State.component_iff`: their components are the components of the two sides.
* `NormalSurfaces.State.exists_sides`: **the curve between two components separates.**
-/

namespace NormalSurfaces

variable {N : ℕ}

/-- The points of the face opposite a corner, in their order round its rim. -/
def RimPoint (N : ℕ) (a : Fin 4) : Type :=
  {p : Point N // p.OnFace a}

/-- Points of a rim are ordered by their numbers. -/
instance instLinearOrderRimPoint (a : Fin 4) : LinearOrder (RimPoint N a) :=
  LinearOrder.lift' (fun x => x.1.key a) fun x y h => Subtype.ext (Point.key_injective x.2 y.2 h)

/-- A rim has finitely many points. -/
instance instFiniteRimPoint (a : Fin 4) : Finite (RimPoint N a) :=
  Subtype.finite

/-- A separating pair of a rim is a chord with two places on different sides. -/
theorem separates_iff {a : Fin 4} {u v x y : RimPoint N a} :
    Separates u v x y ↔ (x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v) ∧
      ¬ SameSide (u.1.key a) (v.1.key a) (x.1.key a) (y.1.key a) := by
  have key : ∀ {p q : RimPoint N a}, p ≠ q → p.1.key a ≠ q.1.key a := fun {p q} h e =>
    h (Subtype.ext (Point.key_injective p.2 q.2 e))
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h1, h2, h3, h4⟩, fun hs => h5 ?_⟩
    have := key h1
    have := key h2
    have := key h3
    have := key h4
    change ((u.1.key a < x.1.key a ∧ x.1.key a < v.1.key a) ∨
        (v.1.key a < x.1.key a ∧ x.1.key a < u.1.key a)) ↔
      ((u.1.key a < y.1.key a ∧ y.1.key a < v.1.key a) ∨
        (v.1.key a < y.1.key a ∧ y.1.key a < u.1.key a))
    unfold SameSide at hs
    omega
  · rintro ⟨⟨h1, h2, h3, h4⟩, hs⟩
    refine ⟨h1, h2, h3, h4, fun hb => hs ?_⟩
    have := key h1
    have := key h2
    have := key h3
    have := key h4
    change ((u.1.key a < x.1.key a ∧ x.1.key a < v.1.key a) ∨
        (v.1.key a < x.1.key a ∧ x.1.key a < u.1.key a)) ↔
      ((u.1.key a < y.1.key a ∧ y.1.key a < v.1.key a) ∨
        (v.1.key a < y.1.key a ∧ y.1.key a < u.1.key a)) at hb
    unfold SameSide
    omega

/-- Nothing lies between neighbours on a rim. -/
theorem not_separates_of_adj {a : Fin 4} {x y : RimPoint N a} (h : x.1.Adj y.1)
    (u v : RimPoint N a) : ¬ Separates u v x y := by
  rw [separates_iff]
  rintro ⟨⟨h1, h2, h3, h4⟩, hs⟩
  have key : ∀ {p q : RimPoint N a}, p ≠ q → p.1.key a ≠ q.1.key a := fun {p q} h e =>
    h (Subtype.ext (Point.key_injective p.2 q.2 e))
  have := key h1
  have := key h2
  have := key h3
  have := key h4
  have := Point.key_lt u.2
  have := Point.key_lt v.2
  apply hs
  unfold SameSide
  rcases Point.key_of_adj x.2 y.2 h with e | e | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega

/-- The point of an edge with weight `k` at its second end. -/
def edgePoint (N : ℕ) (c d : Fin 4) (_hcd : c ≠ d) (k : Fin (N + 2)) : Point N :=
  ⟨Pi.single c (N + 1 - k.val) + Pi.single d k.val, by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    omega, c, d, fun e hc hd => by simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hd]⟩

/-- The weights of a point of an edge. -/
theorem edgePoint_apply {c d : Fin 4} (hcd : c ≠ d) (k : Fin (N + 2)) :
    (edgePoint N c d hcd k).1 c = N + 1 - k.val ∧ (edgePoint N c d hcd k).1 d = k.val ∧
      ∀ e, e ≠ c → e ≠ d → (edgePoint N c d hcd k).1 e = 0 := by
  simp only [edgePoint, Pi.add_apply]
  refine ⟨?_, ?_, fun e hc hd => ?_⟩
  · simp [Pi.single_eq_of_ne hcd]
  · simp [Pi.single_eq_of_ne hcd.symm]
  · simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hd]

/-- Two points common to two faces are joined along their common edge. -/
theorem eqvGen_adj_of_common {a b : Fin 4} (hab : a ≠ b) {x y : RimPoint N a}
    {x' y' : RimPoint N b} (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    Relation.EqvGen (fun p q : RimPoint N a => p.1.Adj q.1 ∧
      ∃ p' q' : RimPoint N b, p.1 = p'.1 ∧ q.1 = q'.1 ∧ p'.1.Adj q'.1) x y := by
  have key : ∀ a b : Fin 4, a ≠ b → ∃ c d, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
      ∀ e, e = a ∨ e = b ∨ e = c ∨ e = d := by decide
  obtain ⟨c, d, hcd, hca, hcb, hda, hdb, hall⟩ := key a b hab
  let P : Fin (N + 2) → RimPoint N a := fun k =>
    ⟨edgePoint N c d hcd k, (edgePoint_apply hcd k).2.2 a hca.symm hda.symm⟩
  have step : ∀ k, Relation.EqvGen (fun p q : RimPoint N a => p.1.Adj q.1 ∧
      ∃ p' q' : RimPoint N b, p.1 = p'.1 ∧ q.1 = q'.1 ∧ p'.1.Adj q'.1) (P 0) (P k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih =>
      refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨?_,
        ⟨(P i.castSucc).1, (edgePoint_apply hcd _).2.2 b hcb.symm hdb.symm⟩,
        ⟨(P i.succ).1, (edgePoint_apply hcd _).2.2 b hcb.symm hdb.symm⟩, rfl, rfl, ?_⟩)
      all_goals
        have hi := i.isLt
        refine ⟨c, d, hcd, fun e hc hd => ⟨(edgePoint_apply hcd _).2.2 e hc hd,
          (edgePoint_apply hcd _).2.2 e hc hd⟩, ?_, ?_⟩
        · change (edgePoint N c d hcd _).1 c + 1 = (edgePoint N c d hcd _).1 c
          rw [(edgePoint_apply hcd _).1, (edgePoint_apply hcd _).1, Fin.val_succ,
            Fin.val_castSucc]
          omega
        · change (edgePoint N c d hcd _).1 d + 1 = (edgePoint N c d hcd _).1 d
          rw [(edgePoint_apply hcd _).2.1, (edgePoint_apply hcd _).2.1, Fin.val_succ,
            Fin.val_castSucc]
  have hmem : ∀ p : RimPoint N a, p.1.OnFace b → ∃ k, P k = p := by
    intro p hp
    refine ⟨⟨p.1.1 d, Nat.lt_succ_of_le (p.1.le_succ d)⟩, Subtype.ext (Subtype.ext ?_)⟩
    funext e
    have hsum : p.1.1 c + p.1.1 d = N + 1 := by
      refine Eq.trans ?_ p.1.2.1
      rw [← Finset.sum_subset (Finset.subset_univ {c, d}) (fun e _ he => ?_)]
      · rw [Finset.sum_pair hcd]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        rcases hall e with rfl | rfl | rfl | rfl
        · exact p.2
        · exact hp
        · exact absurd rfl he.1
        · exact absurd rfl he.2
    obtain ⟨h1, h2, h3⟩ := edgePoint_apply (N := N) hcd
      ⟨p.1.1 d, Nat.lt_succ_of_le (p.1.le_succ d)⟩
    rcases hall e with rfl | rfl | rfl | rfl
    · exact (h3 _ hca.symm hda.symm).trans p.2.symm
    · exact (h3 _ hcb.symm hdb.symm).trans hp.symm
    · exact h1.trans (by simp only; omega)
    · exact h2
  obtain ⟨k, rfl⟩ := hmem x (by rw [show x.1 = x'.1 from hx]; exact x'.2)
  obtain ⟨l, rfl⟩ := hmem y (by rw [show y.1 = y'.1 from hy]; exact y'.2)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (step k)) (step l)

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} (Q : State g N)

open Classical in
/-- The regions of both sides of a state on a face. -/
noncomputable def rimSetoid (t : τ) (a : Fin 4) : Setoid (RimPoint N a) where
  r x y := Q.rel (t, a) x.1 y.1 ∨ Q.dual.rel (t, a) x.1 y.1
  iseqv := by
    refine ⟨fun x => ?_, fun h => h.imp (Q.rel_symm _ _ _) (Q.dual.rel_symm _ _ _), fun h h' => ?_⟩
    · by_cases hx : x.1 ∈ Q.pts t
      · exact Or.inl (Q.rel_refl _ _ x.2 hx)
      · exact Or.inr (Q.dual.rel_refl _ _ x.2 hx)
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact Or.inl (Q.rel_trans _ _ _ _ h h')
      · exact absurd (Q.rel_mem' h).2.2.2 (Q.dual.rel_mem _ _ _ h').2
      · exact absurd (Q.rel_mem _ _ _ h').2 (Q.dual.rel_mem' h).2.2.2
      · exact Or.inr (Q.dual.rel_trans _ _ _ _ h h')

open Classical in
/-- The regions of both sides of a state on the four faces of a tetrahedron. -/
noncomputable def faceRegions (t : τ) : FaceRegions (Fin 4) (Point N) (RimPoint N) where
  point _ x := x.1
  point_injective _ _ _ := Subtype.ext
  colour p := decide (p ∈ Q.pts t)
  regions := Q.rimSetoid t
  Adj _ x y := x.1.Adj y.1
  not_separates _ _ _ := not_separates_of_adj
  isRegionPair a :=
    { colour_eq := by
        rintro x y (h | h)
        · simp [(Q.rel_mem' h).2.2.1, (Q.rel_mem' h).2.2.2]
        · have h1 : x.1 ∉ Q.pts t := (Q.dual.rel_mem' h).2.2.1
          have h2 : y.1 ∉ Q.pts t := (Q.dual.rel_mem' h).2.2.2
          simp [h1, h2]
      not_separates := by
        intro u v x y huv hxy hux hsep
        have hs := (separates_iff.1 hsep).2
        rcases huv with huv | huv <;> rcases hxy with hxy | hxy
        · exact hux (Or.inl (Q.noncrossing _ _ _ _ _ huv hxy hs))
        · exact hs (hxy.2.2.2.2 _ _ huv)
        · have hxy' : Q.dual.dual.rel (t, a) x.1 y.1 := by rwa [dual_dual]
          exact hs (hxy'.2.2.2.2 _ _ huv)
        · exact hux (Or.inr (Q.dual.noncrossing _ _ _ _ _ huv hxy hs))
      exists_separates := by
        intro x y hc hne
        simp only [decide_eq_decide] at hc
        by_cases hx : x.1 ∈ Q.pts t
        · have hn : ¬ Q.dual.dual.rel (t, a) x.1 y.1 := by
            rw [dual_dual]
            exact fun h => hne (Or.inl h)
          obtain ⟨p, q, hpq, hs⟩ : ∃ p q, Q.dual.rel (t, a) p q ∧
              ¬ SameSide (p.key a) (q.key a) (x.1.key a) (y.1.key a) := by
            by_contra! hno
            exact hn ⟨x.2, y.2, not_not.2 hx, not_not.2 (hc.1 hx), hno⟩
          obtain ⟨hp, hq, hpX, hqX⟩ := Q.dual.rel_mem' hpq
          have hpX' : p ∉ Q.pts t := hpX
          have hqX' : q ∉ Q.pts t := hqX
          refine ⟨⟨p, hp⟩, ⟨q, hq⟩, Or.inr hpq, by simp [hpX', hx],
            separates_iff.2 ⟨⟨?_, ?_, ?_, ?_⟩, hs⟩⟩ <;> intro e
          · subst e; exact hpX' hx
          · subst e; exact hqX' hx
          · subst e; exact hpX' (hc.1 hx)
          · subst e; exact hqX' (hc.1 hx)
        · have hy : y.1 ∉ Q.pts t := fun e => hx (hc.2 e)
          have hn : ¬ Q.dual.rel (t, a) x.1 y.1 := fun h => hne (Or.inr h)
          obtain ⟨p, q, hpq, hs⟩ : ∃ p q, Q.rel (t, a) p q ∧
              ¬ SameSide (p.key a) (q.key a) (x.1.key a) (y.1.key a) := by
            by_contra! hno
            exact hn ⟨x.2, y.2, hx, hy, hno⟩
          obtain ⟨hp, hq, hpY, hqY⟩ := Q.rel_mem' hpq
          refine ⟨⟨p, hp⟩, ⟨q, hq⟩, Or.inl hpq, by simp [hpY, hx],
            separates_iff.2 ⟨⟨?_, ?_, ?_, ?_⟩, hs⟩⟩ <;> intro e
          · subst e; exact hx hpY
          · subst e; exact hx hqY
          · subst e; exact hy hpY
          · subst e; exact hy hqY }
  joined _ _ hab _ _ _ _ hx hy := eqvGen_adj_of_common hab hx hy
  base := 0
  exists_common a b := by
    have key : ∀ a b : Fin 4, ∃ e, e ≠ 0 ∧ e ≠ a ∧ e ≠ b := by decide
    obtain ⟨e, h0, ha, hb⟩ := key a b
    exact ⟨⟨Point.corner N e, Pi.single_eq_of_ne h0.symm _⟩,
      ⟨Point.corner N e, Pi.single_eq_of_ne ha.symm _⟩,
      ⟨Point.corner N e, Pi.single_eq_of_ne hb.symm _⟩, rfl, rfl⟩

/-- **The components of the boundary** are the components of the state and of its other side. -/
theorem component_iff {t : τ} {p q : Point N} :
    (Q.faceRegions t).component p q ↔ Q.Conn t p q ∨ Q.dual.Conn t p q := by
  constructor
  · intro h
    induction h with
    | rel p q hpq =>
      obtain ⟨a, x, y, rfl, rfl, h | h⟩ := hpq
      · exact Or.inl (Q.conn_of_rel h)
      · exact Or.inr (Q.dual.conn_of_rel h)
    | refl p =>
      by_cases hp : p ∈ Q.pts t
      · exact Or.inl (Q.conn_refl hp)
      · exact Or.inr (Q.dual.conn_refl hp)
    | symm p q _ ih => exact ih.imp Conn.symm Conn.symm
    | trans p q r _ _ ih ih' =>
      rcases ih with h | h <;> rcases ih' with h' | h'
      · exact Or.inl (h.trans h')
      · exact absurd h.2.1 h'.1
      · exact absurd h'.1 h.2.1
      · exact Or.inr (h.trans h')
  · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩) <;> induction h with
    | rel p q hpq =>
      obtain ⟨a, ha⟩ := hpq
      first
        | exact Relation.EqvGen.rel _ _ ⟨a, ⟨p, (Q.rel_mem' ha).1⟩, ⟨q, (Q.rel_mem' ha).2.1⟩,
            rfl, rfl, Or.inl ha⟩
        | exact Relation.EqvGen.rel _ _ ⟨a, ⟨p, (Q.dual.rel_mem' ha).1⟩,
            ⟨q, (Q.dual.rel_mem' ha).2.1⟩, rfl, rfl, Or.inr ha⟩
    | refl p => exact Relation.EqvGen.refl _
    | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans p q r _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **The curve between two components separates.**  For a coloured point `p` next to an
uncoloured `r` there is a function, constant on the components of both sides, that changes
between coloured and uncoloured neighbours exactly when they lie in the components of `p` and
of `r`. -/
theorem exists_sides {t : τ} {p r : Point N} (hp : p ∈ Q.pts t) (hr : r ∉ Q.pts t)
    (hpr : p.Adj r) :
    ∃ s : Point N → Bool, (∀ x y, Q.Conn t x y → s x = s y) ∧
      (∀ x y, Q.dual.Conn t x y → s x = s y) ∧
      ∀ x y, x.Adj y → x ∈ Q.pts t → y ∉ Q.pts t →
        (s x ≠ s y ↔ Q.Conn t x p ∧ Q.dual.Conn t y r) := by
  obtain ⟨a, hpa, hra⟩ := hpr.exists_onFace
  obtain ⟨s, hs, hne, hj⟩ := (Q.faceRegions t).exists_separation (a₀ := a)
    (u := ⟨p, hpa⟩) (w := ⟨r, hra⟩) hpr (by
      rintro (h | h)
      · exact hr (Q.rel_mem' h).2.2.2
      · exact (Q.dual.rel_mem _ _ _ h).2 hp)
  refine ⟨s, fun x y h => hs x y (Q.component_iff.2 (Or.inl h)),
    fun x y h => hs x y (Q.component_iff.2 (Or.inr h)), fun x y hxy hx hy => ⟨fun hsne => ?_,
      fun ⟨h1, h2⟩ => ?_⟩⟩
  · obtain ⟨b, hxb, hyb⟩ := hxy.exists_onFace
    rcases hj b ⟨x, hxb⟩ ⟨y, hyb⟩ hxy hsne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases Q.component_iff.1 h1 with h1 | h1 <;> rcases Q.component_iff.1 h2 with h2 | h2
    all_goals
      first
        | exact absurd hx h1.1
        | exact absurd h1.2.1 hr
        | exact absurd h2.1 hy
        | exact ⟨h1, h2⟩
  · rw [hs x p (Q.component_iff.2 (Or.inl h1)), hs y r (Q.component_iff.2 (Or.inr h2))]
    exact hne

end State

end NormalSurfaces
