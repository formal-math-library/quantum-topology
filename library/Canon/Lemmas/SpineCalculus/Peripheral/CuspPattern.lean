/-
The surface glued from the triangles at one cusp.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.TruncatedType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.SideFlux
import Canon.Published2.CuspTriangulation
import Canon.SpineCalculus.NeumannZagier

/-!
# The triangulation of a cusp

In the triangulation of one cusp of an ideal triangulation every label is used twice, and glued
sides are reversed when the ideal triangulation is oriented.  By the classification of the surfaces
glued from triangles the closed triangles of a torus cusp make up a torus.

## Main results

* `SpineCalculus.CuspPattern.exists_partner`: glued sides are reversed.
* `SpineCalculus.CuspPattern.nonempty_homeomorph_torus`: the closed triangles at a torus cusp
  glue to a torus.
-/

noncomputable section

open Finset Equiv Published2 Published2.CuspTriangulation TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.CuspPattern

/-- Different places hold different vertices. -/
theorem slot_injective : ∀ a k l, slot a k = slot a l → k = l := by decide

/-- No place holds the apex. -/
theorem slot_ne : ∀ a k, slot a k ≠ a := by decide

/-- Every vertex other than the apex has a place. -/
theorem exists_slot : ∀ a b : Fin 4, b ≠ a → ∃ k, slot a k = b := by decide

/-- An odd permutation reverses the triangles. -/
theorem exists_slot_reversed : ∀ g : Perm (Fin 4), Perm.sign g = -1 → ∀ a k, ∃ l,
    slot (g a) (l + 2) = g (slot a (k + 2)) ∧ slot (g a) l = g (slot a (k + 1)) ∧
      slot (g a) (l + 1) = g (slot a k) := by decide +kernel

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The triangles at a cusp. -/
abbrev Triangle (T : GluedTetrahedra M) (h : T.Cusp) : Type :=
  {q : T.Tet × Fin 4 // T.cuspAt q.1 q.2 = h}

/-- The side `k` of a triangle, named by its tetrahedron, its vertex and the face in which it
lies. -/
def sideName {h : T.Cusp} (p : Triangle T h × Fin 3) : T.Tet × Fin 4 × Fin 4 :=
  (p.1.1.1, p.1.1.2, slot p.1.1.2 (p.2 + 2))

/-- The edges of the triangulation of a cusp. -/
abbrev Edge (T : GluedTetrahedra M) (h : T.Cusp) : Type :=
  Quot (SideStep T h)

instance (T : GluedTetrahedra M) (h : T.Cusp) : Fintype (Edge T h) :=
  Fintype.ofFinite _

variable {h : T.Cusp}

/-- A side is found from its name. -/
theorem sideName_injective : Function.Injective (sideName (T := T) (h := h)) := by
  rintro ⟨⟨⟨t, a⟩, hq⟩, k⟩ ⟨⟨⟨t', a'⟩, hq'⟩, l⟩ he
  simp only [sideName, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, he⟩ := he
  rw [add_right_cancel (slot_injective _ _ _ he)]

/-- Two sides are glued in one step when the first lies in the first side of a face and the second
is glued to it. -/
theorem sideStep_iff {p p' : Triangle T h × Fin 3} : SideStep T h p p' ↔
    (T.side.symm (p.1.1.1, slot p.1.1.2 (p.2 + 2))).2 = false ∧
      sideName p' = gluedTriangleSide T (sideName p) := by
  constructor
  · rintro ⟨f, h₁, h₂, h₃⟩
    have hf := T.side.symm_apply_eq.2 h₁.symm
    refine ⟨congrArg Prod.snd hf, ?_⟩
    simp only [sideName, gluedTriangleSide, neighbourSide, gluingPerm, hf, Bool.not_false, h₂, h₃,
      Bool.false_eq_true, if_false]
  · rintro ⟨h₁, h₂⟩
    have hf : T.side.symm (p.1.1.1, slot p.1.1.2 (p.2 + 2)) =
        ((T.side.symm (p.1.1.1, slot p.1.1.2 (p.2 + 2))).1, false) := Prod.ext rfl h₁
    simp only [sideName, gluedTriangleSide, neighbourSide, gluingPerm, h₁, Bool.not_false,
      Bool.false_eq_true, if_false, Prod.mk.injEq] at h₂
    exact ⟨_, (T.side.symm_apply_eq.1 hf).symm, Prod.ext h₂.1.symm h₂.2.2.symm, h₂.2.1.symm⟩

/-- Two sides have one label when they are equal or glued. -/
theorem cuspTriangulation_eq_iff {p p' : Triangle T h × Fin 3} :
    cuspTriangulation T h p.1 p.2 = cuspTriangulation T h p'.1 p'.2 ↔
      p = p' ∨ sideName p' = gluedTriangleSide T (sideName p) := by
  constructor
  · intro e
    have := congrArg (Quot.lift (fun p => s(sideName p, gluedTriangleSide T (sideName p)))
      fun p p' hp => by rw [(sideStep_iff.1 hp).2, gluedTriangleSide_involutive, Sym2.eq_swap]) e
    rcases Sym2.eq_iff.1 this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl (sideName_injective h1)
    · exact Or.inr h2.symm
  · rintro (rfl | e)
    · rfl
    by_cases hp : (T.side.symm (p.1.1.1, slot p.1.1.2 (p.2 + 2))).2 = false
    · exact Quot.sound (sideStep_iff.2 ⟨hp, e⟩)
    refine (Quot.sound (sideStep_iff.2 ⟨?_, by rw [e, gluedTriangleSide_involutive]⟩)).symm
    rw [show (p'.1.1.1, slot p'.1.1.2 (p'.2 + 2)) =
      T.neighbourSide p.1.1.1 (slot p.1.1.2 (p.2 + 2)) from congrArg (fun x => (x.1, x.2.2)) e,
      neighbourSide, Equiv.symm_apply_apply, Bool.eq_true_of_not_eq_false hp, Bool.not_true]

/-- Every label is used at most twice. -/
theorem sideLeTwo : Surface.SideLeTwo (cuspTriangulation T h) := by
  intro p q r hpq hqr
  rcases cuspTriangulation_eq_iff.1 hpq with e | e
  · exact Or.inl e
  rcases cuspTriangulation_eq_iff.1 hqr with e' | e'
  · exact Or.inr (Or.inl e')
  rw [e, gluedTriangleSide_involutive] at e'
  exact Or.inr (Or.inr (sideName_injective e').symm)

/-- Every side is glued to another one. -/
theorem exists_glued (p : Triangle T h × Fin 3) : ∃ p' : Triangle T h × Fin 3,
    sideName p' = gluedTriangleSide T (sideName p) ∧ p' ≠ p := by
  obtain ⟨⟨⟨t, a⟩, hq⟩, k⟩ := p
  obtain ⟨m, hm⟩ := exists_slot (T.gluingPerm t (slot a (k + 2)) a)
    (T.neighbourSide t (slot a (k + 2))).2 (by
      rw [← gluingPerm_apply_self]
      exact (T.gluingPerm t (slot a (k + 2))).injective.ne (slot_ne a (k + 2)))
  have hname : sideName (T := T) (h := h)
      (⟨((T.neighbourSide t (slot a (k + 2))).1, T.gluingPerm t (slot a (k + 2)) a),
        (T.cuspAt_neighbourSide (slot_ne a (k + 2)).symm).trans hq⟩, m + 1) =
      gluedTriangleSide T (sideName (T := T) (h := h) (⟨(t, a), hq⟩, k)) := by
    simp only [sideName, gluedTriangleSide, add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero,
      hm]
  refine ⟨_, hname, fun e => ?_⟩
  rw [e] at hname
  have hself := congrArg (fun x : T.Tet × Fin 4 × Fin 4 => (x.1, x.2.2)) hname
  exact T.neighbourSide_ne _ _ hself.symm

/-- Every edge is a side. -/
theorem exists_side_eq_edge (e : Edge T h) : ∃ q k, cuspTriangulation T h q k = e := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Quot.exists_rep e
  exact ⟨q, k, rfl⟩

/-- Every label is used twice. -/
theorem exists_ne_side_eq (p : Triangle T h × Fin 3) :
    ∃ q, q ≠ p ∧ cuspTriangulation T h q.1 q.2 = cuspTriangulation T h p.1 p.2 := by
  obtain ⟨q, hq, hne⟩ := exists_glued p
  exact ⟨q, hne, (cuspTriangulation_eq_iff.2 (Or.inr hq)).symm⟩

/-- No side is a boundary side. -/
theorem not_isBoundarySide (q : Triangle T h) (k : Fin 3) :
    ¬Surface.IdealRealization.IsBoundarySide (cuspTriangulation T h) q k := fun hb => by
  obtain ⟨p, hne, hp⟩ := exists_ne_side_eq (q, k)
  exact hne (hb p hp)

/-- There are three sides in each triangle and two in each edge. -/
theorem two_mul_card_edge : 2 * Nat.card (Edge T h) = 3 * Nat.card (Triangle T h) := by
  classical
  let f : Triangle T h × Fin 3 → Edge T h := fun p => cuspTriangulation T h p.1 p.2
  have hfib : ∀ e, #{p | f p = e} = 2 := by
    intro e
    obtain ⟨q, k, rfl⟩ := exists_side_eq_edge e
    obtain ⟨p', hp', hne⟩ := exists_glued (q, k)
    rw [show ({p | f p = f (q, k)} : Finset _) = {(q, k), p'} from ?_, card_pair hne.symm]
    ext p
    simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [eq_comm, cuspTriangulation_eq_iff (p := (q, k)) (p' := p)]
    refine or_congr eq_comm ⟨fun e => sideName_injective (e.trans hp'.symm), ?_⟩
    rintro rfl
    exact hp'
  have := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, sum_congr rfl fun e _ => hfib e,
    sum_const, card_univ, smul_eq_mul] at this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

variable (hT : T.IsOrientedIdeal)

include hT in
/-- **Glued sides are reversed**: across the side `k` lies a side `l` of another place whose first
corner is the image of the second corner of `k`, and conversely. -/
theorem exists_partner (p : Triangle T h × Fin 3) : ∃ p' : Triangle T h × Fin 3,
    sideName p' = gluedTriangleSide T (sideName p) ∧ p' ≠ p ∧
      p'.1.1.1 = (T.neighbourSide p.1.1.1 (slot p.1.1.2 (p.2 + 2))).1 ∧
      p'.1.1.2 = T.gluingPerm p.1.1.1 (slot p.1.1.2 (p.2 + 2)) p.1.1.2 ∧
      slot p'.1.1.2 p'.2 =
        T.gluingPerm p.1.1.1 (slot p.1.1.2 (p.2 + 2)) (slot p.1.1.2 (p.2 + 1)) ∧
      slot p'.1.1.2 (p'.2 + 1) =
        T.gluingPerm p.1.1.1 (slot p.1.1.2 (p.2 + 2)) (slot p.1.1.2 p.2) := by
  obtain ⟨p', hp', hne⟩ := exists_glued p
  obtain ⟨l, h1, h2, h3⟩ := exists_slot_reversed _
    (hT.sign_gluingPerm p.1.1.1 (slot p.1.1.2 (p.2 + 2))) p.1.1.2 p.2
  have ha : p'.1.1.2 = T.gluingPerm p.1.1.1 (slot p.1.1.2 (p.2 + 2)) p.1.1.2 :=
    congrArg (fun x => x.2.1) hp'
  obtain rfl : p'.2 = l := add_right_cancel (slot_injective _ _ _ (by
    rw [h1, ← ha, gluingPerm_apply_self]
    exact congrArg (fun x => x.2.2) hp'))
  exact ⟨p', hp', hne, congrArg (fun x => x.1) hp', ha, ha ▸ h2, ha ▸ h3⟩

/-- The vertex at a corner of a triangle. -/
def vertexOf (p : Triangle T h × Fin 3) : T.CuspVertex :=
  T.vertexAt ⟨(p.1.1.1, p.1.1.2, slot p.1.1.2 p.2), (slot_ne _ _).symm⟩

include hT in
/-- Glued corners are at one vertex. -/
theorem vertexOf_eq_of_cornerGlued {p q : Triangle T h × Fin 3}
    (hpq : Surface.CornerGlued (cuspTriangulation T h) p q) : vertexOf p = vertexOf q := by
  obtain ⟨hne, hs⟩ := hpq
  obtain ⟨p', hp', -, h1, h2, -, h4⟩ := exists_partner hT p
  rcases cuspTriangulation_eq_iff (p := p) (p' := (q.1, q.2 + 2)) |>.1 hs with e | e
  · exact absurd e hne
  obtain rfl : p' = (q.1, q.2 + 2) := sideName_injective (hp'.trans e.symm)
  rw [add_assoc, show (2 : Fin 3) + 1 = 0 by decide, add_zero] at h4
  refine (T.vertexAt_gluingPerm p.1.1.1 (slot p.1.1.2 (p.2 + 2)) p.1.1.2 (slot p.1.1.2 p.2)
    (slot_ne _ _).symm (fun e => absurd (slot_injective _ _ _ e) ?_) (slot_ne _ _).symm).trans ?_
  · exact fun e => absurd (add_left_cancel ((add_zero p.2).trans e)) (by decide)
  · refine congrArg T.vertexAt (Subtype.ext ?_)
    simp only at h1 h2 h4 ⊢
    rw [← h1, ← h2, ← h4]

include hT in
/-- **The vertices of the pattern are those of the cusp triangulation at the cusp.** -/
theorem card_quot_cornerGlued : Nat.card (Quot (Surface.CornerGlued (cuspTriangulation T h))) =
    Nat.card {v : T.CuspVertex // CuspVertex.cusp T v = h} := by
  classical
  let toV : Quot (Surface.CornerGlued (cuspTriangulation T h)) →
      {v : T.CuspVertex // CuspVertex.cusp T v = h} :=
    Quot.lift (fun p => ⟨vertexOf p, p.1.2⟩) fun p q e =>
      Subtype.ext (vertexOf_eq_of_cornerGlued hT e)
  refine Nat.card_eq_of_bijective toV ⟨?_, ?_⟩
  · choose idx hidx using exists_slot
    let back : T.Corner → Option (Quot (Surface.CornerGlued (cuspTriangulation T h))) := fun x =>
      if hx : T.cuspAt x.1.1 x.1.2.1 = h then
        some (Quot.mk _ (⟨(x.1.1, x.1.2.1), hx⟩, idx x.1.2.1 x.1.2.2 x.2.symm)) else none
    have hstep : ∀ t b a c, ∀ hac : a ≠ c, a ≠ b → c ≠ b → back ⟨(t, a, c), hac⟩ =
        back ⟨((T.neighbourSide t b).1, T.gluingPerm t b a, T.gluingPerm t b c),
          (T.gluingPerm t b).injective.ne hac⟩ := by
      intro t b a c hac hab hcb
      have hcusp := T.cuspAt_neighbourSide (t := t) hab
      by_cases hq : T.cuspAt t a = h
      swap
      · simp only [back, hq, hcusp, dite_false]
      simp only [back, hq, hcusp, dite_true, Option.some.injEq]
      obtain ⟨k, rfl⟩ := exists_slot a c hac.symm
      obtain ⟨m, rfl⟩ := exists_slot a b hab.symm
      have hi : idx a (slot a k) hac.symm = k := slot_injective _ _ _ (hidx _ _ _)
      have hkm : k ≠ m := fun e => hcb (by rw [e])
      obtain rfl | rfl : m = k + 2 ∨ m = k + 1 := by
        exact (by decide : ∀ k m : Fin 3, k ≠ m → m = k + 2 ∨ m = k + 1) k m hkm
      · obtain ⟨p', hp', hne, h1, h2, h3, h4⟩ := exists_partner hT (h := h) (⟨(t, a), hq⟩, k)
        refine Quot.sound ?_
        rw [hi]
        have hp'2 :
            idx _ _ ((T.gluingPerm t (slot a (k + 2))).injective.ne hac).symm + 2 = p'.2 := by
          have e : slot (T.gluingPerm t (slot a (k + 2)) a) (idx _ _
              ((T.gluingPerm t (slot a (k + 2))).injective.ne hac).symm) =
              slot (T.gluingPerm t (slot a (k + 2)) a) (p'.2 + 1) := by
            rw [hidx, ← h2, h4]
          rw [slot_injective _ _ _ e, add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero]
        refine ⟨?_, ?_⟩ <;> simp only [hp'2]
        · refine fun e => hne ?_
          rw [e]
          exact Prod.ext (Subtype.ext (Prod.ext h1 h2)) rfl
        · refine (cuspTriangulation_eq_iff (p := (⟨(t, a), hq⟩, k))
            (p' := (⟨(_, _), hcusp.trans hq⟩, p'.2))).2 (Or.inr ?_)
          rw [← hp']
          exact congrArg sideName (Prod.ext (Subtype.ext (Prod.ext h1.symm h2.symm)) rfl)
      · obtain ⟨p', hp', hne, h1, h2, h3, h4⟩ :=
          exists_partner hT (h := h) (⟨(t, a), hq⟩, k + 2)
        simp only [show k + 2 + 2 = k + 1 from (by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) k]
          at h1 h2 h3 h4 hp'
        simp only [show k + 2 + 1 = k from (by decide : ∀ k : Fin 3, k + 2 + 1 = k) k] at h3
        refine (Quot.sound ?_).symm
        rw [hi]
        have hp'2 : idx _ _ ((T.gluingPerm t (slot a (k + 1))).injective.ne hac).symm = p'.2 := by
          refine slot_injective (T.gluingPerm t (slot a (k + 1)) a) _ _ ?_
          rw [hidx, ← h2, h3]
        refine ⟨?_, ?_⟩ <;> simp only [hp'2]
        · refine fun e => hne ?_
          rw [← e]
          exact Prod.ext (Subtype.ext (Prod.ext h1 h2)) rfl
        · refine ((cuspTriangulation_eq_iff (p := (⟨(t, a), hq⟩, k + 2))
            (p' := (⟨(_, _), hcusp.trans hq⟩, p'.2))).2 (Or.inr ?_)).symm
          rw [← hp']
          exact congrArg sideName (Prod.ext (Subtype.ext (Prod.ext h1.symm h2.symm)) rfl)
    obtain ⟨g, hg⟩ := T.exists_lift_cuspVertex back hstep
    refine fun u v huv => ?_
    induction u using Quot.ind with | _ p =>
    induction v using Quot.ind with | _ q =>
    have hp : ∀ r : Triangle T h × Fin 3, g (vertexOf r) = some (Quot.mk _ r) := fun r => by
      rw [vertexOf, hg]
      simp only [back, r.1.2, dite_true, Option.some.injEq]
      exact congrArg _ (Prod.ext rfl (slot_injective _ _ _ (hidx _ _ _)))
    have := congrArg g (show vertexOf p = vertexOf q from congrArg Subtype.val huv)
    rw [hp, hp] at this
    exact Option.some.inj this
  · rintro ⟨v, hv⟩
    obtain ⟨⟨⟨t, a, c⟩, hac⟩, rfl⟩ := Quot.exists_rep v
    obtain ⟨k, rfl⟩ := exists_slot a c (Ne.symm hac)
    exact ⟨Quot.mk _ (⟨(t, a), hv⟩, k), rfl⟩

open Surface in
include hT in
/-- The triangles at a cusp without their corners form a connected space. -/
theorem connectedSpace_idealRealization :
    ConnectedSpace (IdealRealization (cuspTriangulation T h)) := by
  classical
  let C := ConnectedComponents (IdealRealization (cuspTriangulation T h))
  let mkC : Triangle T h → C := fun q => ConnectedComponents.mk
    (IdealRealization.mk (cuspTriangulation T h) q ⟨_, IdealRealization.centre.2⟩)
  have hconst : ∀ (q : Triangle T h) (x : idealTriangle),
      ConnectedComponents.mk (IdealRealization.mk (cuspTriangulation T h) q x) = mkC q := fun q x =>
    (isPreconnected_range (ConnectedComponents.continuous_coe.comp
      (IdealRealization.continuous_mk (cuspTriangulation T h) q))).subsingleton ⟨x, rfl⟩ ⟨_, rfl⟩
  let Φ : T.Tet × Fin 4 → Option C := fun z =>
    if hz : T.cuspAt z.1 z.2 = h then some (mkC ⟨z, hz⟩) else none
  have hΦ : ∀ z z', T.VertexStep z z' → Φ z = Φ z' := by
    rintro ⟨t, a⟩ z' hzz'
    obtain ⟨f, ht, ha, rfl⟩ := id hzz'
    dsimp only at ht ha
    subst ht
    have hcusp : T.cuspAt (T.side (f, false)).1 a = T.cuspAt _ _ := Quot.sound hzz'
    by_cases hz : T.cuspAt (T.side (f, false)).1 a = h
    swap
    · simp only [Φ, hz, ← hcusp, dite_false]
    simp only [Φ, hz, ← hcusp, dite_true, Option.some.injEq]
    obtain ⟨m, hm⟩ := exists_slot a _ (Ne.symm ha)
    obtain ⟨k, rfl⟩ : ∃ k, k + 2 = m := ⟨m + 1, (by decide : ∀ m : Fin 3, m + 1 + 2 = m) m⟩
    obtain ⟨p', hp', hne, h1, h2, -⟩ := exists_partner hT (h := h) (⟨(_, a), hz⟩, k)
    simp only [hm, neighbourSide_side_false, gluingPerm_side_false] at h1 h2
    have key : IdealRealization.mk (cuspTriangulation T h) ⟨(_, a), hz⟩
        ⟨_, sideAt_mem k (t := 1 / 2) (by norm_num) (by norm_num)⟩ =
        IdealRealization.mk (cuspTriangulation T h) p'.1 ⟨_, sideAt_mem p'.2 (t := 1 / 2)
          (by norm_num) (by norm_num)⟩ := by
      refine IdealRealization.mk_eq_mk_of_glued ⟨k, p'.2, fun e => hne e.symm,
        cuspTriangulation_eq_iff.2 (Or.inr hp'), sideAt_add_two k _, sideAt_add_two p'.2 _,
        ?_, ?_⟩ <;>
      simp only [sideAt_self, sideAt_add_one] <;> norm_num
    have := congrArg ConnectedComponents.mk key
    rw [hconst, hconst] at this
    refine this.trans (congrArg mkC (Subtype.ext ?_))
    exact Prod.ext h1 h2
  obtain ⟨⟨t, a⟩, hrep⟩ := Quot.exists_rep h
  have hall : ∀ q : Triangle T h, mkC q = mkC ⟨(t, a), hrep⟩ := fun q => by
    have e : Quot.lift Φ hΦ (T.cuspAt q.1.1 q.1.2) = Quot.lift Φ hΦ (T.cuspAt t a) :=
      congrArg _ (q.2.trans hrep.symm)
    change Φ q.1 = Φ (t, a) at e
    simp only [Φ, q.2, show T.cuspAt t a = h from hrep, dite_true, Option.some.injEq] at e
    exact e
  have hsub : ∀ z z' : IdealRealization (cuspTriangulation T h),
      ConnectedComponents.mk z = ConnectedComponents.mk z' := fun z z' => by
    obtain ⟨q, x, rfl⟩ := IdealRealization.exists_rep z
    obtain ⟨q', x', rfl⟩ := IdealRealization.exists_rep z'
    rw [hconst, hconst, hall, hall q']
  refine connectedSpace_iff_connectedComponent.2
    ⟨IdealRealization.mk (cuspTriangulation T h) ⟨(t, a), hrep⟩ ⟨_, IdealRealization.centre.2⟩,
      Set.eq_univ_of_forall fun z => ?_⟩
  exact ConnectedComponents.coe_eq_coe'.1 (hsub z _)

open Surface in
/-- **The closed triangles at a torus cusp glue to a torus.** -/
theorem nonempty_homeomorph_torus (hT : T.IsTorusCusped) (h : T.Cusp) :
    Nonempty (ClosedRealization (cuspTriangulation T h) ≃ₜ Circle × Circle) := by
  classical
  have : ConnectedSpace (IdealRealization (cuspTriangulation T h)) :=
    connectedSpace_idealRealization hT.1
  have : Fact (SideLeTwo (cuspTriangulation T h)) := ⟨sideLeTwo⟩
  obtain ⟨⟨t, a⟩, hrep⟩ := Quot.exists_rep h
  have : Nonempty (Triangle T h) := ⟨⟨(t, a), hrep⟩⟩
  obtain ⟨g, htype, hcount⟩ := IdealRealization.exists_isOfType (side := cuspTriangulation T h)
    sideLeTwo exists_side_eq_edge exists_ne_side_eq
  have hg : g = 1 := by
    have hE := two_mul_card_edge (T := T) (h := h)
    have hV := hT.2 h
    have hV' : 2 * Nat.card {v : T.CuspVertex // CuspVertex.cusp T v = h} =
        Nat.card (Triangle T h) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype]
      convert hV using 3
    rw [card_quot_cornerGlued hT.1, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      at hcount
    simp only [Edge, Triangle] at hE hV'
    omega
  subst hg
  obtain ⟨K, _, _, _, -, V, P, -, -, -, -, -, hK, -, hPside, -⟩ :=
    IdealRealization.exists_closedTriangulation (side := cuspTriangulation T h) exists_side_eq_edge
      not_isBoundarySide htype
  obtain ⟨D, Q, -, -, -, hQ, ⟨e⟩⟩ := hK
  have huniv : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪ (Q : Set (standard 1)))ᶜ = Set.univ := by
    simp [Finset.card_eq_zero.1 hQ]
  exact ⟨(hPside ▸ P.toHomeomorph).trans (e.trans ((Homeomorph.setCongr huniv).trans
    ((Homeomorph.Set.univ _).trans torusHomeomorphStandard.symm)))⟩

end SpineCalculus.CuspPattern

end
