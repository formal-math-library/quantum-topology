import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.LinkHomology.AlternatingOrientation
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Square
import Canon.Other.Proofs.LinkHomology.Khovanov.Bracket

/-!
# The edges of the cube of resolutions of a planar diagram are saddles

On the slots together with the free circles, the circles of a state are the classes of a
partition. Changing one crossing of a planar diagram from the `A`- to the `B`-smoothing makes two
classes into one or one into two, and the cube's edge coefficient is then the saddle matrix.
-/

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram) (B : Finset (Fin D.numCrossings))

/-- The circle of a state through a slot, or a free circle. -/
def circleOf : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → D.Circle B :=
  Sum.elim (D.circleThrough B) Sum.inr

/-- The partition of slots and free circles into the circles of a state. -/
abbrev circleSetoid : Setoid ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :=
  Setoid.ker (D.circleOf B)

theorem circleOf_surjective : Function.Surjective (D.circleOf B) := by
  rintro (⟨C, hC⟩ | i)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨.inl x, rfl⟩
  · exact ⟨.inr i, rfl⟩

theorem circleThrough_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.circleThrough B x = D.circleThrough B y ↔ D.stateSetoid B x y := by
  have hmem : ∀ u v, v ∈ D.circleSlots B u ↔ D.stateSetoid B u v := fun u v =>
    mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive B).injective
  simp only [circleThrough, Sum.inl.injEq, Subtype.mk.injEq]
  constructor
  · intro h
    exact (hmem x y).1 (h ▸ (hmem y y).2 (Setoid.refl' _ y))
  · intro h
    ext z
    rw [hmem, hmem]
    exact ⟨fun hz => Setoid.trans' _ (Setoid.symm' _ h) hz, fun hz => Setoid.trans' _ h hz⟩

theorem circleSetoid_inl_iff {x y : Fin D.numCrossings × Fin 4} :
    D.circleSetoid B (.inl x) (.inl y) ↔ D.stateSetoid B x y :=
  D.circleThrough_eq_iff B

lemma circleThrough_edge (x : Fin D.numCrossings × Fin 4) :
    D.circleThrough B (D.edge x) = D.circleThrough B x :=
  ((D.circleThrough_eq_iff B).2 (.rel _ _ (Or.inl rfl))).symm

lemma circleThrough_smoothPartner (x : Fin D.numCrossings × Fin 4) :
    D.circleThrough B (D.smoothPartner B x) = D.circleThrough B x :=
  ((D.circleThrough_eq_iff B).2 (.rel _ _ (Or.inr rfl))).symm

variable {D}

/-- At a crossing of a checkerboard-shaded diagram, changing from the `A`- to the `B`-smoothing
merges two circles or splits one. -/
theorem Shading.isMerge_or_isMerge (S : D.Shading) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) :
    (¬ D.stateSetoid B (a, 0) (a, 2) ∧
        LinkHomology.IsMerge (D.stateSetoid B) (D.stateSetoid (insert a B)) (a, 0) (a, 2)) ∨
      (D.stateSetoid B (a, 0) (a, 2) ∧
        LinkHomology.IsMerge (D.stateSetoid (insert a B)) (D.stateSetoid B) (a, 0) (a, 2)) := by
  -- colour the slots so that `(a, 0)` has colour `true`
  let ε := fun x => S.shaded x == S.shaded (a, 0)
  have hflip : ∀ x y, S.shaded y = !S.shaded x → ε y = !ε x := fun x y h => by
    cases hx : S.shaded x <;> cases ha0 : S.shaded (a, 0) <;> simp [ε, h, hx, ha0]
  have hpart : ∀ B' x, S.shaded (D.smoothPartner B' x) = !S.shaded x := by
    rintro B' ⟨c, s⟩
    have h0 := S.shaded_turn (c, 0)
    have h1 := S.shaded_turn (c, 1)
    have h2 := S.shaded_turn (c, 2)
    simp only [turn, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl] at h0 h1 h2
    by_cases hc : c ∈ B' <;> simp only [smoothPartner, hc, if_true, if_false] <;>
      fin_cases s <;> simp [h0, h1, h2]
  refine LinkHomology.isMerge_or_isMerge_of_alternating ε D.edge_edge
    (D.smoothPartner_involutive B) (fun x => hflip x _ (S.shaded_edge x))
    (fun x => hflip x _ (hpart B x)) (D.smoothPartner_involutive (insert a B))
    (fun x => hflip x _ (hpart _ x)) (by simp [ε]) ?_ (by simp) ?_ ?_ ?_
  · simpa [ε] using S.shaded_add_two a 0
  · simp [smoothPartner, ha]
  · simp [smoothPartner, ha]
  · rintro ⟨c, s⟩ h0 h2 h0' h2'
    refine D.smoothPartner_of_iff ?_
    have hc : c ≠ a := by
      rintro rfl
      simp [smoothPartner, ha, Prod.mk.injEq] at h0 h2 h0' h2'
      omega
    simp [hc]

/-- At a crossing of a planar diagram, changing from the `A`- to the `B`-smoothing merges two
circles or splits one. -/
theorem IsPlanar.isMerge_or_isMerge (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) :
    (¬ D.stateSetoid B (a, 0) (a, 2) ∧
        LinkHomology.IsMerge (D.stateSetoid B) (D.stateSetoid (insert a B)) (a, 0) (a, 2)) ∨
      (D.stateSetoid B (a, 0) (a, 2) ∧
        LinkHomology.IsMerge (D.stateSetoid (insert a B)) (D.stateSetoid B) (a, 0) (a, 2)) :=
  let ⟨S⟩ := hD.nonempty_shading
  S.isMerge_or_isMerge ha

open LinkHomology in
/-- The partition of slots and free circles undergoes the same merge as that of the slots. -/
theorem isMerge_circleSetoid {B B' : Finset (Fin D.numCrossings)}
    {p q : Fin D.numCrossings × Fin 4}
    (h : IsMerge (D.stateSetoid B) (D.stateSetoid B') p q) :
    IsMerge (D.circleSetoid B) (D.circleSetoid B') (.inl p) (.inl q) := by
  refine ⟨fun h' => h.not_rel ((D.circleSetoid_inl_iff B).1 h'), ?_⟩
  ext x y
  rcases x with x | i <;> rcases y with y | j
  · rw [joinPair_apply, D.circleSetoid_inl_iff, h.rel_iff]
    simp only [D.circleSetoid_inl_iff]
  all_goals simp [joinPair_apply, circleOf, circleThrough]

/-- Every edge of the cube of resolutions of a planar diagram is a saddle. -/
theorem IsPlanar.isSaddle (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) :
    LinkHomology.IsSaddle (D.circleSetoid B) (D.circleSetoid (insert a B))
      (.inl (a, 0)) (.inl (a, 2)) :=
  (hD.isMerge_or_isMerge ha).imp (fun h => isMerge_circleSetoid h.2)
    fun h => isMerge_circleSetoid h.2

end UnorientedDiagram

namespace LinkHomology

open UnorientedDiagram

variable {D : UnorientedDiagram}

/-- A labelling of the circles of a state, read on slots and free circles. -/
noncomputable def labellingEquiv (B : Finset (Fin D.numCrossings)) :
    (D.Circle B → KhovanovLabel) ≃ Labelling (D.circleSetoid B) where
  toFun l := ⟨l ∘ D.circleOf B, fun _ _ h => congrArg l h⟩
  invFun l C := l.1 (Function.surjInv (D.circleOf_surjective B) C)
  left_inv l := funext fun C => congrArg l (Function.surjInv_eq (D.circleOf_surjective B) C)
  right_inv l := Subtype.ext (funext fun z =>
    l.2 _ _ (Function.surjInv_eq (D.circleOf_surjective B) (D.circleOf B z)))

theorem labellingEquiv_apply (B : Finset (Fin D.numCrossings)) (l : D.Circle B → KhovanovLabel)
    (z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    (labellingEquiv B l).1 z = l (D.circleOf B z) := rfl

/-- On a saddle the edge coefficient of the cube is the entry of the saddle matrix. -/
theorem edgeCoeff_eq_saddleMatrix {R : Type*} [CommRing R] (h t : R)
    {B B' : Finset (Fin D.numCrossings)} {a : Fin D.numCrossings}
    (hs : IsSaddle (D.circleSetoid B) (D.circleSetoid B') (.inl (a, 0)) (.inl (a, 2)))
    (l : D.Circle B → KhovanovLabel) (l' : D.Circle B' → KhovanovLabel) :
    KhovanovGenerator.edgeCoeff h t a ⟨B, l⟩ ⟨B', l'⟩ =
      saddleMatrix h t (D.circleSetoid B) (D.circleSetoid B') (.inl (a, 0)) (.inl (a, 2))
        (labellingEquiv B l) (labellingEquiv B' l') := by
  classical
  have hagree : KhovanovGenerator.AgreeAwayFrom a ⟨B, l⟩ ⟨B', l'⟩ ↔
      ∀ z, ¬ D.circleSetoid B z (.inl (a, 0)) → ¬ D.circleSetoid B z (.inl (a, 2)) →
        (labellingEquiv B l).1 z = (labellingEquiv B' l').1 z := by
    constructor
    · rintro ⟨hx, hi⟩ (x | i) h0 h2
      · exact hx x h0 h2
      · exact hi i
    · intro H
      exact ⟨fun x h0 h2 => H (.inl x) h0 h2,
        fun i => H (.inr i) (by simp [circleOf, circleThrough]) (by simp [circleOf, circleThrough])⟩
  simp only [KhovanovGenerator.edgeCoeff, saddleMatrix, hagree, labellingEquiv_apply]
  rcases hs with hm | hm
  · have h0 : D.circleThrough B (a, 0) ≠ D.circleThrough B (a, 2) := hm.not_rel
    rw [if_neg (hm.not_rel)]
    simp only [if_pos h0]
    congr
  · have h0 : D.circleThrough B (a, 0) = D.circleThrough B (a, 2) := hm.rel
    have h1 : D.circleThrough B' (a, 0) ≠ D.circleThrough B' (a, 2) := hm.not_rel
    rw [if_pos hm.rel]
    simp only [if_neg (not_not.2 h0), if_pos h1]
    congr

end LinkHomology

end Canon
