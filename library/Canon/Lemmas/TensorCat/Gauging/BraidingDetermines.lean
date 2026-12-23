/-
A braided crossed structure is determined by the braiding of the equivariant objects.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.TensorCat.Gauging.EquivariantBraiding
import Mathlib.CategoryTheory.Retract

/-!
# The braiding of the equivariant objects determines the crossed braiding

Let a group `G` act on a linear monoidal category `C`.  A braided `G`-crossed structure with this
action induces a braiding of the equivariant objects.  This braiding determines the degrees of the
objects and the crossed braiding, if there are enough equivariant objects: every object of `C` is a
retract of one, and one of them contains copies of the unit object that `G` permutes.

## Main results

* `TensorCat.BraidedGCrossed.eq_of_equivariantBraiding`: two structures with the same action that
  induce the same braiding are equal.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat.BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The exchange of a homogeneous object with an equivariant one. -/
theorem flipIso_hom_of_mem (S : BraidedGCrossed k G C) {g : G} {W : C}
    (hW : S.grading.component g W) (Y : Equivariant S.action) :
    (S.flipIso W Y).hom = (S.braiding g W hW Y.obj).hom ≫ (Y.u g).hom ▷ W := by
  have h := S.whiskerRight_comp_flipIso hW (𝟙 W) Y
  rwa [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h

/-- The exchange of two equivariant objects is the induced braiding. -/
theorem flipIso_hom_eq (S : BraidedGCrossed k G C) {b : BraidedCategory (Equivariant S.action)}
    (hb : S.IsEquivariantBraiding b) (X Y : Equivariant S.action) :
    (S.flipIso X.obj Y).hom = (b.braiding X Y).hom.1 :=
  S.grading.whiskerRight_hom_ext fun g W hW j =>
    (S.whiskerRight_comp_flipIso hW j Y).trans (hb X Y g W hW j).symm

/-- Let `g` take the copy `i` of the unit object in an equivariant object to the copy `i'`.  Past an
object of degree `g`, the copy `i` becomes `i'`. -/
theorem whiskerLeft_comp_flipIso (S : BraidedGCrossed k G C) {Y : Equivariant S.action}
    {i i' : 𝟙_ C ⟶ Y.obj} {g : G} {W : C} (hW : S.grading.component g W)
    (h : ε (S.action.F g) ≫ (S.action.F g).map i ≫ (Y.u g).hom = i') :
    W ◁ i ≫ (S.flipIso W Y).hom =
      ((S.braiding g W hW (𝟙_ C)).hom ≫ η (S.action.F g) ▷ W) ≫ i' ▷ W := by
  rw [S.flipIso_hom_of_mem hW, reassoc_of% S.braiding_naturality_right g W hW i, ← h,
    Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, Functor.Monoidal.η_ε_assoc]

variable [DecidableEq G]

/-- Let an equivariant object contain copies `i g` of the unit object, and let `g` take `i 1` to
`i g`.  An object past which `i 1` becomes `i g` has degree `g`. -/
theorem component_of_flipIso (S : BraidedGCrossed k G C) {Y : Equivariant S.action}
    {i : G → (𝟙_ C ⟶ Y.obj)} {p : G → (Y.obj ⟶ 𝟙_ C)}
    (hi : ∀ g, ε (S.action.F g) ≫ (S.action.F g).map (i 1) ≫ (Y.u g).hom = i g)
    (hp : ∀ g h, i g ≫ p h = if g = h then 𝟙 _ else 0) {g : G} {W : C}
    {θ : W ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ W} (hW : W ◁ i 1 ≫ (S.flipIso W Y).hom = θ ≫ i g ▷ W) :
    S.grading.component g W := by
  have := S.grading.monoidalPreadditive
  refine S.grading.of_proj_eq_zero fun a ha => ?_
  obtain ⟨n, d, V, ι, π, hV, hs⟩ := S.grading.exists_sum_homogeneous W
  rw [← Category.id_comp (S.grading.proj a W), ← hs, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Category.assoc, S.grading.comp_proj_of_mem (hV j)]
  split_ifs with hj
  · subst hj
    have h1 := S.whiskerLeft_comp_flipIso (hV j) (hi (d j))
    have h2 : (π j ▷ 𝟙_ C ≫ (S.braiding (d j) (V j) (hV j) (𝟙_ C)).hom ≫
        η (S.action.F (d j)) ▷ V j) ≫ i (d j) ▷ V j = θ ≫ 𝟙_ C ◁ π j ≫ i g ▷ V j := by
      rw [Category.assoc, ← h1, ← whisker_exchange_assoc, S.flipIso_naturality_left,
        reassoc_of% hW, whisker_exchange]
    have h3 := congrArg (· ≫ p (d j) ▷ V j) h2
    simp only [Category.assoc, ← comp_whiskerRight, hp, if_pos, if_neg (Ne.symm ha),
      Category.comp_id, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero] at h3
    have h4 : π j ▷ 𝟙_ C = 0 := by
      rwa [← Category.assoc, Preadditive.IsIso.comp_right_eq_zero,
        Preadditive.IsIso.comp_right_eq_zero] at h3
    rw [← cancel_epi (ρ_ W).hom, ← rightUnitor_naturality_assoc, h4, Limits.zero_comp,
      Limits.comp_zero]
  · exact Limits.comp_zero

/-- **The braiding of the equivariant objects determines the crossed braiding.**  Let two braided
`G`-crossed structures have the same action, and let them induce the same braiding between the
equivariant objects with the property `P`.  They are equal if every object is a retract of one with
this property, and one of these contains copies `i g` of the unit object such that `g` takes `i 1`
to `i g`. -/
theorem eq_of_equivariantBraiding {S S' : BraidedGCrossed k G C} {T : GroupAction G C}
    (h : S.action = T) (h' : S'.action = T) {b b' : BraidedCategory (Equivariant T)}
    (hb : S.IsEquivariantBraiding (h ▸ b)) (hb' : S'.IsEquivariantBraiding (h' ▸ b'))
    {P : ObjectProperty (Equivariant T)}
    (hP : ∀ X Y, P X → P Y → (b.braiding X Y).hom = (b'.braiding X Y).hom)
    (hr : ∀ W : C, ∃ X, P X ∧ Nonempty (Retract W X.obj)) {Y : Equivariant T} (hY : P Y)
    {i : G → (𝟙_ C ⟶ Y.obj)} {p : G → (Y.obj ⟶ 𝟙_ C)}
    (hi : ∀ g, ε (T.F g) ≫ (T.F g).map (i 1) ≫ (Y.u g).hom = i g)
    (hp : ∀ g h, i g ≫ p h = if g = h then 𝟙 _ else 0) : S = S' := by
  subst h
  obtain ⟨γ, A, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := S
  obtain ⟨γ', A', c', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := S'
  obtain rfl : A' = A := h'
  let R : BraidedGCrossed k G C := ⟨γ, A', c, h1, h2, h3, h4, h5, h6, h7, h8⟩
  let R' : BraidedGCrossed k G C := ⟨γ', A', c', h1', h2', h3', h4', h5', h6', h7', h8'⟩
  have hflip (W : C) {Y : Equivariant A'} (hY : P Y) :
      (R.flipIso W Y).hom = (R'.flipIso W Y).hom := by
    obtain ⟨X, hX, ⟨r⟩⟩ := hr W
    have e (Q : BraidedGCrossed k G C) (Y : Equivariant Q.action) :
        (Q.flipIso W Y).hom = r.i ▷ Y.obj ≫ (Q.flipIso X.obj Y).hom ≫ Y.obj ◁ r.r := by
      rw [← Q.flipIso_naturality_left, ← comp_whiskerRight_assoc, r.retract, id_whiskerRight,
        Category.id_comp]
    refine (e R Y).trans (Eq.trans (congrArg (fun t => r.i ▷ Y.obj ≫ t ≫ Y.obj ◁ r.r) ?_)
      (e R' Y).symm)
    exact (flipIso_hom_eq R hb X Y).trans ((congrArg Subtype.val (hP X Y hX hY)).trans
      (flipIso_hom_eq R' hb' X Y).symm)
  have hγ : γ.component = γ'.component := funext fun g => funext fun W => propext
    ⟨fun hW => R'.component_of_flipIso hi hp ((congrArg (W ◁ i 1 ≫ ·) (hflip W hY).symm).trans
      (R.whiskerLeft_comp_flipIso hW (hi g))),
    fun hW => R.component_of_flipIso hi hp ((congrArg (W ◁ i 1 ≫ ·) (hflip W hY)).trans
      (R'.whiskerLeft_comp_flipIso hW (hi g)))⟩
  obtain ⟨γ, _, _, _, _, _, _, _, _, _⟩ := γ
  obtain ⟨γ', _, _, _, _, _, _, _, _, _⟩ := γ'
  obtain rfl : γ = γ' := hγ
  obtain rfl : c = c' := by
    funext g W hW N
    obtain ⟨X, hX, ⟨r⟩⟩ := hr N
    have h := hflip W hX
    have e : (c g W hW X.obj).hom = (c' g W hW X.obj).hom := by
      have h9 := (R.flipIso_hom_of_mem hW X).symm.trans (h.trans (R'.flipIso_hom_of_mem hW X))
      exact (cancel_mono ((X.u g).hom ▷ W)).1 h9
    refine Iso.ext ?_
    have e' (Q : BraidedGCrossed k G C) (hW : Q.grading.component g W) :
        (Q.braiding g W hW N).hom =
          W ◁ r.i ≫ (Q.braiding g W hW X.obj).hom ≫ (Q.action.F g).map r.r ▷ W := by
      rw [← Q.braiding_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc, r.retract,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (e' R hW).trans ((congrArg (fun t => W ◁ r.i ≫ t ≫ (A'.F g).map r.r ▷ W) e).trans
      (e' R' hW).symm)
  rfl

end TensorCat.BraidedGCrossed
