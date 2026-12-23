/-
A strand passes through a loop coloured by the sum of the simple objects.
-/
import Canon.Lemmas.StringNet.NegBlock
import Canon.Lemmas.StringNet.ThetaRotation

/-!
# A strand passes through a loop coloured by all simple objects

Let a loop coloured `A` run between two parallel strands. Cut along the strands, the loop is a
cap `𝟙 ⟶ A ⊗ Aᘁ` at one end and a cup `A ⊗ Aᘁ ⟶ 𝟙` at the other. This file proves, in a
spherical fusion category, that the sum over the classes of simple objects of the dimension
times the loop on the left of a strand `Z` is the same sum with the loop on the right of `Z`,
up to morphisms that act on the two sides of the loop separately and may be moved from one end
to the other.

The morphisms that may be moved are accounted for by a family `Φ` of bilinear maps, one for
every pair of colours `Y₁`, `Y₂`, on the morphisms `Z ⟶ Y₁ ⊗ Y₂` and `Y₁ ⊗ Y₂ ⟶ Z`, with
`Φ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ ex ((g₁ ⊗ₘ g₂) ≫ co)`.

## Main results

* `StringNet.sum_scalarDim_smul_loopLeft_eq_sum_loopRight`: the loop passes through the strand.
* `StringNet.sum_scalarDim_smul_frameOut_capLeft_eq`: the same for a strand between other
  strands.
* `StringNet.sum_scalarDim_smul_splitLeg_eq_sum_splitLeg_unit_right`: the loop between the two
  strands of a leg, in the form of `StringNet.splitLeg` and `StringNet.joinLeg`, passes to the
  right of both strands.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat TensorNetwork StateSum

section Defs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The cap of a loop coloured `A` on the left of a strand `Z`. -/
def capLeft (A Z : C) : Z ⟶ A ⊗ ((Aᘁ : C) ⊗ Z) :=
  (λ_ Z).inv ≫ η_ A (Aᘁ : C) ▷ Z ≫ (α_ A (Aᘁ : C) Z).hom

/-- The cup of a loop coloured `A` on the left of a strand `Z`. -/
def cupLeft (A Z : C) : A ⊗ ((Aᘁ : C) ⊗ Z) ⟶ Z :=
  (α_ A (Aᘁ : C) Z).inv ≫ pivotalEvaluation A ▷ Z ≫ (λ_ Z).hom

/-- The cap of a loop coloured `A` on the right of a strand `Z`. -/
def capRight (A Z : C) : Z ⟶ (Z ⊗ A) ⊗ (Aᘁ : C) :=
  (ρ_ Z).inv ≫ Z ◁ η_ A (Aᘁ : C) ≫ (α_ Z A (Aᘁ : C)).inv

/-- The cup of a loop coloured `A` on the right of a strand `Z`. -/
def cupRight (A Z : C) : (Z ⊗ A) ⊗ (Aᘁ : C) ⟶ Z :=
  (α_ Z A (Aᘁ : C)).hom ≫ Z ◁ pivotalEvaluation A ≫ (ρ_ Z).hom

end Defs

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [PivotalCategoryB C] in
/-- The cap on the right of the strand `Z`, followed by a vertex `c : Z ⊗ J ⟶ I`, is the cap on
the left of `Z` followed by the bent vertex. -/
theorem capRight_comp_whiskerRight {I J Z : C} (c : Z ⊗ J ⟶ I) :
    capRight J Z ≫ c ▷ (Jᘁ : C) = capLeft I Z ≫ I ◁ thetaIn c := by
  simp only [capRight, capLeft, Category.assoc]
  exact (coevaluation_comp_whiskerLeft_thetaIn c).symm

/-- A vertex `c' : I ⟶ Z ⊗ J` followed by the cup on the right of the strand `Z` is the bent
vertex followed by the cup on the left of `Z`. -/
theorem whiskerRight_comp_cupRight {I J Z : C} (c' : I ⟶ Z ⊗ J) :
    c' ▷ (Jᘁ : C) ≫ cupRight J Z = I ◁ thetaOut c' ≫ cupLeft I Z := by
  simp only [cupRight, cupLeft]
  exact (whiskerLeft_thetaOut_comp c').symm

end Slide

section Balanced

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A family of bilinear maps in which tensor products of two morphisms may be moved from the
first argument to the second does not change when the two colours are replaced by isomorphic
ones. -/
theorem apply_comp_tensorHom_iso {W W' : C} {N : Type*} [AddCommGroup N] [Module k N]
    (Φ : ∀ Y₁ Y₂ : C, (W ⟶ Y₁ ⊗ Y₂) →ₗ[k] (Y₁ ⊗ Y₂ ⟶ W') →ₗ[k] N)
    (hΦ : ∀ {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) (ex : W ⟶ Y₁' ⊗ Y₂')
      (co : Y₁ ⊗ Y₂ ⟶ W'), Φ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co))
    {Y₁ Y₂ Y₁' Y₂' : C} (γ₁ : Y₁' ≅ Y₁) (γ₂ : Y₂' ≅ Y₂) (ex : W ⟶ Y₁' ⊗ Y₂')
    (co : Y₁' ⊗ Y₂' ⟶ W') :
    Φ Y₁ Y₂ (ex ≫ (γ₁.hom ⊗ₘ γ₂.hom)) ((γ₁.inv ⊗ₘ γ₂.inv) ≫ co) = Φ Y₁' Y₂' ex co := by
  rw [hΦ, ← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp]

end Balanced

section Frame

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism from a strand `Z` to two strands, between the strands `L` and `R`. -/
def frameOut (L R : C) {Z Y₁ Y₂ : C} (ex : Z ⟶ Y₁ ⊗ Y₂) :
    L ⊗ (Z ⊗ R) ⟶ (L ⊗ Y₁) ⊗ (Y₂ ⊗ R) :=
  L ◁ (ex ▷ R) ≫ (𝟙 _ ⊗≫ 𝟙 _ : L ⊗ ((Y₁ ⊗ Y₂) ⊗ R) ⟶ (L ⊗ Y₁) ⊗ (Y₂ ⊗ R))

/-- A morphism from two strands to a strand `Z`, between the strands `L` and `R`. -/
def frameIn (L R : C) {Z Y₁ Y₂ : C} (co : Y₁ ⊗ Y₂ ⟶ Z) :
    (L ⊗ Y₁) ⊗ (Y₂ ⊗ R) ⟶ L ⊗ (Z ⊗ R) :=
  (𝟙 _ ⊗≫ 𝟙 _ : (L ⊗ Y₁) ⊗ (Y₂ ⊗ R) ⟶ L ⊗ ((Y₁ ⊗ Y₂) ⊗ R)) ≫ L ◁ (co ▷ R)

/-- Framing is natural in the two halves of an outgoing morphism. -/
theorem frameOut_comp_tensorHom (L R : C) {Z Y₁ Y₂ Y₁' Y₂' : C} (ex : Z ⟶ Y₁' ⊗ Y₂')
    (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) :
    frameOut L R (ex ≫ (g₁ ⊗ₘ g₂)) = frameOut L R ex ≫ (L ◁ g₁ ⊗ₘ g₂ ▷ R) := by
  dsimp only [frameOut]
  monoidal

/-- Framing is natural in the two halves of an incoming morphism. -/
theorem tensorHom_comp_frameIn (L R : C) {Z Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁)
    (g₂ : Y₂' ⟶ Y₂) (co : Y₁ ⊗ Y₂ ⟶ Z) :
    frameIn L R ((g₁ ⊗ₘ g₂) ≫ co) = (L ◁ g₁ ⊗ₘ g₂ ▷ R) ≫ frameIn L R co := by
  dsimp only [frameIn]
  monoidal

end Frame

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **A strand passes through a loop coloured by all simple objects.** Let `Φ` be a family of
bilinear maps on the morphisms `Z ⟶ Y₁ ⊗ Y₂` and `Y₁ ⊗ Y₂ ⟶ Z`, for all objects `Y₁` and `Y₂`,
such that a tensor product of two morphisms may be moved from the first argument to the second.
In a spherical fusion category the sum over the classes `i` of simple objects of the dimension
of `i.out` times the value of `Φ` at the cap and the cup of a loop coloured `i.out` on the left
of the strand `Z` is the same sum for the loops on the right of `Z`. -/
theorem sum_scalarDim_smul_loopLeft_eq_sum_loopRight (hC : IsFusion k C)
    [Fintype (SimpleClass C)] (Z : C) {N : Type*} [AddCommGroup N] [Module k N]
    (Φ : ∀ Y₁ Y₂ : C, (Z ⟶ Y₁ ⊗ Y₂) →ₗ[k] (Y₁ ⊗ Y₂ ⟶ Z) →ₗ[k] N)
    (hΦ : ∀ {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) (ex : Z ⟶ Y₁' ⊗ Y₂')
      (co : Y₁ ⊗ Y₂ ⟶ Z), Φ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co)) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
        Φ i.out (((i.out)ᘁ : C) ⊗ Z) (capLeft i.out Z) (cupLeft i.out Z) =
      ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out •
        Φ (Z ⊗ j.out) ((j.out)ᘁ : C) (capRight j.out Z) (cupRight j.out Z) := by
  -- dual pairs of vertices `Z ⊗ j.out ⟶ i.out` and `i.out ⟶ Z ⊗ j.out`
  choose c c' hc using fun i j : SimpleClass C =>
    exists_isDualPair_scalarTraceForm k hC (Z ⊗ j.out) i.out
  -- a resolution of `Z ⊗ j.out` on the right is a resolution of `(i.out)ᘁ ⊗ Z` on the left
  have term : ∀ (i j : SimpleClass C) (t : Fin (Module.finrank k (Z ⊗ j.out ⟶ i.out))),
      Φ (Z ⊗ j.out) ((j.out)ᘁ : C) (capRight j.out Z ≫ (c i j t ≫ c' i j t) ▷ ((j.out)ᘁ : C))
          (cupRight j.out Z) =
        Φ i.out (((i.out)ᘁ : C) ⊗ Z) (capLeft i.out Z)
          (i.out ◁ (thetaIn (c i j t) ≫ thetaOut (c' i j t)) ≫ cupLeft i.out Z) := by
    intro i j t
    have h1 := hΦ (c' i j t) (𝟙 ((j.out)ᘁ : C)) (capRight j.out Z ≫ c i j t ▷ ((j.out)ᘁ : C))
      (cupRight j.out Z)
    have h2 := hΦ (𝟙 i.out) (thetaIn (c i j t)) (capLeft i.out Z)
      (i.out ◁ thetaOut (c' i j t) ≫ cupLeft i.out Z)
    rw [tensorHom_id] at h1
    rw [id_tensorHom] at h2
    rw [comp_whiskerRight, ← Category.assoc, h1, whiskerRight_comp_cupRight,
      capRight_comp_whiskerRight, h2, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- the two sums are the same double sum
  have hL : ∀ i : SimpleClass C,
      Φ i.out (((i.out)ᘁ : C) ⊗ Z) (capLeft i.out Z) (cupLeft i.out Z) =
        ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out • ∑ t,
          Φ i.out (((i.out)ᘁ : C) ⊗ Z) (capLeft i.out Z)
            (i.out ◁ (thetaIn (c i j t) ≫ thetaOut (c' i j t)) ≫ cupLeft i.out Z) := by
    intro i
    have h := sum_scalarDim_smul_sum_thetaIn_comp_thetaOut k hC i.out Z (c i) (c' i) (hc i)
    conv_lhs => rw [← Category.id_comp (cupLeft i.out Z), ← MonoidalCategory.whiskerLeft_id,
      ← h]
    simp only [CategoryTheory.whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul]
  have hR : ∀ j : SimpleClass C,
      Φ (Z ⊗ j.out) ((j.out)ᘁ : C) (capRight j.out Z) (cupRight j.out Z) =
        ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • ∑ t,
          Φ (Z ⊗ j.out) ((j.out)ᘁ : C)
            (capRight j.out Z ≫ (c i j t ≫ c' i j t) ▷ ((j.out)ᘁ : C)) (cupRight j.out Z) := by
    intro j
    have h := sum_scalarDim_smul_sum_comp k hC (Z ⊗ j.out) (fun i => c' i j) (fun i => c i j)
      (fun i => (hc i j).map_flip LinearMap.id LinearMap.id Function.surjective_id
        Function.surjective_id fun x y => scalarTraceForm_comp_comm k y x)
    conv_lhs => rw [← Category.comp_id (capRight j.out Z), ← id_whiskerRight, ← h]
    simp only [CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
  simp_rw [hL, hR, term, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun t _ => smul_comm _ _ _

/-- **A strand between other strands passes through a loop coloured by all simple objects.**
The statement of `StringNet.sum_scalarDim_smul_loopLeft_eq_sum_loopRight` for a strand `Z`
between strands `L` and `R`, and for a family `Φ` of bilinear maps on the morphisms
`W ⟶ Y₁ ⊗ Y₂` and `Y₁ ⊗ Y₂ ⟶ W'`, where `u : W ⟶ L ⊗ (Z ⊗ R)` and `v : L ⊗ (Z ⊗ R) ⟶ W'`. -/
theorem sum_scalarDim_smul_frameOut_capLeft_eq (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (L Z R : C) {W W' : C} (u : W ⟶ L ⊗ (Z ⊗ R)) (v : L ⊗ (Z ⊗ R) ⟶ W') {N : Type*}
    [AddCommGroup N] [Module k N]
    (Φ : ∀ Y₁ Y₂ : C, (W ⟶ Y₁ ⊗ Y₂) →ₗ[k] (Y₁ ⊗ Y₂ ⟶ W') →ₗ[k] N)
    (hΦ : ∀ {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) (ex : W ⟶ Y₁' ⊗ Y₂')
      (co : Y₁ ⊗ Y₂ ⟶ W'), Φ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co)) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
        Φ (L ⊗ i.out) ((((i.out)ᘁ : C) ⊗ Z) ⊗ R) (u ≫ frameOut L R (capLeft i.out Z))
          (frameIn L R (cupLeft i.out Z) ≫ v) =
      ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out •
        Φ (L ⊗ (Z ⊗ j.out)) (((j.out)ᘁ : C) ⊗ R) (u ≫ frameOut L R (capRight j.out Z))
          (frameIn L R (cupRight j.out Z) ≫ v) := by
  let Φ' : ∀ Y₁ Y₂ : C, (Z ⟶ Y₁ ⊗ Y₂) →ₗ[k] (Y₁ ⊗ Y₂ ⟶ Z) →ₗ[k] N := fun Y₁ Y₂ =>
    LinearMap.mk₂ k
      (fun ex co => Φ (L ⊗ Y₁) (Y₂ ⊗ R) (u ≫ frameOut L R ex) (frameIn L R co ≫ v))
      (fun ex ex' co => by
        simp only [frameOut, MonoidalPreadditive.add_whiskerRight,
          MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
          map_add, LinearMap.add_apply])
      (fun a ex co => by
        simp only [frameOut, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp, Linear.comp_smul, map_smul, LinearMap.smul_apply])
      (fun ex co co' => by
        simp only [frameIn, MonoidalPreadditive.add_whiskerRight,
          MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
          map_add])
      (fun a ex co => by
        simp only [frameIn, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp, Linear.comp_smul, map_smul])
  refine sum_scalarDim_smul_loopLeft_eq_sum_loopRight k hC Z Φ'
    fun {Y₁ Y₂ Y₁' Y₂'} g₁ g₂ ex co => ?_
  change Φ (L ⊗ Y₁) (Y₂ ⊗ R) (u ≫ frameOut L R (ex ≫ (g₁ ⊗ₘ g₂))) (frameIn L R co ≫ v) =
    Φ (L ⊗ Y₁') (Y₂' ⊗ R) (u ≫ frameOut L R ex) (frameIn L R ((g₁ ⊗ₘ g₂) ≫ co) ≫ v)
  rw [frameOut_comp_tensorHom, ← Category.assoc, hΦ, tensorHom_comp_frameIn, Category.assoc]

/-- **The loop between two strands passes to the right of both.** The two strands `Z`, `Z'` of
a leg `(P ⊗ (Z ⊗ Z')) ⊗ S` are separated by a loop coloured `A`, as in `StringNet.splitLeg` and
`StringNet.joinLeg`. For a family `Φ` of bilinear maps in which tensor products of two morphisms
may be moved from the first argument to the second, the sum over the classes of simple objects
of the dimension times the value of `Φ` at the loop between `Z` and `Z'` is the same sum for
the loop between `Z ⊗ Z'` and the unit object. -/
theorem sum_scalarDim_smul_splitLeg_eq_sum_splitLeg_unit_right (hC : IsFusion k C)
    [Fintype (SimpleClass C)] (P Z Z' S : C) {N : Type*} [AddCommGroup N] [Module k N]
    (Φ : ∀ Y₁ Y₂ : C, ((P ⊗ (Z ⊗ Z')) ⊗ S ⟶ Y₁ ⊗ Y₂) →ₗ[k]
      (Y₁ ⊗ Y₂ ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S) →ₗ[k] N)
    (hΦ : ∀ {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂)
      (ex : (P ⊗ (Z ⊗ Z')) ⊗ S ⟶ Y₁' ⊗ Y₂') (co : Y₁ ⊗ Y₂ ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S),
      Φ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co)) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
        Φ ((P ⊗ Z) ⊗ i.out) ((((i.out)ᘁ : C) ⊗ Z') ⊗ S)
          (splitLeg (η_ i.out ((i.out)ᘁ : C)) P Z Z' S)
          (joinLeg (pivotalEvaluation i.out) P Z Z' S) =
      ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out •
        Φ ((P ⊗ (Z ⊗ Z')) ⊗ j.out) ((((j.out)ᘁ : C) ⊗ 𝟙_ C) ⊗ S)
          ((P ◁ (ρ_ (Z ⊗ Z')).inv) ▷ S ≫
            splitLeg (η_ j.out ((j.out)ᘁ : C)) P (Z ⊗ Z') (𝟙_ C) S)
          (joinLeg (pivotalEvaluation j.out) P (Z ⊗ Z') (𝟙_ C) S ≫
            (P ◁ (ρ_ (Z ⊗ Z')).hom) ▷ S) := by
  have key := sum_scalarDim_smul_frameOut_capLeft_eq k hC (P ⊗ Z) Z' S
    (𝟙 _ ⊗≫ 𝟙 _ : (P ⊗ (Z ⊗ Z')) ⊗ S ⟶ (P ⊗ Z) ⊗ (Z' ⊗ S))
    (𝟙 _ ⊗≫ 𝟙 _ : (P ⊗ Z) ⊗ (Z' ⊗ S) ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S) Φ hΦ
  have hL : ∀ I : C, (𝟙 _ ⊗≫ 𝟙 _ : (P ⊗ (Z ⊗ Z')) ⊗ S ⟶ (P ⊗ Z) ⊗ (Z' ⊗ S)) ≫
      frameOut (P ⊗ Z) S (capLeft I Z') = splitLeg (η_ I (Iᘁ : C)) P Z Z' S := fun I => by
    dsimp only [frameOut, capLeft, splitLeg]
    monoidal
  have hL' : ∀ I : C, frameIn (P ⊗ Z) S (cupLeft I Z') ≫
      (𝟙 _ ⊗≫ 𝟙 _ : (P ⊗ Z) ⊗ (Z' ⊗ S) ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S) =
        joinLeg (pivotalEvaluation I) P Z Z' S := fun I => by
    dsimp only [frameIn, cupLeft, joinLeg]
    monoidal
  have hR : ∀ J : C, ((𝟙 _ ⊗≫ 𝟙 _ : (P ⊗ (Z ⊗ Z')) ⊗ S ⟶ (P ⊗ Z) ⊗ (Z' ⊗ S)) ≫
      frameOut (P ⊗ Z) S (capRight J Z')) ≫
        (((α_ (P ⊗ Z) Z' J).inv ≫ (α_ P Z Z').hom ▷ J) ⊗ₘ (ρ_ (Jᘁ : C)).inv ▷ S) =
        (P ◁ (ρ_ (Z ⊗ Z')).inv) ▷ S ≫ splitLeg (η_ J (Jᘁ : C)) P (Z ⊗ Z') (𝟙_ C) S :=
    fun J => by
      dsimp only [frameOut, capRight, splitLeg]
      monoidal
  have hR' : ∀ J : C,
      (((α_ P Z Z').inv ▷ J ≫ (α_ (P ⊗ Z) Z' J).hom) ⊗ₘ (ρ_ (Jᘁ : C)).hom ▷ S) ≫
        frameIn (P ⊗ Z) S (cupRight J Z') ≫
        (𝟙 _ ⊗≫ 𝟙 _ : (P ⊗ Z) ⊗ (Z' ⊗ S) ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S) =
        joinLeg (pivotalEvaluation J) P (Z ⊗ Z') (𝟙_ C) S ≫ (P ◁ (ρ_ (Z ⊗ Z')).hom) ▷ S :=
    fun J => by
      dsimp only [frameIn, cupRight, joinLeg]
      monoidal
  simp_rw [hL, hL'] at key
  rw [key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hR, ← hR']
  exact congrArg _ (apply_comp_tensorHom_iso Φ hΦ
    ((α_ (P ⊗ Z) Z' j.out).symm ≪≫ whiskerRightIso (α_ P Z Z') j.out)
    (whiskerRightIso (ρ_ ((j.out)ᘁ : C)).symm S) _ _).symm

end Fusion

end StringNet
