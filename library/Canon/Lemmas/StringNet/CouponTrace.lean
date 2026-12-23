/-
The partial trace of an endomorphism that joins a loop to a strand.
-/
import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.LoopStrandSlide
import Canon.Lemmas.StringNet.ThetaRotation
import Canon.Lemmas.TensorCat.RibbonOfSpherical

/-!
# The partial trace of an endomorphism that joins a loop to a strand

An endomorphism `φ` of `Tᘁ ⊗ Z` joins a strand coloured `Tᘁ`, a piece of a loop coloured `T`,
to a strand coloured `Z`. This file defines its partial trace over the strand of the loop
(`StringNet.traceLeft`) and the endomorphism of `(T ⊗ S)ᘁ ⊗ Z` that it induces when a second
loop coloured `S` runs outside the first (`StringNet.nestCoupon`), and proves the part of the
absorption of such a loop by the loop coloured by all simple objects that takes place in the
category: the colour `T ⊗ i` of the two loops is resolved into simple objects `j`, one half of
each resolution is moved around the loop, and the sum over `i`, by the completeness relation for
the bent vertices, cuts the loop coloured `T` off the loop coloured `j`; what is left of `φ` is
its partial trace.

## Main definitions

* `StringNet.traceLeft`: the partial trace over `Tᘁ` of an endomorphism of `Tᘁ ⊗ Z`.
* `StringNet.nestCoupon`: an endomorphism of `Tᘁ ⊗ Z` as an endomorphism of `(T ⊗ S)ᘁ ⊗ Z`.

## Main results

* `StringNet.rightAdjointMate_comp_rightDualTensorIso_hom`,
  `StringNet.rightDualTensorIso_inv_comp_rightAdjointMate`: the duals of the morphisms
  `A ⊗ I ⟶ J` and `J ⟶ A ⊗ I` are the bent vertices with the strand `A` bent back.
* `StringNet.sum_scalarDim_smul_nestCoupon_eq`: the absorption, for a family of linear maps on
  the endomorphisms of the objects `Tᘁ ⊗ L` around which split monomorphisms may be moved.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The endomorphism of `(T ⊗ S)ᘁ ⊗ Z` that acts as `φ` on `Tᘁ ⊗ Z`, the strand `Sᘁ` passing
on the left. -/
def nestCoupon (T S Z : C) (φ : (Tᘁ : C) ⊗ Z ⟶ (Tᘁ : C) ⊗ Z) :
    ((T ⊗ S)ᘁ : C) ⊗ Z ⟶ ((T ⊗ S)ᘁ : C) ⊗ Z :=
  (rightDualTensorIso T S).hom ▷ Z ≫ (α_ (Sᘁ : C) (Tᘁ : C) Z).hom ≫ (Sᘁ : C) ◁ φ ≫
    (α_ (Sᘁ : C) (Tᘁ : C) Z).inv ≫ (rightDualTensorIso T S).inv ▷ Z

/-- The dual of a vertex `c : A ⊗ I ⟶ J`, read through the identification of the dual of a tensor
product with the product of the duals, is the bent vertex `thetaIn c` with the strand `A` bent
back to the right. -/
theorem rightAdjointMate_comp_rightDualTensorIso_hom {A I J : C} (c : A ⊗ I ⟶ J) :
    cᘁ ≫ (rightDualTensorIso A I).hom =
      (ρ_ (Jᘁ : C)).inv ≫ (Jᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ (Jᘁ : C) A (Aᘁ : C)).inv ≫
        thetaIn c ▷ (Aᘁ : C) := by
  have h := coevaluation_comp_rightDualTensorIso A I
  dsimp only [nestCorner, insertCorner] at h
  have h1 : cᘁ ≫ (rightDualTensorIso A I).hom = (ρ_ (Jᘁ : C)).inv ≫
      (Jᘁ : C) ◁ (η_ (A ⊗ I) ((A ⊗ I)ᘁ : C) ≫ (A ⊗ I) ◁ (rightDualTensorIso A I).hom) ≫
      (Jᘁ : C) ◁ c ▷ ((Iᘁ : C) ⊗ (Aᘁ : C)) ≫ (α_ (Jᘁ : C) J ((Iᘁ : C) ⊗ (Aᘁ : C))).inv ≫
      ε_ J (Jᘁ : C) ▷ ((Iᘁ : C) ⊗ (Aᘁ : C)) ≫ (λ_ ((Iᘁ : C) ⊗ (Aᘁ : C))).hom := by
    dsimp only [rightAdjointMate]
    simp only [Category.assoc, whiskerLeft_comp]
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc (Jᘁ : C) (c ▷ _),
      ← whisker_exchange, whiskerLeft_comp_assoc]
  rw [h1, h]
  dsimp only [thetaIn]
  monoidal

end Rigid

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The dual of a vertex `c' : J ⟶ A ⊗ I`, read through the identification of the dual of a
tensor product with the product of the duals, is the bent vertex `thetaOut c'` with the strand
`A` bent back to the right by the evaluation of the pivotal structure. -/
theorem rightDualTensorIso_inv_comp_rightAdjointMate {A I J : C} (c' : J ⟶ A ⊗ I) :
    (rightDualTensorIso A I).inv ≫ c'ᘁ =
      thetaOut c' ▷ (Aᘁ : C) ≫ (α_ (Jᘁ : C) A (Aᘁ : C)).hom ≫
        (Jᘁ : C) ◁ pivotalEvaluation A ≫ (ρ_ (Jᘁ : C)).hom := by
  have zz : pivotalCoevaluation J ▷ (Jᘁ : C) ≫ (α_ (Jᘁ : C) J (Jᘁ : C)).hom ≫
      (Jᘁ : C) ◁ pivotalEvaluation J = (λ_ (Jᘁ : C)).hom ≫ (ρ_ (Jᘁ : C)).inv :=
    @ExactPairing.evaluation_coevaluation _ _ _ (Jᘁ : C) J (PivotalCategoryB.leftDualPairing J)
  have hz : ∀ {W : C} (g : W ⟶ (Jᘁ : C)), g = (λ_ W).inv ≫ pivotalCoevaluation J ▷ W ≫
      (α_ (Jᘁ : C) J W).hom ≫ (Jᘁ : C) ◁ (J ◁ g ≫ pivotalEvaluation J) ≫ (ρ_ (Jᘁ : C)).hom := by
    intro W g
    have e : (λ_ W).inv ≫ pivotalCoevaluation J ▷ W ≫
        (α_ (Jᘁ : C) J W).hom ≫ (Jᘁ : C) ◁ (J ◁ g ≫ pivotalEvaluation J) ≫ (ρ_ (Jᘁ : C)).hom =
        g ≫ (λ_ (Jᘁ : C)).inv ≫ (pivotalCoevaluation J ▷ (Jᘁ : C) ≫
          (α_ (Jᘁ : C) J (Jᘁ : C)).hom ≫ (Jᘁ : C) ◁ pivotalEvaluation J) ≫ (ρ_ (Jᘁ : C)).hom := by
      rw [whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
        ← whisker_exchange_assoc]
      simp
    rw [e, zz]
    simp
  have h2 : J ◁ ((rightDualTensorIso A I).inv ≫ c'ᘁ) ≫ pivotalEvaluation J =
      c' ▷ ((Iᘁ : C) ⊗ (Aᘁ : C)) ≫ (α_ A I ((Iᘁ : C) ⊗ (Aᘁ : C))).hom ≫
        A ◁ ((α_ I (Iᘁ : C) (Aᘁ : C)).inv ≫ pivotalEvaluation I ▷ (Aᘁ : C) ≫
          (λ_ (Aᘁ : C)).hom) ≫ pivotalEvaluation A := by
    rw [whiskerLeft_comp, Category.assoc, ← pivotalEvaluation_dinatural,
      whisker_exchange_assoc, rightDualTensorIso_inv_comp_pivotalEvaluation]
  rw [hz (_ ≫ _), h2]
  dsimp only [thetaOut]
  monoidal

/-- A strand `W` next to the partial trace of `φ`: the strand `T` is made next to `W`, and `φ`
acts between them. -/
theorem whiskerLeft_traceLeft (W T Z : C) (φ : (Tᘁ : C) ⊗ Z ⟶ (Tᘁ : C) ⊗ Z) :
    W ◁ traceLeft T Z φ =
      ((ρ_ W).inv ≫ W ◁ η_ T (Tᘁ : C) ≫ (α_ W T (Tᘁ : C)).inv) ▷ Z ≫
        (α_ (W ⊗ T) (Tᘁ : C) Z).hom ≫ (W ⊗ T) ◁ φ ≫ (α_ (W ⊗ T) (Tᘁ : C) Z).inv ≫
        ((α_ W T (Tᘁ : C)).hom ≫ W ◁ pivotalEvaluation T ≫ (ρ_ W).hom) ▷ Z := by
  dsimp only [traceLeft]
  monoidal

/-- The endomorphism `nestCoupon A I Z φ` between the duals of two vertices `c : A ⊗ I ⟶ J` and
`c' : J ⟶ A ⊗ I`: the strand `A` is made next to the strand `Jᘁ`, `φ` acts, and the two strands
go through the composite of the bent vertices. -/
theorem rightAdjointMate_whiskerRight_comp_nestCoupon {A I J : C} (Z : C)
    (φ : (Aᘁ : C) ⊗ Z ⟶ (Aᘁ : C) ⊗ Z) (c : A ⊗ I ⟶ J) (c' : J ⟶ A ⊗ I) :
    cᘁ ▷ Z ≫ nestCoupon A I Z φ ≫ c'ᘁ ▷ Z =
      ((ρ_ (Jᘁ : C)).inv ≫ (Jᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ (Jᘁ : C) A (Aᘁ : C)).inv) ▷ Z ≫
        (α_ ((Jᘁ : C) ⊗ A) (Aᘁ : C) Z).hom ≫ ((Jᘁ : C) ⊗ A) ◁ φ ≫
        (thetaIn c ≫ thetaOut c') ▷ ((Aᘁ : C) ⊗ Z) ≫ (α_ ((Jᘁ : C) ⊗ A) (Aᘁ : C) Z).inv ≫
        ((α_ (Jᘁ : C) A (Aᘁ : C)).hom ≫ (Jᘁ : C) ◁ pivotalEvaluation A ≫
          (ρ_ (Jᘁ : C)).hom) ▷ Z := by
  have key : ∀ (x : (Jᘁ : C) ⊗ A ⟶ (Iᘁ : C)) (y : (Iᘁ : C) ⟶ (Jᘁ : C) ⊗ A),
      x ▷ (Aᘁ : C) ▷ Z ≫ (α_ (Iᘁ : C) (Aᘁ : C) Z).hom ≫ (Iᘁ : C) ◁ φ ≫
        (α_ (Iᘁ : C) (Aᘁ : C) Z).inv ≫ y ▷ (Aᘁ : C) ▷ Z =
      (α_ ((Jᘁ : C) ⊗ A) (Aᘁ : C) Z).hom ≫ ((Jᘁ : C) ⊗ A) ◁ φ ≫
        (x ≫ y) ▷ ((Aᘁ : C) ⊗ Z) ≫ (α_ ((Jᘁ : C) ⊗ A) (Aᘁ : C) Z).inv := by
    intro x y
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, comp_whiskerRight,
      Category.assoc, associator_inv_naturality_left]
  dsimp only [nestCoupon]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, rightAdjointMate_comp_rightDualTensorIso_hom,
    ← comp_whiskerRight, rightDualTensorIso_inv_comp_rightAdjointMate]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% key]
  simp only [comp_whiskerRight, Category.assoc]

end Pivotal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **A loop coloured by all simple objects absorbs a loop joined to a strand.** Let `Ψ T` be
linear maps on the endomorphisms of `Tᘁ ⊗ L`, for all objects `T`, such that a split
monomorphism `ι : S ⟶ T` may be moved around: `Ψ T (ιᘁ ▷ L ≫ θ) = Ψ S (θ ≫ ιᘁ ▷ L)`. Then the
sum over the classes `i` of simple objects of `d_i` times `Ψ (A ⊗ i)` at `φ` on `Aᘁ ⊗ L` is the
sum over `j` of `d_j` times `Ψ j` at the partial trace of `φ`. -/
theorem sum_scalarDim_smul_nestCoupon_eq (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (A L : C) {N : Type*} [AddCommGroup N] [Module k N]
    (Ψ : ∀ T : C, ((Tᘁ : C) ⊗ L ⟶ (Tᘁ : C) ⊗ L) →ₗ[k] N)
    (hΨ : ∀ {S T : C} (ι : S ⟶ T) (π : T ⟶ S), ι ≫ π = 𝟙 S →
      ∀ θ : (Sᘁ : C) ⊗ L ⟶ (Tᘁ : C) ⊗ L, Ψ T (ιᘁ ▷ L ≫ θ) = Ψ S (θ ≫ ιᘁ ▷ L))
    (φ : (Aᘁ : C) ⊗ L ⟶ (Aᘁ : C) ⊗ L) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
        Ψ (A ⊗ i.out) (nestCoupon A i.out L φ) =
      ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out •
        Ψ j.out (((j.out)ᘁ : C) ◁ traceLeft A L φ) := by
  have := hC
  choose inc prj hip hsum hdual using fun i : SimpleClass C => exists_inc_prj k (A ⊗ i.out)
  -- the identity of `A ⊗ i` is resolved, and one half of each term moves around the loop
  have h1 : ∀ i : SimpleClass C, Ψ (A ⊗ i.out) (nestCoupon A i.out L φ) =
      ∑ j, ∑ t, Ψ j.out ((prj i j t)ᘁ ▷ L ≫ nestCoupon A i.out L φ ≫ (inc i j t)ᘁ ▷ L) := by
    intro i
    have e : nestCoupon A i.out L φ = ∑ j, ∑ t,
        (inc i j t)ᘁ ▷ L ≫ (prj i j t)ᘁ ▷ L ≫ nestCoupon A i.out L φ := by
      conv_lhs => rw [← Category.id_comp (nestCoupon A i.out L φ), ← id_whiskerRight,
        ← rightAdjointMate_id, ← hsum i]
      simp only [TensorCat.rightAdjointMate_sum, comp_rightAdjointMate,
        CategoryTheory.sum_whiskerRight, comp_whiskerRight, Preadditive.sum_comp, Category.assoc]
    conv_lhs => rw [e]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hΨ (inc i j t) (prj i j t) (by rw [hip, if_pos rfl]), Category.assoc]
  -- the sum over `i` of the terms with a fixed `j`
  have h2 : ∀ j : SimpleClass C, ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
      ∑ t, (prj i j t)ᘁ ▷ L ≫ nestCoupon A i.out L φ ≫ (inc i j t)ᘁ ▷ L =
      PivotalCategoryB.scalarDim k j.out • ((j.out)ᘁ : C) ◁ traceLeft A L φ := by
    intro j
    have hθ := sum_scalarDim_smul_sum_thetaIn_comp_thetaOut k hC j.out A
      (fun i t => (PivotalCategoryB.scalarDim k j.out)⁻¹ • prj i j t) (fun i t => inc i j t)
      (fun i => (hdual i j).map_flip LinearMap.id LinearMap.id Function.surjective_id
        Function.surjective_id fun x y => scalarTraceForm_comp_comm k y x)
    have hd : PivotalCategoryB.scalarDim k j.out ≠ 0 := scalarDim_ne_zero_of_simple k hC j.out
    have hθ' : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
        ∑ t, thetaIn (prj i j t) ≫ thetaOut (inc i j t) =
        PivotalCategoryB.scalarDim k j.out • 𝟙 (((j.out)ᘁ : C) ⊗ A) := by
      rw [← hθ]
      simp only [← thetaInLinearEquiv_apply k, map_smul, Linear.smul_comp, Finset.smul_sum,
        smul_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm (PivotalCategoryB.scalarDim k j.out), mul_assoc, inv_mul_cancel₀ hd, mul_one]
    have hlin : ∀ (P : ((j.out)ᘁ : C) ⊗ L ⟶ (((j.out)ᘁ : C) ⊗ A) ⊗ ((Aᘁ : C) ⊗ L))
        (R : (((j.out)ᘁ : C) ⊗ A) ⊗ ((Aᘁ : C) ⊗ L) ⟶ ((j.out)ᘁ : C) ⊗ L),
        ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          ∑ t, P ≫ (thetaIn (prj i j t) ≫ thetaOut (inc i j t)) ▷ ((Aᘁ : C) ⊗ L) ≫ R =
        PivotalCategoryB.scalarDim k j.out • (P ≫ R) := by
      intro P R
      have e : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          ∑ t, P ≫ (thetaIn (prj i j t) ≫ thetaOut (inc i j t)) ▷ ((Aᘁ : C) ⊗ L) ≫ R =
          P ≫ (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
            ∑ t, thetaIn (prj i j t) ≫ thetaOut (inc i j t)) ▷ ((Aᘁ : C) ⊗ L) ≫ R := by
        simp only [CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
          Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
      rw [e, hθ', MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        id_whiskerRight, Category.id_comp]
    simp only [rightAdjointMate_whiskerRight_comp_nestCoupon, whiskerLeft_traceLeft]
    have h := hlin
      (((ρ_ ((j.out)ᘁ : C)).inv ≫ ((j.out)ᘁ : C) ◁ η_ A (Aᘁ : C) ≫
        (α_ ((j.out)ᘁ : C) A (Aᘁ : C)).inv) ▷ L ≫
        (α_ (((j.out)ᘁ : C) ⊗ A) (Aᘁ : C) L).hom ≫ (((j.out)ᘁ : C) ⊗ A) ◁ φ)
      ((α_ (((j.out)ᘁ : C) ⊗ A) (Aᘁ : C) L).inv ≫
        ((α_ ((j.out)ᘁ : C) A (Aᘁ : C)).hom ≫ ((j.out)ᘁ : C) ◁ pivotalEvaluation A ≫
          (ρ_ ((j.out)ᘁ : C)).hom) ▷ L)
    simpa only [Category.assoc] using h
  simp only [h1, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, ← h2 j]
  simp only [map_sum, map_smul, Finset.smul_sum]

end Fusion

end StringNet
