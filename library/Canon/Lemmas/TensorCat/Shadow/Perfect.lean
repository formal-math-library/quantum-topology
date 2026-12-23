/-
The pairings of vectors against caps of legs are perfect.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Shadow.Legs
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TensorNetwork.DualBases

/-!
# Perfect pairings

A cap is exact when it is the evaluation of a duality.  The caps of opposite legs are exact, and
so are nested exact caps.  In a fusion category an exact cap pairs vectors perfectly, so each
basis has one dual family, which expands the pairing of any two vectors.

## Main definitions

* `TensorCat.Shadow.IsExactCap`: evaluations of dualities.
* `TensorCat.Shadow.pairForm`: the scalar of the pairing against a cap, as a bilinear form.

## Main results

* `TensorCat.Shadow.isExactCap_legPairing`, `TensorCat.Shadow.IsExactCap.nestCap`.
* `TensorCat.Shadow.IsExactCap.exists_isDualPair`: every finite basis has a dual family.
* `TensorCat.Shadow.exists_dual_multiplicityPairing`: the dual family of a basis at a germ.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorNetwork

universe w v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A cap that is the evaluation of a duality of its two ends. -/
def IsExactCap {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) : Prop :=
  ∃ p : ExactPairing B A, p.evaluation' = c

/-- An exact cap after an isomorphism of its second end is exact. -/
theorem IsExactCap.whiskerLeft_comp {A B B' : C} {c : A ⊗ B ⟶ 𝟙_ C} (h : IsExactCap c)
    (e : B' ≅ B) : IsExactCap (A ◁ e.hom ≫ c) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨@exactPairingCongrLeft C _ _ _ _ _ p e, rfl⟩

/-- Two nested exact caps are exact. -/
theorem IsExactCap.nestCap {X X' W W' : C} {cX : X ⊗ X' ⟶ 𝟙_ C} {cW : W ⊗ W' ⟶ 𝟙_ C}
    (hX : IsExactCap cX) (hW : IsExactCap cW) : IsExactCap (nestCap cX cW) := by
  obtain ⟨p, rfl⟩ := hX
  obtain ⟨q, rfl⟩ := hW
  exact ⟨@ExactPairing.tensor C _ _ W' X' W X q p, rfl⟩

/-- Three nested exact caps are exact. -/
theorem IsExactCap.tripleCap {X X' Y Y' Z Z' : C} {cX : X ⊗ X' ⟶ 𝟙_ C} {cY : Y ⊗ Y' ⟶ 𝟙_ C}
    {cZ : Z ⊗ Z' ⟶ 𝟙_ C} (hX : IsExactCap cX) (hY : IsExactCap cY) (hZ : IsExactCap cZ) :
    IsExactCap (tripleCap cX cY cZ) := by
  have h := (hX.nestCap (hY.nestCap hZ)).whiskerLeft_comp (α_ Z' Y' X').symm
  convert h using 1
  simp only [Shadow.tripleCap, Iso.symm_hom]
  monoidal

/-- Four nested exact caps are exact. -/
theorem IsExactCap.quadCap {X X' Y Y' Z Z' U U' : C} {cX : X ⊗ X' ⟶ 𝟙_ C}
    {cY : Y ⊗ Y' ⟶ 𝟙_ C} {cZ : Z ⊗ Z' ⟶ 𝟙_ C} {cU : U ⊗ U' ⟶ 𝟙_ C} (hX : IsExactCap cX)
    (hY : IsExactCap cY) (hZ : IsExactCap cZ) (hU : IsExactCap cU) :
    IsExactCap (quadCap cX cY cZ cU) := by
  have h := (hX.nestCap (hY.nestCap (hZ.nestCap hU))).whiskerLeft_comp
    ((α_ U' Z' (Y' ⊗ X')).symm ≪≫ (α_ (U' ⊗ Z') Y' X').symm)
  convert h using 1
  simp only [Shadow.quadCap, Iso.trans_hom, Iso.symm_hom]
  monoidal

variable [BraidedCategory C] [RightRigidCategory C] {ι : Type*} (V : ι → C)

/-- The cap of two opposite legs is exact. -/
theorem isExactCap_legPairing (θ : 𝟭 C ≅ 𝟭 C) (x : ι × Bool) :
    IsExactCap (legPairing θ V x) := by
  obtain ⟨i, _ | _⟩ := x
  · exact ⟨(inferInstance : ExactPairing (V i) ((V i)ᘁ : C)), rfl⟩
  · exact ⟨twistedPairing θ (V i), rfl⟩

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

/-- The scalar of the pairing against a cap, as a bilinear form. -/
def pairForm {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) : (𝟙_ C ⟶ A) →ₗ[k] (𝟙_ C ⟶ B) →ₗ[k] k :=
  have h := IsTensor.unit_end (k := k) (C := C)
  LinearMap.mk₂ k (fun f g => endScalar k (pairVectors c f g))
    (fun f f' g => by
      simp only [pairVectors, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
        Preadditive.comp_add]
      exact endScalar_add h _ _)
    (fun a f g => by
      simp only [pairVectors, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, smul_eq_mul]
      exact endScalar_smul h a _)
    (fun f g g' => by
      simp only [pairVectors, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
        Preadditive.comp_add]
      exact endScalar_add h _ _)
    (fun a f g => by
      simp only [pairVectors, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, smul_eq_mul]
      exact endScalar_smul h a _)

omit [BraidedCategory C] [RightRigidCategory C] in
theorem pairForm_apply {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) :
    pairForm k c f g = endScalar k (pairVectors c f g) :=
  rfl

omit [BraidedCategory C] [RightRigidCategory C] in
/-- An exact cap pairs vectors perfectly. -/
theorem IsExactCap.bijective_pairForm {A B : C} {c : A ⊗ B ⟶ 𝟙_ C} (hc : IsExactCap c) :
    Function.Bijective (pairForm k c) := by
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨e, he⟩ := exists_linearEquiv_dual_unit_hom (k := k) B A
  have h : pairForm k p.evaluation' = e.toLinearMap := by
    refine LinearMap.ext₂ fun φ ψ => ?_
    rw [pairForm_apply, pairVectors]
    refine (congrArg (endScalar k) (he φ ψ)).trans (endScalar_smul_id k ?_ _)
    exact id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))
  rw [h]
  exact e.bijective

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Every finite basis has a dual family, and with it expands all vectors. -/
theorem IsExactCap.exists_isDualPair {A B : C} {c : A ⊗ B ⟶ 𝟙_ C} (hc : IsExactCap c)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k (𝟙_ C ⟶ A)) :
    ∃ b' : κ → (𝟙_ C ⟶ B), IsDualPair (pairForm k c) b b' ∧
      ∀ j i, pairForm k c (b j) (b' i) = if j = i then 1 else 0 := by
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) A
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) B
  have hl := hc.bijective_pairForm k
  have hp : (pairForm k c).IsPerfPair :=
    LinearMap.IsPerfPair.of_bijective _ hl
  let e : (𝟙_ C ⟶ B) ≃ₗ[k] Module.Dual k (𝟙_ C ⟶ A) :=
    LinearEquiv.ofBijective (pairForm k c).flip hp.bijective_right
  have hb : ∀ x i, pairForm k c x (e.symm (b.coord i)) = b.repr x i := fun x i =>
    LinearMap.congr_fun (e.apply_symm_apply (b.coord i)) x
  refine ⟨fun i => e.symm (b.coord i), ⟨fun x => ?_, fun y => ?_⟩, fun j i => ?_⟩
  · simp only [hb]
    exact b.sum_repr x
  · apply e.injective
    refine LinearMap.ext fun x => ?_
    simp only [map_sum, map_smul, e.apply_symm_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    show _ = pairForm k c x y
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [hb, b.repr_self, Finsupp.single_apply]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Dual families cut a pairing. -/
theorem sum_pairForm_mul_pairForm {A B : C} {c : A ⊗ B ⟶ 𝟙_ C} {κ : Type*} [Fintype κ]
    {b : κ → (𝟙_ C ⟶ A)} {b' : κ → (𝟙_ C ⟶ B)} (h : IsDualPair (pairForm k c) b b')
    (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) :
    pairForm k c f g = ∑ i, pairForm k c f (b' i) * pairForm k c (b i) g := by
  conv_lhs => rw [← h.1 f]
  simp [smul_eq_mul]

/-- The pairing of germs is the bilinear form of three nested caps. -/
theorem multiplicityPairing_eq_pairForm (θ : 𝟭 C ≅ 𝟭 C) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V f g =
      pairForm k (Shadow.tripleCap (legPairing θ V x) (legPairing θ V y) (legPairing θ V z)) f g :=
  multiplicityPairing_eq_pairVectors V k θ f g

/-- Every basis of the vectors of a germ has one dual family for the pairing. -/
theorem exists_dual_multiplicityPairing (θ : 𝟭 C ≅ 𝟭 C) {x y z : ι × Bool} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k (multiplicitySpace V x y z)) :
    ∃ b' : κ → multiplicitySpace V (negLeg z) (negLeg y) (negLeg x),
      IsDualPair
          (pairForm k (Shadow.tripleCap (legPairing θ V x) (legPairing θ V y) (legPairing θ V z)))
          b b' ∧
        ∀ i g, (∀ j, multiplicityPairing k θ V (b j) g = if j = i then 1 else 0) ↔ g = b' i := by
  have hx := (isExactCap_legPairing V θ x).tripleCap (isExactCap_legPairing V θ y)
    (isExactCap_legPairing V θ z)
  obtain ⟨b', h, hδ⟩ := hx.exists_isDualPair k b
  refine ⟨b', h, fun i g => ⟨fun hg => ?_, ?_⟩⟩
  · rw [← h.2 g]
    simp only [← multiplicityPairing_eq_pairForm, hg]
    simp
  · rintro rfl j
    rw [multiplicityPairing_eq_pairForm, hδ]

end Linear

end TensorCat.Shadow
