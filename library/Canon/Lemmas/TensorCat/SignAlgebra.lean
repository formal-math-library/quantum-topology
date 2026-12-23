import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.TensorCat.CyclicAlgebraComm
import Canon.Lemmas.TensorCat.CyclicAlgebraNotSeparable
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SVecCenter
import Canon.Lemmas.TensorCat.TwoSummandPairing
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Algebras on the trivial and the sign line

In the representations of the group with two elements, with either of the two symmetries, the
sum of the trivial and the sign line is an algebra in two ways: the square of a vector of the sign
line is `1`, or it is `0`.

## Main definitions

* `TensorCat.SignAlgebra.squareIso`: the product of the sign line with itself.
* `TensorCat.SignAlgebra.parityTwist`: the parity as an automorphism of the identity functor;
  `TensorCat.SignAlgebra.isRibbon_parityTwist` and
  `TensorCat.SignAlgebra.isRibbon_oddParityTwist`: it is a ribbon structure for both braidings.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidRep FrobeniusSchur

universe w v u

namespace TensorCat

instance : RightRigidCategory SVec.1 := inferInstanceAs (RightRigidCategory SVec.Rep)

instance : HasFiniteBiproducts SVec.Rep := HasFiniteBiproducts.of_hasFiniteProducts

instance : HasFiniteBiproducts SVec.1 := inferInstanceAs (HasFiniteBiproducts SVec.Rep)

namespace SignAlgebra

/-- The sign line as a representation. -/
def sign : SVec.Rep := SVec.fermion

/-- The square of the sign line is the trivial line. -/
def squareIso : sign ⊗ sign ≅ 𝟙_ SVec.Rep :=
  Action.mkIso (λ_ (𝟙_ (FGModuleCat ℂ))) fun g => by
    have hc : ((-1 : ℂ) ^ (Multiplicative.toAdd g).val) *
        ((-1 : ℂ) ^ (Multiplicative.toAdd g).val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    have h := smul_id_tensorHom_comp_leftUnitor _ hc
    rw [← SVec.fermion_ρ g] at h
    exact h

/-- The two contractions of the third power of the sign line agree. -/
theorem squareIso_central :
    squareIso.hom ▷ sign ≫ (λ_ sign).hom =
      (α_ sign sign sign).hom ≫ sign ◁ squareIso.hom ≫ (ρ_ sign).hom := by
  apply Action.Hom.ext
  simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
    Action.leftUnitor_hom_hom, Action.rightUnitor_hom_hom, Action.associator_hom_hom]
  change (λ_ (𝟙_ (FGModuleCat ℂ))).hom ▷ 𝟙_ (FGModuleCat ℂ) ≫ (λ_ (𝟙_ (FGModuleCat ℂ))).hom =
    (α_ (𝟙_ (FGModuleCat ℂ)) (𝟙_ (FGModuleCat ℂ)) (𝟙_ (FGModuleCat ℂ))).hom ≫
      𝟙_ (FGModuleCat ℂ) ◁ (λ_ (𝟙_ (FGModuleCat ℂ))).hom ≫ (ρ_ (𝟙_ (FGModuleCat ℂ))).hom
  monoidal

/-- With the exchange of factors the sign line braids trivially with itself. -/
theorem braiding_sign : (β_ sign sign).hom = 𝟙 (sign ⊗ sign) :=
  Action.Hom.ext braiding_line_line

/-- No non-zero morphism goes from the trivial to the sign line, or back. -/
theorem hom_eq_zero : (∀ f : 𝟙_ SVec.Rep ⟶ sign, f = 0) ∧ ∀ f : sign ⟶ 𝟙_ SVec.Rep, f = 0 := by
  have : Simple (C := SVec.1) SVec.fermion := SVec.simple_fermion
  refine ⟨fun f => ?_, fun f => ?_⟩ <;> by_contra hf <;>
    refine SVec.not_nonempty_fermion_iso_unit ?_
  · have := isIso_of_hom_simple (C := SVec.1) (X := 𝟙_ SVec.1) (Y := SVec.fermion) hf
    exact ⟨(asIso (C := SVec.1) (X := 𝟙_ SVec.1) (Y := SVec.fermion) f).symm⟩
  · have := isIso_of_hom_simple (C := SVec.1) (X := SVec.fermion) (Y := 𝟙_ SVec.1) hf
    exact ⟨asIso (C := SVec.1) (X := SVec.fermion) (Y := 𝟙_ SVec.1) f⟩

/-- The endomorphisms of the trivial line are the scalars. -/
theorem unit_end : Function.Bijective (algebraMap ℂ (End (𝟙_ SVec.Rep))) :=
  fdRep_unit_end_bijective ℂ (Multiplicative (ZMod 2))

/-- Every endomorphism of the trivial line is a scalar. -/
theorem exists_scalar (f : 𝟙_ SVec.Rep ⟶ 𝟙_ SVec.Rep) : ∃ c : ℂ, f = c • 𝟙 (𝟙_ SVec.Rep) :=
  ⟨_, (exists_smul_id_eq unit_end f).choose_spec.symm⟩

/-- The trivial line is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ SVec.Rep) ≠ 0 :=
  id_ne_zero_of_bijective_algebraMap unit_end

/-- The parity as an automorphism of the identity functor. -/
def parityTwist : 𝟭 SVec.Rep ≅ 𝟭 SVec.Rep :=
  NatIso.ofComponents (fun X => SVec.parityIso X) fun f => (SVec.parity_naturality f).symm

/-- A monoidal natural involution of a monoidal category with duals commutes with taking duals. -/
private theorem rightAdjointMate_of_involution {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (p : ∀ X : C, X ⟶ X)
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), p X ≫ f = f ≫ p Y)
    (htensor : ∀ X Y : C, p (X ⊗ Y) = p X ⊗ₘ p Y) (hunit : p (𝟙_ C) = 𝟙 _)
    (hinv : ∀ X : C, p X ≫ p X = 𝟙 X) (X : C) : rightAdjointMate (p X) = p (Xᘁ : C) := by
  refine RibbonCategory.whiskerRight_evaluation_injective (Y := X) ?_
  rw [rightAdjointMate_comp_evaluation]
  have hε : (p (Xᘁ : C) ⊗ₘ p X) ≫ ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C) := by
    rw [← htensor, hnat, hunit, Category.comp_id]
  conv_lhs => rw [← hε, MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, hinv, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The parity is a ribbon structure on the representations of the group with two elements, for
the exchange of factors. -/
theorem isRibbon_parityTwist : IsRibbon parityTwist := by
  have htensor : ∀ X Y : SVec.Rep, SVec.parity (X ⊗ Y) = SVec.parity X ⊗ₘ SVec.parity Y :=
    fun X Y => Action.Hom.ext rfl
  refine ⟨fun X Y => ?_, rightAdjointMate_of_involution (C := SVec.Rep) (fun X => SVec.parity X)
    (fun f => SVec.parity_naturality f) htensor SVec.parity_unit SVec.parity_comp_parity⟩
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  exact htensor X Y

/-- The dimension of the sum of the two lines is `2`, and with the parity as twist it is `0`. -/
theorem ribbonScalarDim_obj :
    ribbonScalarDim ℂ (Iso.refl (𝟭 SVec.Rep)) (CyclicAlgebra.obj sign 1) = 2 ∧
      ribbonScalarDim ℂ parityTwist (CyclicAlgebra.obj sign 1) = 0 := by
  have h1 : ribbonScalarDim ℂ (Iso.refl (𝟭 SVec.Rep)) sign = 1 :=
    (fdRep_ribbonScalarDim_refl ℂ (Multiplicative (ZMod 2)) sign).trans
      (by rw [show Module.finrank ℂ sign = 1 from Module.finrank_self ℂ, Nat.cast_one])
  have h2 : ribbonScalarDim ℂ parityTwist sign = -1 := by
    have hd : ribbonDim parityTwist sign = -ribbonDim (Iso.refl (𝟭 SVec.Rep)) sign := by
      have hp : parityTwist.hom.app sign = -𝟙 sign := SVec.parity_fermion
      simp only [ribbonDim, ribbonTrace, Category.id_comp, hp, quantumTraceB]
      simp only [Preadditive.neg_comp, Functor.id_obj, Category.id_comp, Iso.refl_hom,
        NatTrans.id_app]
      rw [← neg_one_smul ℂ (drinfeldMorphism sign), MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, neg_one_smul]
    rw [ribbonScalarDim, hd, ← neg_one_smul ℂ, endScalar_smul unit_end]
    rw [show endScalar ℂ (ribbonDim (Iso.refl (𝟭 SVec.Rep)) sign) = 1 from h1]
    ring
  have hu : ∀ θ : 𝟭 SVec.Rep ≅ 𝟭 SVec.Rep, θ.hom.app (𝟙_ SVec.Rep) = 𝟙 _ →
      ribbonScalarDim ℂ θ (𝟙_ SVec.Rep) = 1 := fun θ hθ => by
    rw [ribbonScalarDim, ribbonDim_unit θ hθ]
    exact endScalar_id ℂ id_unit_ne_zero
  have hsum : ∀ θ : 𝟭 SVec.Rep ≅ 𝟭 SVec.Rep,
      ribbonScalarDim ℂ θ (CyclicAlgebra.obj sign 1) =
        ribbonScalarDim ℂ θ (𝟙_ SVec.Rep) + ribbonScalarDim ℂ θ sign := fun θ =>
    ((ribbonScalarDim_biproduct ℂ unit_end θ _).trans (Fin.sum_univ_two _)).trans
      (congrArg (ribbonScalarDim ℂ θ (𝟙_ SVec.Rep) + ·)
        (ribbonScalarDim_eq_of_iso ℂ θ (ρ_ sign)))
  refine ⟨?_, ?_⟩
  · rw [hsum, h1, hu _ rfl]
    norm_num
  · rw [hsum, h2, hu _ SVec.parity_unit]
    norm_num

/-- The algebra `𝟙 ⊕ sign` in which the square of the sign line is `1`. -/
@[instance_reducible]
def squareMonObj : MonObj (CyclicAlgebra.obj sign 1) :=
  CyclicAlgebra.monObj sign 1 (CyclicAlgebra.squareMap sign squareIso.hom)
    (CyclicAlgebra.squareMap_central squareIso_central)

/-- The algebra `𝟙 ⊕ sign` in which the square of the sign line is `0`. -/
@[instance_reducible]
def nilMonObj : MonObj (CyclicAlgebra.obj sign 1) :=
  CyclicAlgebra.monObj sign 1 0 (CyclicAlgebra.zero_central sign)

/-- The two contractions of the third power of the trivial line agree. -/
theorem unitor_central :
    (λ_ (𝟙_ SVec.Rep)).hom ▷ 𝟙_ SVec.Rep ≫ (λ_ (𝟙_ SVec.Rep)).hom =
      (α_ (𝟙_ SVec.Rep) (𝟙_ SVec.Rep) (𝟙_ SVec.Rep)).hom ≫
        𝟙_ SVec.Rep ◁ (λ_ (𝟙_ SVec.Rep)).hom ≫ (ρ_ (𝟙_ SVec.Rep)).hom := by
  monoidal

/-- The split algebra on two trivial lines. -/
@[instance_reducible]
def splitMonObj : MonObj (CyclicAlgebra.obj (𝟙_ SVec.Rep) 1) :=
  CyclicAlgebra.monObj (𝟙_ SVec.Rep) 1
    (CyclicAlgebra.squareMap (𝟙_ SVec.Rep) (λ_ (𝟙_ SVec.Rep)).hom)
    (CyclicAlgebra.squareMap_central unitor_central)

/-- The square of the odd line is the even line. -/
def oddSquareIso : SVec.fermion ⊗ SVec.fermion ≅ 𝟙_ SVec.1 :=
  squareIso

/-- The two contractions of the third power of the odd line agree. -/
theorem oddSquareIso_central :
    oddSquareIso.hom ▷ SVec.fermion ≫ (λ_ SVec.fermion).hom =
      (α_ SVec.fermion SVec.fermion SVec.fermion).hom ≫ SVec.fermion ◁ oddSquareIso.hom ≫
        (ρ_ SVec.fermion).hom :=
  squareIso_central

/-- The Clifford algebra `𝟙 ⊕ f` of an odd vector of square `1`. -/
@[instance_reducible]
def cliffordMonObj : MonObj (CyclicAlgebra.obj SVec.fermion 1) :=
  CyclicAlgebra.monObj SVec.fermion 1 (CyclicAlgebra.squareMap SVec.fermion oddSquareIso.hom)
    (CyclicAlgebra.squareMap_central oddSquareIso_central)

/-- The algebras `𝟙 ⊕ sign` are connected. -/
theorem finrank_hom_obj :
    Module.finrank ℂ (𝟙_ SVec.Rep ⟶ CyclicAlgebra.obj sign 1) = 1 :=
  CyclicAlgebra.finrank_hom_unit_obj_one sign ℂ exists_scalar id_unit_ne_zero hom_eq_zero.1

/-- The Clifford algebra is connected. -/
theorem finrank_hom_clifford :
    Module.finrank ℂ (𝟙_ SVec.1 ⟶ CyclicAlgebra.obj SVec.fermion 1) = 1 :=
  CyclicAlgebra.finrank_hom_unit_obj_one (C := SVec.1) SVec.fermion ℂ exists_scalar id_unit_ne_zero
    hom_eq_zero.1

/-- The parity as an automorphism of the identity functor of super vector spaces. -/
def oddParityTwist : 𝟭 SVec.1 ≅ 𝟭 SVec.1 :=
  NatIso.ofComponents (fun X => SVec.parityIso X) fun f => (SVec.parity_naturality f).symm

/-- The parity is a ribbon structure on super vector spaces. -/
theorem isRibbon_oddParityTwist : IsRibbon oddParityTwist := by
  refine ⟨fun X Y => ?_, rightAdjointMate_of_involution (C := SVec.1) (fun X => SVec.parity X)
    (fun f => SVec.parity_naturality f) SVec.parity_tensor SVec.parity_unit
    SVec.parity_comp_parity⟩
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  exact SVec.parity_tensor X Y

/-- For one of the two ribbon structures given by the identity and the parity the dimension of the
Clifford algebra is not zero: they add up to `2`. -/
theorem exists_ribbonScalarDim_clifford_ne_zero :
    ∃ θ : 𝟭 SVec.1 ≅ 𝟭 SVec.1, IsRibbon θ ∧
      ribbonScalarDim ℂ θ (CyclicAlgebra.obj SVec.fermion 1) ≠ 0 := by
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ SVec.1))) := unit_end
  have hu : 𝟙 (𝟙_ SVec.1) ≠ 0 := id_unit_ne_zero
  have hsum : ∀ θ : 𝟭 SVec.1 ≅ 𝟭 SVec.1, θ.hom.app (𝟙_ SVec.1) = 𝟙 _ →
      ribbonScalarDim ℂ θ (CyclicAlgebra.obj SVec.fermion 1) =
        1 + ribbonScalarDim ℂ θ SVec.fermion := fun θ hθ =>
    ((ribbonScalarDim_biproduct ℂ hU θ _).trans (Fin.sum_univ_two _)).trans
      (congrArg₂ (· + ·)
        (by
          rw [ribbonScalarDim]
          exact (congrArg (endScalar ℂ) (ribbonDim_unit θ hθ)).trans
            (endScalar_id ℂ hu))
        (ribbonScalarDim_eq_of_iso ℂ θ (ρ_ SVec.fermion)))
  have hd : ribbonScalarDim ℂ oddParityTwist SVec.fermion =
      -ribbonScalarDim ℂ (Iso.refl (𝟭 SVec.1)) SVec.fermion := by
    have hp : oddParityTwist.hom.app SVec.fermion = -𝟙 SVec.fermion := SVec.parity_fermion
    have hd : ribbonDim oddParityTwist SVec.fermion =
        -ribbonDim (Iso.refl (𝟭 SVec.1)) SVec.fermion := by
      simp only [ribbonDim, ribbonTrace, Category.id_comp, hp, quantumTraceB]
      simp only [Preadditive.neg_comp, Functor.id_obj, Category.id_comp, Iso.refl_hom,
        NatTrans.id_app]
      rw [← neg_one_smul ℂ (drinfeldMorphism SVec.fermion), MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, neg_one_smul]
    rw [ribbonScalarDim, hd, ← neg_one_smul ℂ, endScalar_smul hU, neg_one_mul]
    rfl
  by_contra h
  push Not at h
  have h1 := h (Iso.refl _) isRibbon_refl_of_symmetric
  have h2 := h oddParityTwist isRibbon_oddParityTwist
  rw [hsum _ rfl] at h1
  rw [hsum _ SVec.parity_unit, hd] at h2
  have h3 : (2 : ℂ) = 0 := by linear_combination h1 + h2
  exact two_ne_zero h3

end SignAlgebra

end TensorCat

end
