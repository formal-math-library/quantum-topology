import Canon.Lemmas.MainEquivalence.Coefficients.LineKernel
import Canon.Lemmas.MainEquivalence.ProjectiveLine.InverseImageSections

/-!
# Inverse images along an affine line

Let `B` be the ring of polynomials in one variable over a `k`-algebra `S`, where `k` has
characteristic zero. On the inverse image of a module over the operators of `S` the derivative along
the variable is surjective, and its kernel is the module.

## Main definitions and results

* `DerivedGeometry.IsMonomialBasis.constants`: a module as the constants of its inverse image.
* `DerivedGeometry.IsMonomialBasis.shortExact_constants`: they are the kernel of the derivative.
-/

universe u

noncomputable section

open CategoryTheory Limits TensorProduct
open DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer

namespace DerivedGeometry.IsMonomialBasis

variable {k S B : Type u} [Field k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {b : Module.Basis ℕ S B} (hb : IsMonomialBasis b)
  {D : Derivation S B B} (hD : D (b 1) = 1)

section Functions

include hb hD

omit [Algebra k S] [Algebra k B] [IsScalarTower k S B] in
/-- The coefficients of a derivative. -/
theorem repr_derivation (x : B) (i : ℕ) : b.repr (D x) i = (i + 1) • b.repr x (i + 1) := by
  refine induction_on_basis b (fun x => b.repr (D x) i = (i + 1) • b.repr x (i + 1)) x (by simp)
    (fun s j => ?_) fun x y hx hy => ?_
  · rw [hb.derivation_smul hD]
    simp only [map_nsmul, map_smul, Module.Basis.repr_self]
    rcases j with _ | j
    · simp
    · rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
  · simp only [map_add, Finsupp.add_apply, hx, hy, smul_add]

omit [Algebra k B] [IsScalarTower k S B] in
include k in
/-- The functions with derivative zero are the constants. -/
theorem exact_derivation [CharZero k] :
    Function.Exact (Algebra.linearMap S B) (D : B →ₗ[S] B) := fun x => by
  refine ⟨fun hx => ⟨b.repr x 0, b.ext_elem fun i => ?_⟩, ?_⟩
  · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, ← hb.zero_eq_one]
    rcases i with _ | i
    · simp
    · have h := (hb.repr_derivation hD x i).symm.trans
        (by rw [show D x = 0 from hx, map_zero, Finsupp.zero_apply] : b.repr (D x) i = 0)
      rw [← Nat.cast_smul_eq_nsmul k, smul_eq_zero] at h
      simpa using (h.resolve_left (Nat.cast_ne_zero.2 i.succ_ne_zero)).symm
  · rintro ⟨s, rfl⟩
    exact D.map_algebraMap s

end Functions

attribute [local instance] functionsModule

variable [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)]

variable (k) in
/-- A module over the operators of the constants as the constants of its inverse image. -/
def constants : 𝟭 _ ⟶ inverseImage k S B ⋙ hb.restrictOperators k where
  app M := ModuleCat.ofHom (X := M) (Y := (hb.restrictOperators k).obj ((inverseImage k S B).obj M))
    { toFun := toInverseImage B M
      map_add' := map_add _
      map_smul' P m := (smul_toInverseImage M (Q := hb.operatorMap k P) (fun s => by
        rw [Algebra.algebraMap_eq_smul_one, ← hb.zero_eq_one, operatorMap_smul, hb.zero_eq_one,
          ← Algebra.algebraMap_eq_smul_one]) m).symm }
  naturality M N u := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    rfl

omit hb in
/-- A derivation over the constants kills the module in the inverse image. -/
theorem relativeOperator_smul_toInverseImage (M : ModuleCat.{u} (differentialOperators k S))
    (m : M) : relativeOperator k S B D • toInverseImage B M m = 0 :=
  (smul_toInverseImage M (P := 0) (fun s => (D.map_algebraMap s).trans (map_zero _).symm) m).trans
    ((congrArg _ (zero_smul _ m)).trans (map_zero _))

omit hb in
/-- A derivation over the constants acts on inverse images through functions. -/
theorem toTensor_relativeOperator_smul (M : ModuleCat.{u} (differentialOperators k S))
    (x : (inverseImage k S B).obj M) :
    toTensor M (relativeOperator k S B D • x) = (D : B →ₗ[S] B).rTensor M (toTensor M x) := by
  have h (s : B) : relativeOperator k S B D * mulOperator s =
      mulOperator s * relativeOperator k S B D + mulOperator (D s) := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    show D (s * x) = s * D x + D s * x
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
  refine TensorProduct.induction_on (motive := fun y => toTensor M (relativeOperator k S B D •
    (show (inverseImage k S B).obj M from y)) = (D : B →ₗ[S] B).rTensor M y) x ?_ (fun s m => ?_)
    fun y z hy hz => ?_
  · exact (congrArg (toTensor M) (smul_zero _)).trans
      ((map_zero _).trans (map_zero ((D : B →ₗ[S] B).rTensor M)).symm)
  · have h₁ : relativeOperator k S B D • (show (inverseImage k S B).obj M from s ⊗ₜ[S] m) =
        (mulOperator (D s) : differentialOperators k B) • toInverseImage B M m := by
      rw [← mulOperator_smul_toInverseImage, smul_smul, h, add_smul, mul_smul,
        relativeOperator_smul_toInverseImage, smul_zero, zero_add]
    exact congrArg (toTensor M) (h₁.trans (mulOperator_smul_toInverseImage _ _))
  · exact (congrArg (toTensor M) (smul_add _ _ _)).trans ((map_add _ _ _).trans
      ((congrArg₂ _ hy hz).trans (map_add ((D : B →ₗ[S] B).rTensor M) y z).symm))

/-- The constants of an inverse image have derivative zero. -/
theorem constants_comp_derivativeMap :
    hb.constants k ≫ Functor.whiskerLeft (inverseImage k S B) (hb.derivativeMap k hD) = 0 :=
  NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun m =>
    relativeOperator_smul_toInverseImage M m))

/-- **A module is the kernel of the derivative** on its inverse image, which is surjective. -/
theorem shortExact_constants [CharZero k] (M : ModuleCat.{u} (differentialOperators k S)) :
    (ShortComplex.mk ((hb.constants k).app M)
      ((hb.derivativeMap k hD).app ((inverseImage k S B).obj M))
      (NatTrans.congr_app (hb.constants_comp_derivativeMap hD) M)).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun (x : (inverseImage k S B).obj M) hx => by
    have h : (D : B →ₗ[S] B).rTensor M (toTensor M x) = 0 :=
      (toTensor_relativeOperator_smul M x).symm.trans (congrArg (toTensor M) hx)
    obtain ⟨z, hz⟩ := (rTensor_exact M (hb.exact_derivation (k := k) hD)
      (hb.surjective_derivation (k := k) hD) _).1 h
    obtain ⟨m, rfl⟩ := (TensorProduct.lid S M).symm.surjective z
    refine ⟨m, Eq.trans ?_ hz⟩
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
    rfl
  mono_f := (ModuleCat.mono_iff_injective _).2 fun m m' h => by
    have h' (m : M) : TensorProduct.lid S M ((b.coord 0).rTensor M ((1 : B) ⊗ₜ[S] m)) = m := by
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← hb.zero_eq_one, b.coord_apply,
        b.repr_self, Finsupp.single_eq_same, one_smul]
    exact (h' m).symm.trans
      ((congrArg (TensorProduct.lid S M ∘ (b.coord 0).rTensor M) h).trans (h' m'))
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun (x : (inverseImage k S B).obj M) => by
    obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective M (g := (D : B →ₗ[S] B))
      (hb.surjective_derivation (k := k) hD) (toTensor M x)
    exact ⟨y, (toTensor_relativeOperator_smul M y).trans hy⟩

end DerivedGeometry.IsMonomialBasis

end
