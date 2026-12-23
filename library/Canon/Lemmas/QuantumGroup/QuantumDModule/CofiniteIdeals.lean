/-
The matrix coefficients of a ribbon Hopf algebra and the restricted dual of an algebra.
-/
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients
import Canon.RingTheory.HopfAlgebra.Quantized.CoordinateRing

/-!
# Matrix coefficients and cofinite ideals

The elements of the space `O` of a ribbon Hopf algebra `U` are the matrix coefficients
`u ↦ φ (u • w)` of the modules of its class: sums of matrix coefficients are matrix coefficients of
direct sums. If every finite-dimensional module is in the class, they are the linear forms on `U`
that vanish on an ideal of finite codimension.

## Main results

* `Hopf.RibbonCompletion.mem_coefficientSpace_iff_exists`
* `Hopf.RibbonCompletion.coefficientSpace_le_restrictedDual`
* `Hopf.RibbonCompletion.coefficientSpace_eq_restrictedDual`
-/

universe u v

namespace Hopf.RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- A linear form on `U` is in `O` exactly when it is a matrix coefficient `u ↦ φ (u • w)` of a
module of the class. -/
theorem mem_coefficientSpace_iff_exists (f : Module.Dual k U) :
    f ∈ 𝓡.coefficientSpace ↔ ∃ (W : FDRep k U) (w : W.V) (φ : Module.Dual k W.V),
      𝓡.category W ∧ ∀ u, f u = φ (W.ρ u w) := by
  constructor
  · let S : Submodule k (Module.Dual k U) :=
      { carrier := {f | ∃ (W : FDRep k U) (w : W.V) (φ : Module.Dual k W.V),
          𝓡.category W ∧ ∀ u, f u = φ (W.ρ u w)}
        add_mem' := by
          rintro f g ⟨W, w, φ, hW, hf⟩ ⟨W', w', φ', hW', hg⟩
          exact ⟨_, (w, w'), φ.coprod φ', 𝓡.prod_mem W W' hW hW', fun u => by
            rw [LinearMap.add_apply, hf, hg]
            rfl⟩
        zero_mem' := ⟨FDRep.trivial k U, 0, 0, 𝓡.trivial_mem, fun _ => rfl⟩
        smul_mem' := by
          rintro c f ⟨W, w, φ, hW, hf⟩
          exact ⟨W, w, c • φ, hW, fun u => by rw [LinearMap.smul_apply, hf, LinearMap.smul_apply]⟩ }
    suffices 𝓡.coefficientSpace ≤ S from fun hf => this hf
    refine iSup_le fun W => ?_
    rintro _ ⟨ω, rfl⟩
    let b := Module.finBasis k W.1.V
    have h : W.1.ρ.toLinearMap.dualMap ω = ∑ ij, ω (b.end ij) •
        (b.coord ij.1 ∘ₗ LinearMap.applyₗ (b ij.2) ∘ₗ W.1.ρ.toLinearMap) := by
      refine LinearMap.ext fun u => ?_
      have e := congrArg ω (b.end.sum_repr (W.1.ρ u))
      rw [map_sum] at e
      rw [LinearMap.sum_apply]
      refine e.symm.trans (Finset.sum_congr rfl fun ij _ => ?_)
      rw [map_smul]
      change LinearMap.toMatrix b b (W.1.ρ u) ij.1 ij.2 * _ = _
      rw [LinearMap.toMatrix_apply, mul_comm]
      rfl
    rw [h]
    exact sum_mem fun ij _ => S.smul_mem _ ⟨W.1, b ij.2, b.coord ij.1, W.2, fun _ => rfl⟩
  · rintro ⟨W, w, φ, hW, hf⟩
    exact le_iSup (fun W : {W : FDRep k U // 𝓡.category W} =>
      LinearMap.range W.1.ρ.toLinearMap.dualMap) ⟨W, hW⟩
        ⟨φ ∘ₗ LinearMap.applyₗ w, LinearMap.ext fun u => (hf u).symm⟩

/-- The elements of `O` vanish on ideals of finite codimension. -/
theorem coefficientSpace_le_restrictedDual :
    𝓡.coefficientSpace ≤ Algebra.restrictedDual k U := by
  intro f hf
  obtain ⟨W, w, φ, -, h⟩ := (𝓡.mem_coefficientSpace_iff_exists f).1 hf
  refine ⟨RingHom.ker W.ρ, inferInstance, ?_, fun a ha => ?_⟩
  · have hker : LinearMap.ker W.ρ.toLinearMap = (RingHom.ker W.ρ).restrictScalars k := rfl
    exact LinearEquiv.finiteDimensional
      ((Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ W.ρ.toLinearMap.quotKerEquivRange).symm
  · rw [h, (RingHom.mem_ker).1 ha, LinearMap.zero_apply, map_zero]

/-- **If every finite-dimensional module is in the class, `O` is the restricted dual of `U`**: the
linear forms that vanish on an ideal of finite codimension. -/
theorem coefficientSpace_eq_restrictedDual (h : ∀ W, 𝓡.category W) :
    𝓡.coefficientSpace = Algebra.restrictedDual k U := by
  refine le_antisymm 𝓡.coefficientSpace_le_restrictedDual ?_
  rintro f ⟨I, hI, hfin, hf⟩
  have : FiniteDimensional k (U ⧸ I) :=
    LinearEquiv.finiteDimensional (Submodule.Quotient.restrictScalarsEquiv k I)
  let e := (Module.finBasis k (U ⧸ I)).equivFun
  let φ : Module.Dual k (U ⧸ I) := (I.restrictScalars k).liftQ f (fun a ha => hf a ha) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  let W : FDRep k U := ⟨Fin (Module.finrank k (U ⧸ I)) → k,
    (e.conjAlgEquiv k).toAlgHom.comp ((Algebra.lmul k (U ⧸ I)).comp (Ideal.Quotient.mkₐ k I))⟩
  refine (𝓡.mem_coefficientSpace_iff_exists f).2
    ⟨W, e (Ideal.Quotient.mk I 1), φ ∘ₗ e.symm.toLinearMap, h W, fun u => ?_⟩
  have hu : W.ρ u (e (Ideal.Quotient.mk I 1)) = e (Ideal.Quotient.mk I u) := by
    change e (Ideal.Quotient.mk I u * e.symm (e (Ideal.Quotient.mk I 1))) = _
    rw [e.symm_apply_apply, ← map_mul, mul_one]
  rw [hu]
  change _ = φ (e.symm (e _))
  rw [e.symm_apply_apply]
  rfl

end Hopf.RibbonCompletion
