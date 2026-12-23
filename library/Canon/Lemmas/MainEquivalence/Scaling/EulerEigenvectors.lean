import Canon.Lemmas.MainEquivalence.Frame.WeightedFiltration
import Canon.Lemmas.MainEquivalence.Scaling.InverseImageElements
import Canon.Lemmas.MainEquivalence.Scaling.SmoothScaling
import Mathlib.Algebra.Algebra.Rat

/-!
# Euler eigenvectors of modules with a scaling

Let an algebra map `a : R → R[T, T⁻¹]` scale weighted coordinates, and let the inverse images of a
module over the differential operators along `a` and along the constants be isomorphic. Then the
eigenvectors of the Euler operator span the module.

## Main results

* `DerivedGeometry.SmoothCrystals.iSup_eigenspace_eulerEnd_eq_top`
-/

noncomputable section

universe u

open CategoryTheory LaurentPolynomial

namespace DerivedGeometry.SmoothCrystals

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra.Smooth k R]

/-- **Modules with a scaling are spanned by Euler eigenvectors.** The weights of the scaling may be
multiples of those of the coordinates. -/
theorem iSup_eigenspace_eulerEnd_eq_top {d : ℕ} {c : CoordinateSystem k R (Fin d)} {A : Type*}
    [CommRing A] [Algebra A R] [Algebra A (differentialOperators k R)]
    (W : c.differentialFrame.WeightedCoordinates A) (e : R[T;T⁻¹] ≃ₐ[k] S) {φ₀ φ₁ : R →ₐ[k] S}
    (h₀ : ∀ r, φ₀ r = e (C r)) {n : ℤ} (hn : n ≠ 0)
    (h₁ : ∀ i, φ₁ (W.coord i) = e (.single (n * W.weight i) (W.coord i)))
    {ρ : S →+* R} (hρ : ∀ r, ρ (φ₁ r) = r) {M : ModuleCat.{u} (differentialOperators k R)}
    {N : ModuleCat.{u} (differentialOperators k S)} (hM₀ : IsInverseImage φ₀ M N)
    (hM₁ : IsInverseImage φ₁ M N) [Module ℚ M] : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤ := by
  obtain ⟨u, hu, hspan, -⟩ := hM₀.exists_elements
  obtain ⟨w, hw, -, hinj⟩ := hM₁.exists_elements
  replace hinj := hinj _ hρ
  let _ : Module ℚ N := Module.compHom N
    ((algebraMap k (differentialOperators k S)).comp (algebraMap ℚ k))
  let δ : Derivation k S S := (extendDerivation (0 : Derivation k R R) 1).conj e
  have hδ (i : ℤ) (r : R) : δ (e (.single i r)) = i • e (.single i r) := by
    rw [Derivation.conj_apply, extendDerivation_single, ← map_zsmul, one_mul,
      AddMonoidAlgebra.smul_single]
    simp
  let P : differentialOperators k S :=
    ⟨(δ : S →ₗ[k] S), 1, Derivation.isDifferentialOperatorLE_one δ⟩
  let p : Module.End ℚ N := (DistribSMul.toAddMonoidHom N P).toRatLinearMap
  have hP (s : S) : P * mulOperator s = mulOperator s * P + mulOperator (δ s) :=
    Subtype.ext (LinearMap.ext fun t => by
      change δ (s * t) = s * δ t + δ s * t
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm t])
  have hp : ⨆ μ, p.eigenspace μ = ⊤ := by
    have hPu (x : M) : P • u x = 0 := by
      refine (hu P 0 (fun r => ?_) x).trans ((congrArg u (zero_smul _ x)).trans (map_zero u))
      change δ (φ₀ r) = φ₀ 0
      rw [h₀, map_zero]
      exact (hδ 0 r).trans (zero_smul ℤ _)
    refine eq_top_iff.2 fun y hy => ?_
    clear hy
    induction hspan y using AddSubgroup.closure_induction with
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | neg y _ hy => exact neg_mem hy
    | mem y hy =>
      obtain ⟨s, x, rfl⟩ := hy
      obtain ⟨f, rfl⟩ := e.surjective s
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero, zero_smul]; exact zero_mem _
      | add s t hs ht => rw [map_add, map_add, add_smul]; exact add_mem hs ht
      | single i r =>
        refine Submodule.mem_iSup_of_mem (i : ℚ) (Module.End.mem_eigenspace_iff.2 ?_)
        change P • mulOperator _ • u x = _
        rw [← mul_smul, hP, add_smul, mul_smul, hPu, smul_zero, zero_add, hδ, map_zsmul,
          ← Int.cast_smul_eq_zsmul (differentialOperators k S), smul_eq_mul, mul_smul,
          Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  have hPw (x : M) : P • w x = n • w (W.euler • x) := by
    refine (hw P (n * W.euler) (fun r => ?_) x).trans ?_
    · let ev : differentialOperators k R →+ R := AddMonoidHom.mk' (fun Q => (Q : Module.End k R) r)
        fun _ _ => rfl
      have hE : ev W.euler = ∑ i, W.weight i • (W.coord i * c.deriv i r) := by
        rw [DifferentialFrame.WeightedCoordinates.euler, map_sum]
        exact Finset.sum_congr rfl fun i _ => map_zsmul ev _ _
      refine (c.deriv_algHom W.der_coord δ φ₁ r).trans ?_
      change _ = φ₁ (((n : differentialOperators k R) : Module.End k R) (ev W.euler))
      rw [show ((n : differentialOperators k R) : Module.End k R) (ev W.euler) = n • ev W.euler from
        by simp, map_zsmul, hE, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h₁, hδ, map_zsmul, map_mul, h₁, mul_smul, mul_smul_comm, mul_smul_comm, mul_comm]
    · rw [mul_smul, Int.cast_smul_eq_zsmul, map_zsmul]
  let f := w.toRatLinearMap
  have hf : ∀ y ∈ LinearMap.range f, p y ∈ LinearMap.range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨n • W.euler • x, (map_zsmul f n _).trans (hPw x).symm⟩
  have key : ⨆ μ, p.eigenspace μ ⊓ LinearMap.range f ≤
      (⨆ μ, (W.eulerEnd M).eigenspace μ).map f := by
    refine iSup_le fun μ => ?_
    rintro _ ⟨hy, x, rfl⟩
    refine ⟨x, Submodule.mem_iSup_of_mem (μ / n) (W.mem_eigenspace.2 (hinj ?_)), rfl⟩
    have h : (n : ℚ) • f (W.euler • x) = μ • f x :=
      (Int.cast_smul_eq_zsmul ℚ n _).trans ((hPw x).symm.trans (Module.End.mem_eigenspace_iff.1 hy))
    refine Eq.trans ?_ (map_smul f (μ / n) x).symm
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), one_smul]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨x', hx', h⟩ := key (Module.End.iSup_eigenspace_inf hp hf (LinearMap.mem_range_self f x))
  exact hinj h ▸ hx'

end DerivedGeometry.SmoothCrystals

end
