/-
Logarithmic derivatives of a family of points that takes a plane to the Kostant slice.
-/
import Canon.Lemmas.StatementNotions.SliceForm.Automorphism
import Canon.Lemmas.StatementNotions.SliceForm.Eigenbasis
import Canon.Lemmas.StatementNotions.SliceForm.Estimate
import Canon.Lemmas.StatementNotions.SliceForm.Field
import Canon.Lemmas.StatementNotions.SliceForm.Logarithmic
import Canon.Lemmas.StatementNotions.Transporter.SliceSpace

/-!
# Planes that are conjugate to elements of the Kostant slice

Let `g` be a family of points of a group that depends polynomially on a point `q` of the plane, and
let it send the elements `e + τ q` of a Kostant slice to the points `x + q.1 • y + q.2 • z` of a
plane in the Lie algebra.  The Killing forms of the logarithmic derivatives of `g` with the vectors
of this plane are the coefficients of a closed form.  The proof compares both sides of the equation
that says this over a field with a valuation ring.

## Main results

* `StatementNotions.eq_of_forall_toForm_rightShift`: an element of the Lie algebra is determined by
  its values at translates.
* `StatementNotions.logarithmicDerivative_unique`: the logarithmic derivative is unique.
* `StatementNotions.killingForm_eq_of_plane`: the equation.
-/

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- An element of the Lie algebra is determined by its values at the translates of functions. -/
theorem eq_of_forall_toForm_rightShift (g : WithConv (H →ₐ[k] k)) {x y : PointDerivation k H}
    (h : ∀ φ, PointDerivation.toForm k H x (rightShift g.ofConv φ) =
      PointDerivation.toForm k H y (rightShift g.ofConv φ)) : x = y :=
  PointDerivation.ext fun φ ↦ by
    have h1 : rightShift g.ofConv (rightShift g⁻¹.ofConv φ) = φ := by
      rw [← AlgHom.comp_apply, rightShift_comp_rightShift, toConv_ofConv, toConv_ofConv,
        mul_inv_cancel, rightShift_one, AlgHom.id_apply]
    rw [← h1, h]

/-- The logarithmic derivative of a family of points is unique. -/
theorem logarithmicDerivative_unique {V : Type*} [AddCommGroup V] [Module k V]
    {g : V → WithConv (H →ₐ[k] k)} {A B : V → V →ₗ[k] PointDerivation k H}
    (hA : ∀ v w φ, differential (fun u ↦ (g u).ofConv φ) v w =
      PointDerivation.toForm k H (A v w) (rightShift (g v).ofConv φ))
    (hB : ∀ v w φ, differential (fun u ↦ (g u).ofConv φ) v w =
      PointDerivation.toForm k H (B v w) (rightShift (g v).ofConv φ)) : A = B :=
  funext fun v ↦ LinearMap.ext fun w ↦ eq_of_forall_toForm_rightShift (g v) fun φ ↦ by
    rw [← hA, hB]

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- **The logarithmic derivatives of a family of points that sends elements of a Kostant slice to
those of a plane** satisfy this equation. -/
theorem killingForm_eq_of_plane {g : k × k → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g)
    {τ : k × k → SliceSpace f} (hτ : IsPolynomialMap k τ) {x y z : PointDerivation k H}
    (h : ∀ q, lieAdjointRepresentation k H (g q) (e + τ q) = x + q.1 • y + q.2 • z)
    {A : k × k → k × k →ₗ[k] PointDerivation k H}
    (hA : ∀ v w φ, differential (fun u ↦ (g u).ofConv φ) v w =
      PointDerivation.toForm k H (A v w) (rightShift (g v).ofConv φ)) (q : k × k) :
    killingForm k _ (A q (1, 0)) z - killingForm k _ y (A q (0, 1)) =
      killingForm k _ (x + q.1 • y + q.2 • z) ⁅A q (1, 0), A q (0, 1)⁆ := by
  obtain ⟨ι, _, b, d, w, y₀, hb, hbe, hbf⟩ := exists_isGradedEigenbasis t he
  obtain ⟨K, _, _, O, φ, D, D', hO, hD, hD', -, hDφ, hD'φ, ⟨u, hu, hu1⟩, ⟨u', hu', hu1'⟩, hφ⟩ :=
    exists_valuationSubring k
  obtain ⟨M, hM⟩ := exists_lieEquiv_of_isPolynomialFamily φ hg
  obtain ⟨B, hB, hB'⟩ := exists_logarithmicDerivative hg
  obtain rfl := logarithmicDerivative_unique hA hB'
  obtain ⟨a, ha⟩ := exists_valueAt_eq (hB (1, 0))
  obtain ⟨a', ha'⟩ := exists_valueAt_eq (hB (0, 1))
  -- the logarithmic derivatives of the automorphism
  let ψ := φ.toLinearMap.rTensor (PointDerivation k H)
  have hlog {v p m} (hm : ∀ q, valueAt q m = A q v) {E : Derivation k K K}
      (hE : ∀ r, E (φ r) = φ (p * FunctionRing.derivative k (k × k) v r)) (x₀) :
      derive _ E (M (1 ⊗ₜ x₀)) = ⁅φ p • ψ m, M (1 ⊗ₜ x₀)⁆ := by
    obtain ⟨m', hm'⟩ := exists_valueAt_eq (isPolynomialMap_adjoint hg (isPolynomialMap_const x₀))
    have h1 : M (1 ⊗ₜ x₀) = ψ m' := by
      rw [← hM (1 ⊗ₜ x₀) m' fun v ↦ by rw [hm', valueAt_tmul, map_one, one_smul]]
      simp
    rw [h1, derive_rTensor hE, derive_eq_lie hg hA hm hm', rTensor_smul, rTensor_lie]
    exact (smul_lie (φ p) (ψ m) (ψ m')).symm
  -- the plane and the slice
  let l := FunctionRing.linear k (k × k) (LinearMap.fst k k k)
  let l' := FunctionRing.linear k (k × k) (LinearMap.snd k k k)
  let s : FunctionRing k (k × k) ⊗[k] PointDerivation k H := 1 ⊗ₜ x + l ⊗ₜ y + l' ⊗ₜ z
  obtain ⟨T, hT⟩ := exists_valueAt_eq ((isPolynomialMap_linear (Submodule.subtype _)).comp hτ)
  have hs (v) : valueAt v s = x + v.1 • y + v.2 • z := by simp [s, l, l']
  have hMs : M (1 ⊗ₜ e + ψ T) = ψ s := by
    rw [← hM (1 ⊗ₜ e + T) s fun v ↦ by
      rw [hs, map_add, hT, valueAt_tmul, map_one, one_smul]; exact (h v).symm]
    simp [ψ]
  have hT0 (i) (hi : 0 < d i) : (b.baseChange K).repr (ψ T) i = 0 := by
    have h0 : (b.baseChange (FunctionRing k (k × k))).repr T i = 0 := ext_evalAt fun v ↦ by
      rw [← repr_valueAt, hT, map_zero]
      exact hbf _ (τ v).2 i hi
    rw [repr_rTensor, h0, map_zero]
  have hψs : ψ s = φ l • (u ⊗ₜ x + 1 ⊗ₜ y + u' ⊗ₜ z) := by
    simp only [ψ, s, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, smul_add,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hu1, hu1']
  have hint (i) : (b.baseChange K).repr (u ⊗ₜ x + 1 ⊗ₜ y + u' ⊗ₜ z) i ∈ O := by
    simp only [map_add, Finsupp.add_apply, Basis.baseChange_repr_tmul, Algebra.smul_def]
    exact add_mem (add_mem (mul_mem (hO _) hu) (mul_mem (hO _) O.one_mem)) (mul_mem (hO _) hu')
  obtain ⟨u₀, hu₀, h0⟩ := hb.exists_killingForm_sub_eq (hlog ha hDφ) hO hD hD' (hlog ha' hD'φ) hbe
    hT0 hint (hMs.trans hψs)
  -- the alternating expression is zero
  let F : FunctionRing k (k × k) := killingForm _ _ a (1 ⊗ₜ z) - killingForm _ _ (1 ⊗ₜ y) a' -
    killingForm _ _ s ⁅a, a'⁆
  have hd : derive _ (FunctionRing.derivative k (k × k) (1, 0)) s = 1 ⊗ₜ y := by simp [s, l, l']
  have hd' : derive _ (FunctionRing.derivative k (k × k) (0, 1)) s = 1 ⊗ₜ z := by simp [s, l, l']
  have h1 : φ l * φ (l' * F) = φ l * u₀ := by
    rw [← h0, ← hψs, derive_rTensor hDφ, derive_rTensor hD'φ, hd, hd', ← rTensor_smul,
      ← rTensor_smul, ← rTensor_lie, killingForm_rTensor, killingForm_rTensor, killingForm_rTensor,
      ← map_sub, ← map_sub, ← map_mul]
    congr 1
    simp only [map_smul, LinearMap.smul_apply, smul_lie, lie_smul, smul_eq_mul, F]
    ring
  have hF : F = 0 := hφ F (mul_left_cancel₀ (left_ne_zero_of_mul (hu1 ▸ one_ne_zero)) h1 ▸ hu₀)
  have h2 := congrArg (evalAt q) hF
  simp only [F, map_sub, evalAt_killingForm, valueAt_lie, valueAt_tmul, ha, ha', hs, map_one,
    one_smul, map_zero] at h2
  exact sub_eq_zero.1 h2

end StatementNotions
