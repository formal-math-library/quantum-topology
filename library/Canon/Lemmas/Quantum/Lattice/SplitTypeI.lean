/-
The split property as a type I property of one region.
-/
import Canon.Lemmas.Quantum.Lattice.SplitStructure
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionCompression

/-!
# The split property and type I

For a pure state the product of the restrictions to two complementary sets of sites is
quasi-equivalent to the state exactly when the restriction to one of them generates a factor of
type I.  One direction is `IsSplit.isTypeI_generatedVonNeumannAlgebra`; in the other, the two
restrictions are sums of vector functionals of irreducible representations, and the products of
the vectors give a normal functional of the irreducible representation of the whole algebra.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.isFactorB_restrict`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.isSplit_of_isTypeI`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.isSplit_iff_isTypeI`.
-/

open scoped InnerProductSpace ComplexOrder

universe u v

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type v} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- In an irreducible representation every set of sites generates a factor. -/
theorem isFactorB_restrict (hπ : π.IsIrreducibleRep) :
    (π.comp (hι.regionAlgebra Γ).subtype).generatedVonNeumannAlgebra.IsFactorB := by
  intro z hz hz'
  let f : A →ₗ[ℂ] H →L[ℂ] H :=
    (LinearMap.mulLeft ℂ z - LinearMap.mulRight ℂ z).comp π.toAlgHom.toLinearMap
  refine hπ.exists_eq_smul_one fun x => ?_
  have hx : f x = 0 := by
    refine hι.mem_of_forall_mul_mem (Γ := Γ) (S := LinearMap.ker f) ?_ (fun a ha b hb => ?_) x
    · have hπc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le π a
      exact isClosed_eq ((continuous_const.mul hπc).sub (hπc.mul continuous_const)) continuous_const
    · have h1 : Commute z (π a) := (VonNeumannAlgebra.mem_commutant_iff.mp hz' _
        (StarAlgHom.apply_mem_generatedVonNeumannAlgebra
          (π.comp (hι.regionAlgebra Γ).subtype) ⟨a, ha⟩)).symm
      have h2 : Commute z (π b) := commute_generated disjoint_compl_right hz hb
      show z * π (a * b) - π (a * b) * z = 0
      rw [map_mul, sub_eq_zero]
      exact (h1.mul_right h2).eq
  exact (sub_eq_zero.1 hx).symm

/-- **Type I on one region gives the split property.** A pure state whose restriction generates a
factor of type I is quasi-equivalent to the product of its two restrictions. -/
theorem isSplit_of_isTypeI {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsPureState ω) {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion Γ ω) Θ)
    (h : σ.generatedVonNeumannAlgebra.IsTypeI) : hι.IsSplit Γ ω := by
  classical
  obtain ⟨H, _, _, _, π, Ω, hπΩ⟩ := IsSplit.exists_isGNSTriple_of_isState hω.1
  have hπ : π.IsIrreducibleRep := hω.isIrreducibleRep hπΩ
  have := hπ.1
  obtain ⟨e, -⟩ := StarAlgHom.isQuasiEquivalent_of_vectorFunctional
    (π'' := π.comp (hι.regionAlgebra Γ).subtype) (isFactorB_restrict hπ) hσ
    (hσ.ne_zero (by exact hω.1.apply_one)) Ω fun c => (hπΩ.inner_apply (c : A)).symm
  have hI := h.of_starAlgEquiv e.symm
  obtain ⟨L, _, _, _, ρ, -, hρ, he, -⟩ := exists_irreducible_of_isTypeI hI
  obtain ⟨L', _, _, _, ρ', -, hρ', he', -⟩ :=
    exists_irreducible_of_isTypeI (isTypeI_compl hπ hI)
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  have : IsClosed (hι.regionAlgebra Γᶜ : Set A) := hι.isClosed_regionAlgebra Γᶜ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  let _ : CStarAlgebra (hι.regionAlgebra Γᶜ) :=
    StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γᶜ)
  obtain ⟨κ, ξ, hξ⟩ := hρ.exists_vecSum_eq_of_isQuasiEquivalent he Ω
  obtain ⟨κ', ξ', hξ'⟩ := hρ'.exists_vecSum_eq_of_isQuasiEquivalent he' Ω
  have hvec : ∀ p : κ × κ', ∃ z : H, ‖z‖ = ‖ξ p.1‖ * ‖ξ' p.2‖ ∧
      ∀ (a : hι.regionAlgebra Γ) (b : hι.regionAlgebra Γᶜ), ⟪z, π ((a : A) * b) z⟫_ℂ =
        ⟪ξ p.1, ρ a (ξ p.1)⟫_ℂ * ⟪ξ' p.2, ρ' b (ξ' p.2)⟫_ℂ := fun p => by
    by_cases h0 : ξ p.1 = 0
    · exact ⟨0, by simp [h0], fun a b => by simp [h0]⟩
    by_cases h0' : ξ' p.2 = 0
    · exact ⟨0, by simp [h0'], fun a b => by simp [h0']⟩
    obtain ⟨w, hw, hwab⟩ := exists_vector_inner_eq_mul hπ hρ he hρ' he'
      (k := ((‖ξ p.1‖⁻¹ : ℝ) : ℂ) • ξ p.1) (by simp [norm_smul, h0])
      (k' := ((‖ξ' p.2‖⁻¹ : ℝ) : ℂ) • ξ' p.2) (by simp [norm_smul, h0'])
    refine ⟨((‖ξ p.1‖ * ‖ξ' p.2‖ : ℝ) : ℂ) • w, by simp [norm_smul, hw], fun a b => ?_⟩
    have hne : ((‖ξ p.1‖ : ℝ) : ℂ) ≠ 0 := by simp [h0]
    have hne' : ((‖ξ' p.2‖ : ℝ) : ℂ) ≠ 0 := by simp [h0']
    rw [map_smul, inner_smul_left, inner_smul_right, hwab, map_smul, inner_smul_left,
      inner_smul_right, map_smul, inner_smul_left, inner_smul_right]
    simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_mul, map_mul]
    field_simp
  choose z hz hzab using hvec
  have hsq : ∀ {κ : Type u} {L : Type u} [NormedAddCommGroup L] (ξ : lp (fun _ : κ => L) 2),
      Summable fun i => ‖ξ i‖ ^ 2 := fun ξ => by
    simpa using (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  let η : lp (fun _ : κ × κ' => H) 2 := ⟨z, memℓp_gen (by
    simpa [hz, mul_pow] using (hsq ξ).mul_of_nonneg (hsq ξ') (fun i => sq_nonneg _)
      fun j => sq_nonneg _)⟩
  let φ : A →ₗ[ℂ] ℂ :=
    { toFun := fun x => VonNeumannAlgebra.vecSum η (π x)
      map_add' := fun x y => by rw [map_add, VonNeumannAlgebra.vecSum_add]
      map_smul' := fun r x => by
        rw [map_smul, VonNeumannAlgebra.vecSum_smul, RingHom.id_apply, smul_eq_mul] }
  have hbound : ∀ {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
      (T : L →L[ℂ] L) (x : L), ‖⟪x, T x⟫_ℂ‖ ≤ ‖T‖ * ‖x‖ ^ 2 := fun T x =>
    (norm_inner_le_norm _ _).trans (by
      nlinarith [mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)])
  have hprod : ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, φ (a * b) = ω a * ω b := by
    intro a ha b hb
    rw [← hπΩ.inner_apply a, ← hπΩ.inner_apply b,
      show ⟪Ω, π a Ω⟫_ℂ = VonNeumannAlgebra.vecSum ξ (ρ ⟨a, ha⟩) from (hξ ⟨a, ha⟩).symm,
      show ⟪Ω, π b Ω⟫_ℂ = VonNeumannAlgebra.vecSum ξ' (ρ' ⟨b, hb⟩) from (hξ' ⟨b, hb⟩).symm]
    show VonNeumannAlgebra.vecSum η (π (a * b)) = _
    rw [VonNeumannAlgebra.vecSum_eq_tsum, VonNeumannAlgebra.vecSum_eq_tsum,
      VonNeumannAlgebra.vecSum_eq_tsum, tsum_mul_tsum_of_summable_norm
        (((hsq ξ).mul_left ‖ρ ⟨a, ha⟩‖).of_nonneg_of_le (fun _ => norm_nonneg _)
          fun i => hbound _ _)
        (((hsq ξ').mul_left ‖ρ' ⟨b, hb⟩‖).of_nonneg_of_le (fun _ => norm_nonneg _)
          fun i => hbound _ _)]
    exact tsum_congr fun p => hzab p ⟨a, ha⟩ ⟨b, hb⟩
  have h1 : φ 1 = 1 := by
    simpa [hω.1.apply_one] using hprod 1 (one_mem _) 1 (one_mem _)
  have hφ : CStarAlgebra.IsState φ := ⟨fun a => by
    show 0 ≤ VonNeumannAlgebra.vecSum η (π (star a * a))
    rw [VonNeumannAlgebra.vecSum_eq_tsum]
    refine tsum_nonneg fun i => ?_
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp, h1⟩
  obtain ⟨M, _, _, _, τ, Ψ, hτ⟩ := IsSplit.exists_isGNSTriple_of_isState hφ
  have hfac : π.generatedVonNeumannAlgebra.IsFactorB := fun x _ hx' =>
    hπ.exists_eq_smul_one fun a => VonNeumannAlgebra.mem_commutant_iff.mp hx' _
      (StarAlgHom.apply_mem_generatedVonNeumannAlgebra π a)
  obtain ⟨Φ, hΦ⟩ := hfac.exists_starAlgEquiv_of_cyclic π
    (StarAlgHom.apply_mem_generatedVonNeumannAlgebra π)
    (StarAlgHom.coe_generatedVonNeumannAlgebra π).le τ (hτ.ne_zero hφ.apply_one) hτ.denseRange
    η (fun a => (hτ.inner_apply a).symm) τ.generatedVonNeumannAlgebra
    (StarAlgHom.coe_generatedVonNeumannAlgebra τ)
  refine ⟨φ, hφ, hprod, H, inferInstance, inferInstance, inferInstance, π, Ω, M, inferInstance,
    inferInstance, inferInstance, τ, Ψ, hπΩ, hτ, Φ, fun a x hx => ?_⟩
  rw [show x = ⟨π a, StarAlgHom.apply_mem_generatedVonNeumannAlgebra π a⟩ from Subtype.ext hx, hΦ]

/-- **The split property of a pure state is type I of one region.** -/
theorem isSplit_iff_isTypeI {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsPureState ω) {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion Γ ω) Θ) :
    hι.IsSplit Γ ω ↔ σ.generatedVonNeumannAlgebra.IsTypeI :=
  ⟨fun hs => hs.isTypeI_generatedVonNeumannAlgebra hω hσ, isSplit_of_isTypeI hω hσ⟩

end Quantum.Lattice.IsQuasiLocalAlgebra
