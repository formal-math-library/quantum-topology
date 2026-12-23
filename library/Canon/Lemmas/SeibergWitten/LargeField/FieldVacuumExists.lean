/-
Vacua of a field off its zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FamilyCurvature
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuum
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature

/-!
# Vacua off the zeros of a field

Let `v` be a field without divergence.  Off its zeros there are spinors with the vector `v`, and
each of them solves the Dirac equation for some connection.  Two such pairs differ by a gauge
transformation, so their curvature, and the products of the spinor with its derivatives, depend on
the frame and on `v` only.

## Main results

* `SeibergWitten.LargeField.isVacuumAt_diracForm`: the connection of a spinor.
* `SeibergWitten.LargeField.IsVacuumAt.exists_gaugeField`: two vacua differ by a gauge
  transformation.
* `SeibergWitten.LargeField.exists_isVacuumData`: vacua exist, and their curvature and products are
  smooth in the point and in parameters.
-/

open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

section Algebra

variable {n : Fin 3 → ℝ} {φ ψ : ℍ[ℝ]}

/-- The action of the vector of a spinor on the spinor. -/
theorem imQ_spinorVector_mul_self (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    imQ (spinorVector n φ) * φ = ‖φ‖ ^ 2 • (φ * imQ n) := by
  rw [imQ_spinorVector, mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    Quaternion.mul_coe_eq_smul, sq]

theorem norm_imQ_spinorVector (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    ‖imQ (spinorVector n φ)‖ = ‖φ‖ ^ 2 := by
  rw [imQ_spinorVector, norm_mul, norm_mul, norm_imQ hn, norm_star, mul_one, sq]

/-- Spinors with the same vector differ by a phase. -/
theorem spinorSMul_of_spinorVector_eq (hn : n ⬝ᵥ n = 1) (hφ : φ ≠ 0)
    (h : spinorVector n φ = spinorVector n ψ) :
    ‖(‖φ‖ ^ 2)⁻¹ • spinorQuotient n φ ψ‖ = 1 ∧
      spinorSMul n ((‖φ‖ ^ 2)⁻¹ • spinorQuotient n φ ψ) φ = ψ := by
  have h0 : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 hφ
  have h1 : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← norm_imQ_spinorVector hn, h, norm_imQ_spinorVector hn]
  have h2 : imQ ((‖φ‖ ^ 2)⁻¹ • spinorVector n φ) * φ = φ * imQ n := by
    rw [show imQ _ = _ from map_smul imQCLM _ _, imQCLM_apply, smul_mul_assoc,
      imQ_spinorVector_mul_self, inv_smul_smul₀ (pow_ne_zero 2 h0)]
  have h3 : imQ ((‖φ‖ ^ 2)⁻¹ • spinorVector n φ) * ψ = ψ * imQ n := by
    rw [show imQ _ = _ from map_smul imQCLM _ _, imQCLM_apply, smul_mul_assoc, h,
      imQ_spinorVector_mul_self, ← h1, inv_smul_smul₀ (pow_ne_zero 2 h0)]
  have h4 (χ : ℍ[ℝ]) (h : imQ ((‖φ‖ ^ 2)⁻¹ • spinorVector n φ) * χ = χ * imQ n) :
      imQ ((‖φ‖ ^ 2)⁻¹ • spinorVector n φ) * (‖φ‖⁻¹ • χ) = ‖φ‖⁻¹ • χ * imQ n := by
    rw [mul_smul_comm, smul_mul_assoc, h]
  have h5 : spinorQuotient n (‖φ‖⁻¹ • φ) (‖φ‖⁻¹ • ψ) = (‖φ‖ ^ 2)⁻¹ • spinorQuotient n φ ψ := by
    apply Complex.ext <;> simp only [spinorQuotient, smul_mul_assoc, real_inner_smul_left,
      real_inner_smul_right, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
  have h6 : ‖‖φ‖⁻¹ • φ‖ = 1 := norm_smul_inv_norm hφ
  rw [← h5]
  constructor
  · rw [norm_spinorQuotient hn (h4 φ h2) (h4 ψ h3) h6, norm_smul, norm_inv, norm_norm,
      ← (pow_left_inj₀ (norm_nonneg φ) (norm_nonneg ψ) two_ne_zero).1 h1, inv_mul_cancel₀ h0]
  · have h7 := spinorSMul_spinorQuotient hn (h4 φ h2) (h4 ψ h3) h6
    rw [spinorSMul_smul] at h7
    exact smul_right_injective _ (inv_ne_zero h0) h7

/-- Near a vector that is not zero there are spinors with given vectors, which depend smoothly on
the vectors. -/
theorem exists_spinorVector_eq {s₀ n₀ : Fin 3 → ℝ} (hs : s₀ ≠ 0) :
    ∃ F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℍ[ℝ], (∀ᶠ p in 𝓝 (s₀, n₀), ContDiffAt ℝ ∞ F p) ∧
      ∀ᶠ p in 𝓝 (s₀, n₀), F p ≠ 0 ∧ (p.2 ⬝ᵥ p.2 = 1 → spinorVector p.2 (F p) = p.1) := by
  have hℓ {s : Fin 3 → ℝ} (hs : s ≠ 0) : 0 < √(s ⬝ᵥ s) :=
    Real.sqrt_pos.2 ((Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 hs))
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero ((√(s₀ ⬝ᵥ s₀))⁻¹ • s₀) n₀
  set A : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℍ[ℝ] := fun p =>
    alphaPart ((√(p.1 ⬝ᵥ p.1))⁻¹ • p.1) p.2 q
  have h0 {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hp : p.1 ≠ 0) :
      ContDiffAt ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => √(p.1 ⬝ᵥ p.1)) p := by
    refine ContDiffAt.sqrt ?_ (Real.sqrt_pos.1 (hℓ hp)).ne'
    simp only [dotProduct]
    fun_prop
  have h1 {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ A p := by
    simp only [A, alphaPart]
    exact (contDiffAt_const (c := (1 / 2 : ℝ))).smul (contDiffAt_const.sub
      (((imQCLM.contDiff.contDiffAt.comp p (((h0 hp).inv (hℓ hp).ne').smul contDiffAt_fst)).mul
        contDiffAt_const).mul (imQCLM.contDiff.contDiffAt.comp p contDiffAt_snd)))
  have h2 : ∀ᶠ p in 𝓝 (s₀, n₀), p.1 ≠ 0 ∧ A p ≠ 0 :=
    (continuous_fst.continuousAt.eventually_ne hs).and ((h1 hs).continuousAt.eventually_ne hq)
  refine ⟨fun p => (√√(p.1 ⬝ᵥ p.1) / ‖A p‖) • A p, h2.mono fun p hp => ?_,
    h2.mono fun p hp => ⟨?_, fun hn => ?_⟩⟩
  · exact (((h0 hp.1).sqrt (hℓ hp.1).ne').div ((h1 hp.1).norm ℝ hp.2)
      (norm_ne_zero_iff.2 hp.2)).smul (h1 hp.1)
  · exact smul_ne_zero (div_ne_zero (Real.sqrt_pos.2 (hℓ hp.1)).ne' (norm_ne_zero_iff.2 hp.2)) hp.2
  · have h3 := norm_ne_zero_iff.2 hp.2
    have h4 := (hℓ hp.1).ne'
    have h5 : ((√(p.1 ⬝ᵥ p.1))⁻¹ • p.1) ⬝ᵥ ((√(p.1 ⬝ᵥ p.1))⁻¹ • p.1) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv,
        Real.mul_self_sqrt (Real.sqrt_pos.1 (hℓ hp.1)).le, smul_eq_mul,
        inv_mul_cancel₀ (Real.sqrt_pos.1 (hℓ hp.1)).ne']
    refine (coe_add_imQ_inj (c := 0) (d := 0) ?_).2
    have h6 : A p * star (A p) = ((‖A p‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
    rw [imQ_spinorVector, smul_mul_assoc, ← imQ_mul_alphaPart h5 hn, Quaternion.star_smul,
      smul_mul_smul_comm, mul_assoc, h6, Quaternion.mul_coe_eq_smul, ← imQCLM_apply, map_smul,
      imQCLM_apply, smul_smul, smul_smul, div_mul_div_comm, Real.mul_self_sqrt (hℓ hp.1).le, ← sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 h3), mul_inv_cancel₀ h4, one_smul]

end Algebra

section Single

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x x' : MonopoleFloer.Field Y} {y : Y}

include hdir hn in
/-- **The connection of a spinor.**  A spinor whose vector has no divergence solves the Dirac
equation for some connection, off its zeros. -/
theorem isVacuumAt_diracForm (hdiv : ∀ z, FrameHodge.codifferential he (fun k x => v x k) z = 0)
    {h : Y → ℍ[ℝ]} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h) {σ : Y → ℝ} (hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ σ)
    (h1 : ∀ᶠ z in 𝓝 y, spinorVector (direction he u z) (h z) = v z)
    (h2 : ∀ᶠ z in 𝓝 y, σ z * ‖h z‖ ^ 2 = 1) :
    IsVacuumAt he u v (fun z => σ z • diracForm he u (0, h) z, h) y where
  isSmoothField := ⟨hσ.smul (contMDiff_diracForm hdir ⟨contMDiff_const, hh⟩), hh⟩
  spinorVector_eq := h1
  dirac_eq_zero := by
    filter_upwards [h1.eventually_nhds, h2] with z h1 h2
    set N := imQ (direction he u z)
    set D := dirac he u z 0 (h z) fun i => frameDeriv e i h z
    have h3 : ‖h z * N‖ = ‖h z‖ := by rw [norm_mul, norm_imQ (hn z), mul_one]
    have h4 : ‖h z‖ ≠ 0 := fun h5 => by simp [h5] at h2
    have h5 : ⟪D, h z * N⟫ = 0 := by
      have h6 : _ = 2 * ⟪D * N, h z⟫ :=
        codifferential_spinorVector (x := (0, h)) hdir hn ⟨contMDiff_const, hh⟩ z
      have h7 : FrameHodge.codifferential he
          (fun i y => spinorVector (direction he u y) (h y) i) z = 0 := by
        rw [← hdiv z, FrameHodge.codifferential, FrameHodge.codifferential]
        have h8 (i : Fin 3) : frameDeriv e i (fun y => spinorVector (direction he u y) (h y) i) z =
            frameDeriv e i (fun y => v y i) z :=
          frameDeriv_eq_of_eventuallyEq (h1.mono fun z hz => congrFun hz i) i
        simp only [h8, h1.self_of_nhds]
      rw [h7, inner_mul_imQ] at h6
      linarith
    have h6 := imQ_inner_mul (q := ‖h z‖⁻¹ • (h z * N))
      (by rw [norm_smul, norm_inv, norm_norm, h3, inv_mul_cancel₀ h4]) D
    have h7 : imQ (σ z • diracForm he u (0, h) z) = (2 * σ z * ‖h z‖) • imQ fun k =>
        ⟪D, imQ (Pi.single k 1) * (‖h z‖⁻¹ • (h z * N))⟫ := by
      rw [← imQCLM_apply, ← imQCLM_apply, ← map_smul]
      congr 1
      funext k
      simp only [diracForm, Pi.smul_apply, smul_eq_mul, mul_smul_comm, real_inner_smul_right,
        ← mul_assoc]
      field_simp
      rfl
    change dirac he u z (σ z • diracForm he u (0, h) z) (h z) _ = 0
    rw [← zero_add (σ z • diracForm he u (0, h) z), dirac_add_form, h7]
    rw [real_inner_smul_right, h5, mul_zero, zero_smul, sub_zero, mul_smul_comm] at h6
    rw [mul_assoc, smul_mul_assoc, smul_smul, (inv_smul_eq_iff₀ h4).1 h6, smul_smul,
      show 1 / 2 * (2 * σ z * ‖h z‖) * ‖h z‖ = σ z * ‖h z‖ ^ 2 by ring, h2, one_smul]
    exact sub_self D

variable [CompactSpace Y] [T2Space Y]

include hdir hn in
/-- **Two vacua differ by a gauge transformation.** -/
theorem IsVacuumAt.exists_gaugeField (hx : IsVacuumAt he u v x y) (hx' : IsVacuumAt he u v x' y)
    (hy : v y ≠ 0) : ∃ γ ∈ gaugeGroup Y, (gaugeField he u γ x).1 =ᶠ[𝓝 y] x'.1 ∧
      (gaugeField he u γ x).2 =ᶠ[𝓝 y] x'.2 := by
  have hu (y : Y) : u y ≠ 0 := fun h => by simpa [direction, h] using hn y
  have h0 {x : MonopoleFloer.Field Y} (hx : IsVacuumAt he u v x y) : ∀ᶠ p in 𝓝 y, x.2 p ≠ 0 := by
    refine hx.isSmoothField.2.continuous.continuousAt.eventually_ne fun h => hy ?_
    rw [← hx.spinorVector_eq.self_of_nhds, h]
    funext k
    simp [spinorVector]
  obtain ⟨ρ, hρ, h1⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (x := y)
    (f := fun p => (‖x.2 p‖ ^ 2)⁻¹) (by
      filter_upwards [h0 hx] with p hp
      have h2 : ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] => (‖q‖ ^ 2)⁻¹) (x.2 p) :=
        (contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hp))
      exact h2.contMDiffAt.comp p hx.isSmoothField.2.contMDiffAt)
  have h2 : ∀ᶠ p in 𝓝 y, ‖ρ p • spinorQuotient (direction he u p) (x.2 p) (x'.2 p)‖ = 1 ∧
      spinorSMul (direction he u p)
        (ρ p • spinorQuotient (direction he u p) (x.2 p) (x'.2 p)) (x.2 p) = x'.2 p := by
    filter_upwards [h0 hx, h1, hx.spinorVector_eq, hx'.spinorVector_eq] with p h3 h4 h5 h6
    rw [h4]
    exact spinorSMul_of_spinorVector_eq (hn p) h3 (h5.trans h6.symm)
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  obtain ⟨γ, hγ, h3⟩ := exists_mem_gaugeGroup_eventuallyEq (y := y)
    (g := fun p => ρ p • spinorQuotient (direction he u p) (x.2 p) (x'.2 p)) (by
      have h4 := Complex.ofRealCLM.contMDiff.comp (contMDiff_bilin (innerSL ℝ) hx.isSmoothField.2
        hx'.isSmoothField.2)
      have h5 := (Complex.I • Complex.ofRealCLM).contMDiff.comp (contMDiff_bilin (innerSL ℝ)
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.isSmoothField.2 hN)
          hx'.isSmoothField.2)
      refine hρ.smul ((h4.sub h5).congr fun p => ?_)
      apply Complex.ext <;> simp [spinorQuotient] <;> rfl) (h2.mono fun p hp => hp.1)
  have h4 : (gaugeField he u γ x).2 =ᶠ[𝓝 y] x'.2 := by
    filter_upwards [h2, h3] with p h5 h6
    change spinorSMul (direction he u p) (γ p) (x.2 p) = _
    rw [h6, h5.2]
  refine ⟨γ, hγ, ?_, h4⟩
  filter_upwards [h0 hx', hx.dirac_eq_zero, hx'.dirac_eq_zero, h4.eventuallyEq_nhds]
    with p h5 h6 h6' h7
  have h8 := congrFun (congrArg Prod.snd (gradient_gaugeField_of_equivariant hu hdir hγ
    (q := fun _ => 0) hx.isSmoothField (Prod.ext rfl (funext fun y => (zero_mul _).symm)))) p
  simp only [gradient, diracOperator, turnField, h6, h7.eq_of_nhds,
    frameDeriv_eq_of_eventuallyEq h7] at h8
  rw [Prod.snd_zero, Pi.zero_apply, neg_zero, add_zero, add_zero, neg_eq_iff_eq_neg] at h8
  set c := (gaugeField he u γ x).1 p - x'.1 p
  have h9 := dirac_add_form (he := he) (u := u) (y := p) (x'.1 p) c (x'.2 p)
    fun i => frameDeriv e i x'.2 p
  have h10 : x'.1 p + c = (gaugeField he u γ x).1 p := add_sub_cancel _ _
  have h11 : x'.2 p * imQ (direction he u p) ≠ 0 := norm_ne_zero_iff.1 (by
    rwa [norm_mul, norm_imQ (hn p), mul_one, norm_ne_zero_iff])
  rw [h10, h8, h6', mul_assoc] at h9
  have h12 : imQ c = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right h11
    simpa [spinorSMul] using h9
  have h13 := (coe_add_imQ_inj (c := 0) (d := 0) (w := c) (x := 0)
    (congrArg _ (h12.trans (map_zero imQCLM).symm))).2
  exact sub_eq_zero.1 h13

include hdir hn in
/-- Vacua have the same curvature. -/
theorem IsVacuumAt.starCurvature_eq (hx : IsVacuumAt he u v x y) (hx' : IsVacuumAt he u v x' y)
    (hy : v y ≠ 0) : starCurvature he u x.1 y = starCurvature he u x'.1 y := by
  obtain ⟨γ, hγ, h1, -⟩ := hx.exists_gaugeField hdir hn hx' hy
  rw [← starCurvature_eq_of_eventuallyEq h1, starCurvature_gaugeField hdir hn hγ hx.isSmoothField]

include hdir hn in
/-- The products of the spinor of a vacuum with its derivatives do not depend on the vacuum. -/
theorem IsVacuumAt.inner_eq (hx : IsVacuumAt he u v x y) (hx' : IsVacuumAt he u v x' y)
    (hy : v y ≠ 0) (j k : Fin 3) :
    ⟪x.2 y, imQ (Pi.single k 1) *
      spinorDeriv he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) j⟫ =
    ⟪x'.2 y, imQ (Pi.single k 1) *
      spinorDeriv he u y (x'.1 y) (x'.2 y) (fun i => frameDeriv e i x'.2 y) j⟫ := by
  have hu (y : Y) : u y ≠ 0 := fun h => by simpa [direction, h] using hn y
  obtain ⟨γ, hγ, h1, h2⟩ := hx.exists_gaugeField hdir hn hx' hy
  have h3 := spinorDeriv_gaugeJet he u hu y (γ y) (fun k => -(conj (γ y) * frameDeriv e k γ y).im)
    (x.2 y) (x.1 y) (fun i => frameDeriv e i x.2 y) j
  have h4 : (x.1 y + (2 : ℝ) • fun k => -(conj (γ y) * frameDeriv e k γ y).im) = x'.1 y := by
    rw [← h1.self_of_nhds]
    funext k
    simp only [gaugeField, inv_eq_conj hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [← frameDeriv_gaugeField_snd hdir hγ hx.isSmoothField y] at h3
  have h5 : spinorSMul (direction he u y) (γ y) (x.2 y) = x'.2 y := h2.self_of_nhds
  simp only [frameDeriv_eq_of_eventuallyEq h2, h4, h5] at h3
  rw [h3, ← h5, spinorSMul, spinorSMul, ← mul_assoc]
  exact (inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)) (hγ.2 y) _ _).symm

end Single

section Existence

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
  (hv : IsSmoothFunctionFamily v)
  (hv0 : ∀ w y, FrameHodge.codifferential (he w) (fun k x => v w x k) y = 0)

include hE hdir hn hv hv0

/-- Vacua for near parameters and near points. -/
theorem exists_isVacuumAt {w : W} {y : Y} (hy : v w y ≠ 0) :
    ∃ (a : W → Y → Fin 3 → ℝ) (φ : W → Y → ℍ[ℝ]), IsSmoothFunctionFamily a ∧
      IsSmoothFunctionFamily φ ∧
      ∀ᶠ p in 𝓝 (w, y), IsVacuumAt (he p.1) (u p.1) (v p.1) (a p.1, φ p.1) p.2 := by
  obtain ⟨F, hF, h1⟩ := exists_spinorVector_eq (n₀ := direction (he w) (u w) y) hy
  obtain ⟨F', hF', h2⟩ := exists_contMDiff_eventuallyEq
    (I := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))) (hF.mono fun p hp => hp.contMDiffAt)
  obtain ⟨S, hS, h3⟩ := exists_contMDiff_eventuallyEq
    (I := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))) (f := fun p => (‖F' p‖ ^ 2)⁻¹)
    (x := (v w y, direction (he w) (u w) y)) (by
      filter_upwards [h1, h2] with p h4 h5
      exact (((contDiff_norm_sq ℝ).comp hF'.contDiff).contDiffAt.inv
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (h5 ▸ h4.1)))).contMDiffAt)
  have h4 : IsSmoothFunctionFamily fun w y => (v w y, direction (he w) (u w) y) :=
    hv.prodMk_space hdir
  have h5 : IsSmoothFunctionFamily fun w y => F' (v w y, direction (he w) (u w) y) := hF'.comp h4
  have h6 : IsSmoothFunctionFamily fun w y => S (v w y, direction (he w) (u w) y) := hS.comp h4
  have h7 : ∀ᶠ p in 𝓝 (w, y), spinorVector (direction (he p.1) (u p.1) p.2)
      (F' (v p.1 p.2, direction (he p.1) (u p.1) p.2)) = v p.1 p.2 ∧
      S (v p.1 p.2, direction (he p.1) (u p.1) p.2) *
        ‖F' (v p.1 p.2, direction (he p.1) (u p.1) p.2)‖ ^ 2 = 1 := by
    have h8 := h4.continuous.tendsto (w, y)
    filter_upwards [h8.eventually h1, h8.eventually h2, h8.eventually h3] with p h8 h9 h10
    rw [h10, h9]
    exact ⟨h8.2 (hn _ _), inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h8.1))⟩
  have h8 : IsSmoothFunctionFamily fun w => diracForm (he w) (u w)
      (0, fun y => F' (v w y, direction (he w) (u w) y)) :=
    contMDiff_pi_space.2 fun k => (isSmoothFunctionFamily_bilin (innerSL ℝ)
      (hE.dirac hdir (a := fun _ => 0) contMDiff_const h5)
      (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (h5.clm_comp (.mul ℝ ℍ[ℝ] (imQ (Pi.single k 1))))
        (hdir.clm_comp imQCLM))).const_smul 2
  refine ⟨_, _, h6.smul h8, h5, h7.eventually_nhds.mono fun p hp => ?_⟩
  have h9 := hp.curry_nhds.self_of_nhds
  exact isVacuumAt_diracForm (hdir.contMDiff p.1) (hn p.1) (hv0 p.1) (h5.contMDiff p.1)
    (h6.contMDiff p.1) (h9.mono fun z hz => hz.1) (h9.mono fun z hz => hz.2)

variable [CompactSpace Y] [T2Space Y]

/-- **Vacua exist off the zeros** of the field, and what is gauge invariant depends smoothly on
everything. -/
theorem exists_isVacuumData : ∃ (A : W → Y → Fin 3 → ℝ) (τ : W → Y → Fin 3 → Fin 3 → ℝ),
    (∀ w, IsVacuumData (he w) (u w) (v w) (A w) (τ w)) ∧ ∀ w y, v w y ≠ 0 →
      (∃ x, IsVacuumAt (he w) (u w) (v w) x y) ∧
      ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : W × Y => A p.1 p.2) (w, y) ∧
      ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ (fun p : W × Y => τ p.1 p.2)
        (w, y) := by
  have h1 (w : W) (y : Y) : ∃ (A : Fin 3 → ℝ) (τ : Fin 3 → Fin 3 → ℝ), v w y ≠ 0 →
      ∀ x, IsVacuumAt (he w) (u w) (v w) x y → starCurvature (he w) (u w) x.1 y = A ∧
        ∀ j k, ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (he w) (u w) y (x.1 y) (x.2 y)
          (fun i => frameDeriv (e w) i x.2 y) j⟫ = τ j k := by
    by_cases h : ∃ x, IsVacuumAt (he w) (u w) (v w) x y
    · obtain ⟨x, hx⟩ := h
      exact ⟨_, fun j k => _, fun hy x' hx' =>
        ⟨hx'.starCurvature_eq (hdir.contMDiff w) (hn w) hx hy,
          hx'.inner_eq (hdir.contMDiff w) (hn w) hx hy⟩⟩
    · exact ⟨0, 0, fun _ x hx => absurd ⟨x, hx⟩ h⟩
  choose A τ h2 using h1
  refine ⟨A, τ, fun w => ⟨fun hy hx => (h2 w _ hy _ hx).1, fun hy hx => (h2 w _ hy _ hx).2⟩,
    fun w y hy => ?_⟩
  obtain ⟨a, φ, ha, hφ, h3⟩ := exists_isVacuumAt hE hdir hn hv hv0 hy
  have h4 : ∀ᶠ p in 𝓝 (w, y), v p.1 p.2 ≠ 0 := hv.continuous.continuousAt.eventually_ne hy
  refine ⟨⟨_, h3.self_of_nhds⟩, ?_, ?_⟩
  · refine (hE.starCurvature hdir ha).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h3, h4] with p h5 h6 using (h2 _ _ h6 _ h5).1.symm
  · have h5 : IsSmoothFunctionFamily fun w y (j k : Fin 3) => ⟪φ w y, imQ (Pi.single k 1) *
        spinorDeriv (he w) (u w) y (a w y) (φ w y) (fun i => frameDeriv (e w) i (φ w) y) j⟫ :=
      contMDiff_pi_space.2 fun j => contMDiff_pi_space.2 fun k =>
        isSmoothFunctionFamily_bilin (innerSL ℝ) hφ ((hE.spinorDeriv hdir ha hφ j).clm_comp
          (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single k 1))))
    refine h5.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h3, h4] with p h5 h6
    exact funext fun j => funext fun k => ((h2 _ _ h6 _ h5).2 j k).symm

end Existence

end SeibergWitten.LargeField
