/-
The trajectories between two neighbouring eigenvectors at whose time zero a section vanishes.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.LineTrajectories
import Canon.Lemmas.MonopoleFloer.Reducible.LineZeros
import Canon.Lemmas.MonopoleFloer.Signs.OrientedPaths

/-!
# Zeros of sections and trajectories

Over a connection, the trajectories of the blow-up between the eigenvectors of two neighbouring
eigenvalues of the Dirac operator are a plane without its origin.  A section of the line bundle of
the basepoint gives a function on this plane, whose zeros are the trajectories that the map `U`
counts.

## Main results

* `MonopoleFloer.IsGenericSection.sectionDeriv_linePath`: the derivative of the section.
* `MonopoleFloer.IsGenericSection.bijOn_gaugeOrbit_linePath`: **the zeros** are the trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {φ ψ : Y → ℍ[ℝ]} {A : Y → Fin 3 → ℝ}

/-- The variations are linear in the direction. -/
private theorem sum_smul_lineVariation (δ : ℝ) (z : ℂ) (x : Fin 2 → ℝ) (t : ℝ) :
    ∑ i, x i • lineVariation he u φ ψ δ z (![1, Complex.I] i) t =
      lineVariation he u φ ψ δ z (x 0 + x 1 * Complex.I) t := by
  let L : ℂ →ₗ[ℝ] Y → ℍ[ℝ] := spinorSum he u φ ψ ∘ₗ
    (fderiv ℝ unitPair (Real.exp (δ * t) • z) : ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ
      (Real.exp (δ * t) • LinearMap.id)
  have h1 (v : ℂ) : lineVariation he u φ ψ δ z v t = (0, 0, L v) := by
    rw [lineVariation, ← fderiv_unitPair]
    rfl
  have h2 : (x 0 + x 1 * Complex.I : ℂ) = x 0 • (1 : ℂ) + x 1 • Complex.I := by simp
  rw [Fin.sum_univ_two, h1, h1, h1, h2, map_add, map_smul, map_smul]
  exact Prod.ext (by simp) (Prod.ext (by simp) rfl)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {q : Field Y → Field Y} {p : Y} {σ : BlownUp Y → ℂ} (hσ : IsGenericSection he u q p σ)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} (hac : a.IsRepresentedBy he u q ⟨A, 0, φ⟩)
  (hbc : b.IsRepresentedBy he u q ⟨A, 0, ψ⟩)
  (hlt : rate he u q ⟨A, 0, ψ⟩ < rate he u q ⟨A, 0, φ⟩) {δ : ℝ}

include hσ hu hu0 hq hac hbc hlt

/-- **The derivative of a section** at a trajectory where it vanishes. -/
theorem IsGenericSection.sectionDeriv_linePath {z : ℂ} (hz : σ (sumPoint he u A φ ψ z) = 0)
    {w : ℝ → Tangent Y} {v : ℂ} {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hw : w 0 = lineVariation he u φ ψ δ z v 0 +
      gaugeDirection (e := e) he u (linePath he u A φ ψ δ z 0) f) :
    sectionDeriv σ (linePath he u A φ ψ δ z) w =
      fderiv ℝ (fun z => σ (sumPoint he u A φ ψ z)) z v := by
  have hc := hac.1.1.1
  have hc' := hbc.1.1.1
  have hn := contMDiff_direction he u hu hu0
  have h1 : linePath he u A φ ψ δ z 0 = sumPoint he u A φ ψ z := by simp [linePath]
  have h2 := (isConfiguration_sumPoint hu hu0 hq hac.1 hbc.1 hlt z).1
  have h3 := isSmoothField_gaugeDirection he hn h2 hf
  have h4 := hσ.1.deriv_move_add_smul he u h2 (v := lineVariation he u φ ψ δ z v 0)
    ⟨contMDiff_const, contMDiff_spinorSum hn hc.2 hc'.2 _⟩ h3 1 1
  rw [one_smul, one_smul, one_smul, one_smul, hσ.1.deriv_move_gaugeDirection he u h2 hf h3 hz,
    add_zero] at h4
  rw [(hasFDerivAt_sumPoint hu hu0 hc.1 hc.2 hc'.2 hσ.1 δ).2, sectionDeriv, sectionDeriv, hw, h1]
  exact h4

variable [ConnectedSpace Y] (ha : IsAdmissiblePerturbation he u q)
  (hgap : ∀ c, IsCriticalPoint he u q c → c.radius = 0 → c.form = A →
    rate he u q c ≤ rate he u q ⟨A, 0, ψ⟩ ∨ rate he u q ⟨A, 0, φ⟩ ≤ rate he u q c)
  (hδ : rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩ = δ)

include ha hgap hδ

/-- The solutions of the linearised equation along a trajectory at a zero. -/
private theorem hasReducibleDimension_linePath {z : ℂ} (hz : σ (sumPoint he u A φ ψ z) = 0) :
    HasReducibleDimension he u q (linePath he u A φ ψ δ z) 2 := by
  obtain ⟨hz0, hd⟩ := (finsum_sign_sumPoint hu hu0 hq ha hac hbc hlt hgap hσ).1 z hz
  have h1 (v : ℂ) := isDecaying_lineVariation hu hu0 hq hac.1 hbc.1 hlt hz0 v
  have h2 (v : ℂ) := linearisedFlow_lineVariation hu hu0 hq hac.1 hbc.1 hlt z v
  have h3 {w : ℝ → Tangent Y} := exists_eq_lineVariation hu hu0 hq ha hac hbc hlt hgap hz0 (w := w)
  rw [hδ] at h1 h2 h3
  refine ⟨fun i => lineVariation he u φ ψ δ z (![1, Complex.I] i), fun i =>
    ⟨fun t => rfl, h1 _, h2 _⟩, fun w hw hw1 hw2 => ?_⟩
  obtain ⟨v, f, hf, hv⟩ := h3 hw hw1 hw2
  refine ⟨![v.re, v.im], ⟨f, hf, fun t => (hv t).trans ?_⟩, fun x ⟨f', hf', hx⟩ => ?_⟩
  · rw [sum_smul_lineVariation]
    simp
  · have h4 := hσ.sectionDeriv_linePath hu hu0 hq hac hbc hlt hz hf (hv 0)
    rw [hσ.sectionDeriv_linePath hu hu0 hq hac hbc hlt hz hf'
      ((hx 0).trans (congrArg (· + _) (sum_smul_lineVariation δ z x 0)))] at h4
    have h5 := (LinearMap.isUnit_iff_ker_eq_bot _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hd))
    have h6 := LinearMap.ker_eq_bot.1 h5 h4
    funext i
    fin_cases i <;> simp [← h6]

/-- **The zeros of a section** on the plane of the trajectories between two neighbouring
eigenvectors are the reducible trajectories that the map `U` counts. -/
theorem IsGenericSection.bijOn_gaugeOrbit_linePath :
    BijOn (fun z => gaugeOrbit (e := e) he u (linePath he u A φ ψ δ z))
      {z | σ (sumPoint he u A φ ψ z) = 0} (cutReducibleTrajectories he u q σ a b) := by
  have hn := contMDiff_direction he u hu hu0
  have hδ0 : 0 < δ := hδ ▸ sub_pos.2 hlt
  have hγ {z : ℂ} := isTrajectory_linePath hu hu0 hq hac.1 hbc.1 hlt hac hbc (z := z)
  have hline {γ : ℝ → BlownUp Y} := exists_eq_linePath hu hu0 hq ha hac hbc hlt hgap (γ := γ)
  have hE := equivalence_gauge (he := he) hu0 (⊥ : AddSubgroup ℝ)
  simp only [AddSubgroup.mem_bot, exists_eq_left, add_zero] at hE
  have h0 (z : ℂ) : linePath he u A φ ψ δ z 0 = sumPoint he u A φ ψ z := by simp [linePath]
  have hcf := isConfiguration_sumPoint hu hu0 hq hac.1 hbc.1 hlt
  rw [hδ] at hγ hline
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, ?_⟩
  · have hz0 := ((finsum_sign_sumPoint hu hu0 hq ha hac hbc hlt hgap hσ).1 z hz).1
    exact ⟨_, hγ hz0, fun t => rfl,
      hasReducibleDimension_linePath hσ hu hu0 hq hac hbc hlt ha hgap hδ hz, (h0 z).symm ▸ hz, rfl⟩
  · obtain ⟨g, hg, h1⟩ := (congrArg (linePath he u A φ ψ δ z ∈ ·) h).mp (hE.refl _)
    have hl (z : ℂ) : TendsToPoint e atBot (linePath he u A φ ψ δ z) ⟨A, 0, φ⟩ :=
      tendsToPoint_linePath_atBot hu hu0 hac.1.1.1.2 hbc.1.1.1.2 hδ0
    have h2 := (hl w).gauge hn hg (fun t => (hcf _).1) hac.1.1.1
    obtain rfl := eq_of_gauge_eq hu0 hac.1.1 hg (const_mem_gaugeGroup norm_one)
      ((h2.unique (h1 ▸ hl z)).trans (BlownUp.gauge_one _).symm)
    have h3 := congrFun h1 0
    simp only [BlownUp.gauge_one, h0] at h3
    have h4 : spinorSum he u φ ψ (unitPair z - unitPair w) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.2 (congrArg (·.spinor) h3))
    have h5 := integral_inner_spinorSum hu hu0 hq hac.1 hbc.1 hlt (unitPair z - unitPair w)
      (unitPair z - unitPair w)
    rw [h4] at h5
    simp only [Pi.zero_apply, inner_zero_left, integral_zero, Complex.add_re,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at h5
    have h6 := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).1
      h5.symm
    have h7 : unitPair z = unitPair w := Prod.ext (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h6.1))
      (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h6.2))
    have h8 (z : ℂ) : (unitPair z).2 / (unitPair z).1 = z := by
      have h9 : (((√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      simp only [unitPair, Prod.smul_mk, Complex.real_smul, mul_one]
      exact mul_div_cancel_left₀ z h9
    rw [← h8 z, h7, h8]
  · rintro P ⟨γ, h1, h2, -, h3, rfl⟩
    obtain ⟨g, hg, z, hz, rfl⟩ := hline h1 h2
    have h4 := (hσ.1.1 _ g hg (hcf _).1).symm.trans h3
    rw [← linePath, h0] at h4
    exact ⟨z, (mul_eq_zero.1 h4).resolve_left (norm_ne_zero_iff.1 (by simp [hg.2])),
      Set.ext fun κ => ⟨hE.trans (hE.symm ⟨g, hg, rfl⟩), hE.trans ⟨g, hg, rfl⟩⟩⟩

end MonopoleFloer
