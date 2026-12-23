/-
The functional and the degree of solutions with a large perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.MonopoleFloer.Levels.TimeDerivative
import Canon.Lemmas.MonopoleFloer.Levels.VacuumValue
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Solutions

/-!
# The functional and the degree of solutions

For solutions of the monopole equations with the perturbation `r v - b` for large `r` the functional
of Chern and Simons and the degree are nearly proportional to each other.  The error is small
against the energy, with one constant for the times in a compact set.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_abs_chernSimonsDirac_add_le_of_isPath`
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer MeasureTheory SeibergWitten SeibergWitten.FlowAsymptotics
open SeibergWitten.LargeField FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

private theorem isVacuumDensity_mono {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {K L r : ℝ} {x : MonopoleFloer.Field Y} {f : Y → ℝ}
    (h : IsVacuumDensity he u K r x f) (hr : 0 ≤ r) (hKL : K ≤ L) :
    IsVacuumDensity he u L r x f := by
  have h0 (y : Y) : 0 ≤ r * f y + 1 := by have := mul_nonneg hr (h.nonneg y); linarith
  exact { h with
    le := fun y => (h.le y).trans hKL
    abs_frameDeriv_le := fun k y => (h.abs_frameDeriv_le k y).trans (by gcongr)
    abs_frameCurl_le := fun k y => (h.abs_frameCurl_le k y).trans
      (mul_le_mul_of_nonneg_right hKL (h0 y))
    norm_twistedDeriv_sq_le := fun k y => (h.norm_twistedDeriv_sq_le k y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKL hr) (h0 y)) }

variable [CompactSpace Y] [T2Space Y]

/-- The frames at the times of a compact set are comparable. -/
theorem exists_isComparable (P : DataPath Y) {M : Set ℝ} (hM : IsCompact M) :
    ∃ K, ∀ t ∈ M, IsComparable (P.isLocalFrameOn 0) (P.isLocalFrameOn t) K := by
  have hA := P.contMDiff_frameMatrix 0
  obtain ⟨K₁, -, h₁⟩ := exists_norm_le_of_isCompact hM
    (f := fun (p : Fin 3 × Fin 3) t y => frameMatrix (P.isLocalFrameOn 0) (P.frame t) y p.1 p.2)
    fun p => hA p.1 p.2
  obtain ⟨K₂, -, h₂⟩ := exists_norm_le_of_isCompact hM
    (f := fun (p : Fin 3 × Fin 3) t y => frameMatrix (P.isLocalFrameOn t) (P.frame 0) y p.1 p.2)
    fun p => by
      refine (contMDiff_inv_frameMatrix_family (P.isLocalFrameOn 0) P.isLocalFrameOn hA
        p.1 p.2).congr fun q => ?_
      have h := P.frameMatrix_mul 0 q.1 0 q.2
      rw [frameMatrix_self] at h
      rw [Matrix.inv_eq_left_inv h]
  obtain ⟨K₃, -, h₃⟩ := exists_norm_le_of_isCompact hM
    (f := fun (p : Fin 3 × Fin 3 × Fin 3) t =>
      structureFunction (P.isLocalFrameOn t) p.1 p.2.1 p.2.2) fun p =>
      IsFrameFamily.structureFunction ⟨_, P.isLocalFrameOn 0, hA⟩ P.isLocalFrameOn _ _ _
  exact ⟨max K₁ (max K₂ K₃), fun t ht =>
    ⟨fun y i j => (h₁ (i, j) t ht y).trans (le_max_left _ _),
      fun y i j => (h₂ (i, j) t ht y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun y i j k => (h₃ (i, j, k) t ht y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

variable [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The solutions at the times of a compact set are near vacua. -/
private theorem exists_density (P : DataPath Y) {M : Set ℝ} (hM : IsCompact M)
    {v b : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hb : IsSmoothFunctionFamily b) :
    ∃ K > 0, ∀ t ∈ M, ∀ r ≥ K, ∀ (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y), e = P.frame t → u = (P.datum t).field →
      ∀ x : MonopoleFloer.Field Y, IsPath he u (v t) (b t) r (fun _ => (x.1, (√r)⁻¹ • x.2)) →
        (∀ y, ‖((√r)⁻¹ • x.2) y‖ ^ 2 ≤ 2) ∧ ∃ f, IsVacuumDensity he u K r x f ∧
          r * ∫ y, f y ∂frameVolume e ≤
            K - ∫ y, v t y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e := by
  have hE : IsFrameFamily P.frame := ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩
  have hn (t : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn1 (t : ℝ) (y : Y) := dotProduct_direction_self (P.isLocalFrameOn t) (P.datum t).field
    ((P.datum t).field_ne_zero y)
  have hn' : IsSmoothFunctionFamily fun t =>
      SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field := by
    have h0 := hn 0
    simp_rw [funext (direction_datum (P := P) _)] at h0 ⊢
    exact isSmoothFunctionFamily_const h0
  obtain ⟨κ, hκ, h₀⟩ := exists_norm_sq_spinor_le_family hE hn hn1 hM hv hv1 hb
  obtain ⟨K, h₁⟩ := exists_isVacuumDensity_family hE hn' hn1 hM hv hv1 hb
  refine ⟨κ + |K|, by positivity, fun t ht r hr e he u h1 h2 x hx => ?_⟩
  subst h1 h2
  have hr0 : 0 < r := (by positivity : 0 < κ + |K|).trans_le hr
  obtain ⟨B, hB, -⟩ := exists_slice_le (hn t) hx
  obtain ⟨f, hf, hf'⟩ := h₁ t ht r (by linarith [le_abs_self K]) _ hx
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 hr0).ne'] at hf
  have hK : K ≤ κ + |K| := by linarith [le_abs_self K]
  refine ⟨fun y => (h₀ t ht r hr0 _ B hx (fun _ => hB) 0 y).trans ?_, f,
    isVacuumDensity_mono hf hr0.le hK, hf'.trans (sub_le_sub_right hK _)⟩
  linarith [(div_le_one hr0).2 (by linarith [abs_nonneg K] : κ ≤ r)]

/-- **The functional and the degree** of solutions with a large perturbation. -/
theorem exists_abs_chernSimonsDirac_add_le_of_isPath (P : DataPath Y) {M : Set ℝ}
    (hM : IsCompact M) {v b : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hb : IsSmoothFunctionFamily b) :
    ∃ C > 0, ∀ t ∈ M, ∀ r ≥ C, ∀ (P' : DataPath Y) τ, P'.frame τ = P.frame t →
      P'.direction = P.direction → ∀ x, IsSmoothField x →
      IsPath (P'.isLocalFrameOn τ) (P'.datum τ).field (v t) (b t) r
        (fun _ => (x.1, (√r)⁻¹ • x.2)) → (∀ y, ‖((√r)⁻¹ • x.2) y‖ ^ 2 ≤ 2) ∧
      ∀ T ∈ symmOps _, ‖T - (P'.datum τ).zeroPart x‖ ≤ 1 → ∀ m, (P'.datum τ).HasFlow T m →
        |chernSimonsDirac (P'.isLocalFrameOn τ) (P'.datum τ).field (x.1, 0) +
          2 * Real.pi ^ 2 * m| ≤ C * (√r * (C - ∫ y, v t y ⬝ᵥ starCurvature (P'.isLocalFrameOn τ)
            (P'.datum τ).field x.1 y ∂frameVolume (P'.frame τ))) := by
  have hdir (t : ℝ) := funext (direction_datum (P := P) t)
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field) :=
    SeibergWitten.contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  obtain ⟨K₁, hK₁, h₁⟩ := P.exists_density hM hv hv1 hb
  obtain ⟨K₂, h₂⟩ := P.exists_isComparable hM
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn 0)
  obtain ⟨E, hE, hpos⟩ := e
  obtain rfl : E = P.frame 0 := he
  obtain ⟨C, hC⟩ := exists_abs_chernSimonsDirac_add_le ⟨_, hE, hpos⟩ hn (max 1 (max K₁ K₂))
  refine ⟨1 + |C| + K₁, by positivity, fun t ht r hr P' τ hf hd x hs hx => ?_⟩
  have hC0 := abs_nonneg C
  have hC1 := le_abs_self C
  have hr0 : 0 < r := by linarith
  have hu : (P'.datum τ).field = (P.datum t).field := by
    change (fun y => ∑ k, P'.direction y k • P'.frame τ k y) = _
    rw [hf, hd]
    rfl
  obtain ⟨h3, f, h4, h5⟩ := h₁ t ht r (by linarith) _ _ _ hf hu x hx
  refine ⟨h3, fun T hT hTZ m hm => ?_⟩
  have hK (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (h : e' = P.frame t) :
      IsComparable (P.isLocalFrameOn 0) he' (max 1 (max K₁ K₂)) := by
    subst h
    exact (h₂ t ht).mono ((le_max_right _ _).trans (le_max_right _ _))
  refine (hC P' τ ⟨_, P'.isLocalFrameOn τ, fun y => (orientation_eq_of_det_frameMatrix_pos _ hE _
    (hf ▸ P.det_frameMatrix_pos t 0 y)).trans (hpos y)⟩ rfl (hK _ _ hf)
    ((funext (direction_datum τ)).trans (by rw [hd, hdir 0])) r (by linarith) x hs f
    (isVacuumDensity_mono h4 hr0.le ((le_max_left _ _).trans (le_max_right _ _))) T hT
    (hTZ.trans (le_max_left _ _)) m hm).trans ?_
  have h6 : 0 ≤ r * ∫ y, f y ∂frameVolume (P'.frame τ) :=
    mul_nonneg hr0.le (integral_nonneg h4.nonneg)
  gcongr <;> linarith

end FurtherProofs.MonopoleKnot.DataPath
