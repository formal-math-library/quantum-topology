/-
Cones over maps of the boundary of a square, and maps known on a compact set.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Radial extension from the boundary of a square

The unit sphere of the maximum norm of the plane is the boundary of a square.  A map of it extends
to the plane by the cone from a point; a map with `K` pieces gives one with `4 * K`, as the norm is
one of four linear functions.  A map of a compact image is continuous if its composition with the
covering map is.

## Main definitions and results

* `LowDimensionalTopology.Tower.radial`, `LowDimensionalTopology.Tower.HasPiecesOn.radial`.
* `LowDimensionalTopology.Tower.continuousOn_image_of_comp`.
* `LowDimensionalTopology.Tower.HasPiecesOn.of_leftInverse`: an inverse of a map of the line has no more
  pieces.
-/

open Set Metric Filter Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map is continuous on a compact image if its composition is continuous. -/
theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {S : Set X} (hS : IsCompact S)
    (hf : ContinuousOn f S) (hgf : ContinuousOn (g ∘ f) S) : ContinuousOn g (f '' S) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  obtain ⟨D, hD, hDS⟩ := continuousOn_iff_isClosed.1 hgf C hC
  refine ⟨f '' (D ∩ S), ((hS.inter_left hD).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, hDS ▸ ⟨hy, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have : x ∈ (g ∘ f) ⁻¹' C ∩ S := hDS.symm ▸ hx
    exact ⟨this.1, hy⟩

/-- The cone from `c` over a map of the boundary of the square. -/
def radial (c : W) (g : ℝ × ℝ → W) (y : ℝ × ℝ) : W :=
  c + ‖y‖ • (g (‖y‖⁻¹ • y) - c)

variable {c : W} {g : ℝ × ℝ → W}

/-- The cone at the centre. -/
@[simp]
theorem radial_zero (c : W) (g : ℝ × ℝ → W) : radial c g 0 = c := by simp [radial]

/-- The cone on a ray. -/
theorem radial_smul {r : ℝ} (hr : 0 ≤ r) {x : ℝ × ℝ} (hx : ‖x‖ = 1) :
    radial c g (r • x) = c + r • (g x - c) := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  · simp [radial, norm_smul, hx, abs_of_pos hr', smul_smul, hr'.ne']

/-- The cone extends the map. -/
theorem radial_eq {x : ℝ × ℝ} (hx : ‖x‖ = 1) : radial c g x = g x := by
  simp [radial, hx]

/-- Every point is on a ray. -/
theorem exists_smul_eq (y : ℝ × ℝ) : ∃ x : ℝ × ℝ, ‖x‖ = 1 ∧ y = ‖y‖ • x := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨(1, 0), by simp [Prod.norm_def], by simp⟩
  · exact ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy], by simp [smul_smul, hy]⟩

/-- Cones compose. -/
theorem radial_comp {h : ℝ × ℝ → W} {g : ℝ × ℝ → ℝ × ℝ} (hg : ∀ x, ‖x‖ = 1 → ‖g x‖ = 1)
    (y : ℝ × ℝ) : radial c h (radial 0 g y) = radial c (h ∘ g) y := by
  obtain ⟨x, hx, hy⟩ := exists_smul_eq y
  rw [hy, radial_smul (norm_nonneg _) hx, radial_smul (norm_nonneg _) hx, zero_add, sub_zero,
    radial_smul (norm_nonneg _) (hg x hx), Function.comp_apply]

/-- The cone over the identity. -/
theorem radial_id {g : ℝ × ℝ → ℝ × ℝ} (hg : ∀ x, ‖x‖ = 1 → g x = x) (y : ℝ × ℝ) :
    radial 0 g y = y := by
  obtain ⟨x, hx, hy⟩ := exists_smul_eq y
  rw [hy, radial_smul (norm_nonneg _) hx, hg x hx, zero_add, sub_zero]

/-- A cone over a map of the boundary to itself keeps the norm. -/
theorem norm_radial {g : ℝ × ℝ → ℝ × ℝ} (hg : ∀ x, ‖x‖ = 1 → ‖g x‖ = 1) (y : ℝ × ℝ) :
    ‖radial 0 g y‖ = ‖y‖ := by
  obtain ⟨x, hx, hy⟩ := exists_smul_eq y
  rw [hy, radial_smul (norm_nonneg _) hx, zero_add, sub_zero, norm_smul, norm_smul, hx, hg x hx]

/-- The cone over a continuous map is continuous. -/
theorem continuous_radial (c : W) (hg : ContinuousOn g (sphere 0 1)) :
    Continuous (radial c g) := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_sphere (0 : ℝ × ℝ) 1).image_of_continuousOn hg).isBounded.exists_norm_le
  have hdir : ∀ y : ℝ × ℝ, y ≠ 0 → ‖y‖⁻¹ • y ∈ sphere (0 : ℝ × ℝ) 1 := fun y hy => by
    simp [norm_smul, hy]
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, radial_zero, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_)
      (show Tendsto (fun z : ℝ × ℝ => ‖z‖ * (M + ‖c‖)) (𝓝 0) (𝓝 0) by
        simpa using (continuous_norm.tendsto (0 : ℝ × ℝ)).mul_const (M + ‖c‖))
    rw [radial, add_sub_cancel_left, norm_smul, norm_norm]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hM _ (mem_image_of_mem g (hdir z hz))) le_rfl)) (norm_nonneg _)
  · have hsub : ContinuousOn (fun z : ℝ × ℝ => ‖z‖⁻¹ • z) {z | z ≠ 0} :=
      (continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_id
    exact (continuousOn_const.add (continuous_norm.continuousOn.smul
      ((hg.comp hsub fun z hz => hdir z hz).sub continuousOn_const))).continuousAt
        (isOpen_ne.mem_nhds hy)

namespace HasPiecesOn

variable {K : ℕ}

/-- The pieces of a cone: four times as many. -/
theorem radial (c : W) (h : HasPiecesOn K g (sphere 0 1)) :
    HasPiecesOn (4 * K) (Tower.radial c g) univ := by
  obtain ⟨A, hA⟩ := h
  let L : Fin 4 → (ℝ × ℝ) →ₗ[ℝ] ℝ := ![LinearMap.fst ℝ ℝ ℝ, -LinearMap.fst ℝ ℝ ℝ,
    LinearMap.snd ℝ ℝ ℝ, -LinearMap.snd ℝ ℝ ℝ]
  refine ⟨fun p => AffineMap.const ℝ _ c + (((A (finProdFinEquiv.symm p).2).linear +
    (LinearMap.toSpanSingleton ℝ W (A (finProdFinEquiv.symm p).2 0 - c)).comp
      (L (finProdFinEquiv.symm p).1))).toAffineMap, fun y _ => ?_⟩
  obtain ⟨x, hx, hy⟩ := exists_smul_eq y
  obtain ⟨j, hj⟩ := hA x (by simpa using hx)
  obtain ⟨i, hi⟩ : ∃ i, L i y = ‖y‖ := by
    obtain ⟨a, b⟩ := y
    rw [Prod.norm_def]
    rcases max_choice ‖a‖ ‖b‖ with e | e <;> rw [e, Real.norm_eq_abs]
    · rcases abs_choice a with e | e
      · exact ⟨0, by simp [L, e]⟩
      · exact ⟨1, by simp [L, e]⟩
    · rcases abs_choice b with e | e
      · exact ⟨2, by simp [L, e]⟩
      · exact ⟨3, by simp [L, e]⟩
  have hAx : A j x = (A j).linear x + A j 0 := congrFun (A j).decomp x
  refine ⟨finProdFinEquiv (i, j), ?_⟩
  simp only [Equiv.symm_apply_apply, AffineMap.coe_add, AffineMap.coe_const,
    LinearMap.coe_toAffineMap, Pi.add_apply, Function.const_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, hi]
  rw [hy, Tower.radial_smul (norm_nonneg _) hx, hj, hAx, map_smul, norm_smul, norm_norm, hx,
    mul_one]
  module

/-- **Inverses on the line.**  An inverse of an injective map of the line has no more pieces. -/
theorem of_leftInverse {f : ℝ → V} {g : V → ℝ} {S : Set ℝ} (h : HasPiecesOn K f S)
    (hg : ∀ s ∈ S, g (f s) = s) : HasPiecesOn K g (f '' S) := by
  classical
  obtain ⟨A, hA⟩ := h
  have key : ∀ i, ∃ B : V →ᵃ[ℝ] ℝ, ∀ s ∈ S, f s = A i s → B (f s) = s := fun i => by
    by_cases hinj : (A i).linear 1 = 0
    · by_cases hex : ∃ s ∈ S, f s = A i s
      · obtain ⟨s₀, hs₀, e₀⟩ := hex
        refine ⟨AffineMap.const ℝ V s₀, fun s hs e => ?_⟩
        have hc : A i s = A i s₀ := by
          rw [congrFun (A i).decomp s, congrFun (A i).decomp s₀]
          simp only [Pi.add_apply]
          rw [← mul_one s, ← mul_one s₀, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul, hinj,
            smul_zero, smul_zero]
        show s₀ = s
        rw [← hg s hs, e, hc, ← e₀, hg s₀ hs₀]
      · exact ⟨AffineMap.const ℝ V 0, fun s hs e => absurd ⟨s, hs, e⟩ hex⟩
    · obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (A i).linear (by
        refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
        rw [← mul_one x, ← smul_eq_mul, map_smul] at hx
        exact (smul_eq_zero.1 hx).resolve_right hinj)
      refine ⟨φ.toAffineMap.comp (AffineMap.id ℝ V - AffineMap.const ℝ V (A i 0)),
        fun s _ e => ?_⟩
      have hd : f s - A i 0 = (A i).linear s := by
        rw [e, congrFun (A i).decomp s]
        simp
      simpa [hd] using LinearMap.congr_fun hφ s
  choose B hB using key
  refine ⟨B, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨i, hi⟩ := hA s hs
  exact ⟨i, by rw [hB i s hs hi, hg s hs]⟩

/-- The pieces of a pair. -/
theorem prodMk {L : ℕ} {X : Set U} {f : U → V} {f' : U → W} (hf : HasPiecesOn K f X)
    (hf' : HasPiecesOn L f' X) : HasPiecesOn (K * L) (fun x => (f x, f' x)) X := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hf'
  refine ⟨fun p => (A (finProdFinEquiv.symm p).1).prod (B (finProdFinEquiv.symm p).2),
    fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hA x hx
  obtain ⟨j, hj⟩ := hB x hx
  exact ⟨finProdFinEquiv (i, j), by simp [hi, hj]⟩

end HasPiecesOn

end LowDimensionalTopology.Tower
