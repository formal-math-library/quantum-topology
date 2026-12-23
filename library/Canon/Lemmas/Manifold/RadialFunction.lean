/-
The radial function of a compact star-shaped hypersurface.
-/
import Canon.Lemmas.Manifold.SmoothRoot
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Separation.Hausdorff

/-!
# Radial functions of star-shaped hypersurfaces

If every ray from the origin meets a compact set in exactly one point and near each of its points
the set is in the zero set of a smooth function whose derivative along the ray is not zero, then
the distance of that point from the origin is a smooth function of the direction.

## Main results

* `Manifold.exists_radialFunction`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The radial function of a star-shaped hypersurface is smooth.** -/
theorem exists_radialFunction {T : Set E} (hT : IsCompact T) (h0 : (0 : E) ∉ T)
    (huniq : ∀ y : E, y ≠ 0 → ∃! s : ℝ, 0 < s ∧ s • y ∈ T)
    (hloc : ∀ x ∈ T, ∃ Φ : E → ℝ, ContDiffAt ℝ ∞ Φ x ∧ (∀ᶠ z in 𝓝 x, z ∈ T → Φ z = 0) ∧
      fderiv ℝ Φ x x ≠ 0) :
    ∃ τ : E → ℝ, (∀ y : E, y ≠ 0 → ContDiffAt ℝ ∞ τ y) ∧
      (∀ (y : E) (c : ℝ), 0 < c → τ (c • y) = τ y) ∧
      (∀ y : E, y ≠ 0 → 0 < τ y ∧ (τ y / ‖y‖) • y ∈ T) ∧ (∀ x ∈ T, τ x = ‖x‖) ∧
      ∀ S : E ≃ₗᵢ[ℝ] E, (∀ x, S x ∈ T ↔ x ∈ T) → ∀ y, τ (S y) = τ y := by
  classical
  choose! σ hσ hσu using huniq
  let τ : E → ℝ := fun y => if y = 0 then 1 else σ y * ‖y‖
  have hτ : ∀ y, y ≠ 0 → τ y = σ y * ‖y‖ := fun y hy => if_neg hy
  have hσc : ∀ (y : E) (c : ℝ), y ≠ 0 → 0 < c → σ (c • y) = σ y / c := fun y c hy hc => by
    refine (hσu (c • y) (smul_ne_zero hc.ne' hy) _ ⟨div_pos (hσ y hy).1 hc, ?_⟩).symm
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    exact (hσ y hy).2
  have hhom : ∀ (y : E) (c : ℝ), 0 < c → τ (c • y) = τ y := fun y c hc => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [hτ y hy, hτ _ (smul_ne_zero hc.ne' hy), hσc y c hy hc, norm_smul,
        Real.norm_of_nonneg hc.le]
      field_simp
  have hmem : ∀ y : E, y ≠ 0 → 0 < τ y ∧ (τ y / ‖y‖) • y ∈ T := fun y hy => by
    have hn := norm_pos_iff.2 hy
    rw [hτ y hy, mul_div_assoc, div_self hn.ne', mul_one]
    exact ⟨mul_pos (hσ y hy).1 hn, (hσ y hy).2⟩
  have hT1 : ∀ x ∈ T, τ x = ‖x‖ := fun x hx => by
    have hx0 : x ≠ 0 := fun e => h0 (e ▸ hx)
    rw [hτ x hx0, ← hσu x hx0 1 ⟨one_pos, by rwa [one_smul]⟩, one_mul]
  refine ⟨τ, fun y hy => ?_, hhom, hmem, hT1, fun S hS y => ?_⟩
  swap
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy' : S y ≠ 0 := (S.map_eq_zero_iff).not.2 hy
      rw [hτ y hy, hτ _ hy', S.norm_map, hσu (S y) hy' (σ y) ⟨(hσ y hy).1, ?_⟩]
      rw [← map_smul, hS]
      exact (hσ y hy).2
  -- continuity through the homeomorphism with the unit sphere
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  let f : T → sphere (0 : E) 1 := fun x => ⟨‖(x : E)‖⁻¹ • (x : E), by
    have hx : (x : E) ≠ 0 := fun e => h0 (e ▸ x.2)
    simp [norm_smul, hx]⟩
  have hfc : Continuous f := by
    exact Continuous.subtype_mk (((continuous_norm.comp continuous_subtype_val).inv₀ fun x : T =>
      norm_ne_zero_iff.2 fun e : (x : E) = 0 => h0 (e ▸ x.2)).smul continuous_subtype_val) _
  have hs0 : ∀ u : sphere (0 : E) 1, (u : E) ≠ 0 := fun u e => by simpa [e] using u.2
  let g : sphere (0 : E) 1 → T := fun u => ⟨σ u • (u : E), (hσ _ (hs0 u)).2⟩
  let e : T ≃ sphere (0 : E) 1 :=
    { toFun := f
      invFun := g
      left_inv := fun x => Subtype.ext (by
        have hx : (x : E) ≠ 0 := fun h => h0 (h ▸ x.2)
        show σ (‖(x : E)‖⁻¹ • (x : E)) • (‖(x : E)‖⁻¹ • (x : E)) = x
        rw [hσc _ _ hx (by positivity), ← hσu _ hx 1 ⟨one_pos, by rw [one_smul]; exact x.2⟩,
          smul_smul, one_div, inv_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul])
      right_inv := fun u => Subtype.ext (by
        show ‖σ u • (u : E)‖⁻¹ • (σ u • (u : E)) = u
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (hσ _ (hs0 u)).1.le,
          smul_smul, inv_mul_cancel₀ (hσ _ (hs0 u)).1.ne', one_smul]) }
  have hgc : Continuous g := (Continuous.homeoOfEquivCompactToT2 (f := e) hfc).symm.continuous
  have hτg : ∀ z : E, ∀ hz : z ≠ 0,
      τ z = ‖(g ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩ : E)‖ := fun z hz => by
    show τ z = ‖σ (‖z‖⁻¹ • z) • (‖z‖⁻¹ • z)‖
    rw [hτ z hz, hσc z _ hz (by positivity), norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), mul_one, div_inv_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (hσ z hz).1.le (norm_nonneg _))]
  have hcont : ∀ z : E, z ≠ 0 → ContinuousAt τ z := fun z hz => by
    have hc : Continuous fun w : {w : E // w ≠ 0} =>
        ‖(g ⟨‖(w : E)‖⁻¹ • (w : E), by simp [norm_smul, w.2]⟩ : E)‖ :=
      (continuous_subtype_val.comp (hgc.comp (Continuous.subtype_mk
        (((continuous_norm.comp continuous_subtype_val).inv₀
          (fun w : {w : E // w ≠ 0} => by simpa using w.2)).smul continuous_subtype_val) _))).norm
    have : ContinuousOn τ {w : E | w ≠ 0} :=
      continuousOn_iff_continuous_domRestrict.2 (hc.congr fun w => (hτg w w.2).symm)
    exact this.continuousAt (isOpen_ne.mem_nhds hz)
  -- the root of the local equation
  set x := (τ y / ‖y‖) • y with hx
  have hn := norm_pos_iff.2 hy
  obtain ⟨Φ, hΦ, hzero, hd⟩ := hloc x (hmem y hy).2
  rw [← contMDiffAt_iff_contDiffAt]
  refine contMDiffAt_root (F := fun s z => Φ ((s / ‖z‖) • z)) (d := (τ y)⁻¹ * fderiv ℝ Φ x x) ?_ ?_
    (mul_ne_zero (inv_ne_zero (hmem y hy).1.ne') hd) (hcont y hy) ?_
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
    exact hΦ.comp (τ y, y) ((contDiffAt_fst.div ((contDiffAt_norm ℝ hy).comp (τ y, y) contDiffAt_snd)
      (show ‖y‖ ≠ 0 from hn.ne')).smul contDiffAt_snd)
  · have h1 : HasDerivAt (fun s : ℝ => (s / ‖y‖) • y) (‖y‖⁻¹ • y) (τ y) := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id (τ y)).mul_const ‖y‖⁻¹).smul_const y
    have h2 := (hΦ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (τ y) h1
    refine h2.congr_deriv ?_
    rw [map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    field_simp [(hmem y hy).1.ne']
  · have htend : ContinuousAt (fun z : E => (τ z / ‖z‖) • z) y :=
      ((hcont y hy).div continuous_norm.continuousAt hn.ne').smul continuousAt_id
    filter_upwards [htend.eventually hzero, isOpen_ne.mem_nhds hy] with z hz hz0
    exact hz (hmem z hz0).2

end Manifold

end
