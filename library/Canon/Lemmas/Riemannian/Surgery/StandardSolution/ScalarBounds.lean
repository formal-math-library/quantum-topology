/-
Bounds of the scalar curvature of non-negatively curved flows in dimension three.
-/
import Canon.Lemmas.Riemannian.HamiltonIvey.Local
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ExhaustionMaximum

/-!
# The scalar curvature under non-negative sectional curvature

In dimension three non-negative sectional curvature gives `|Ric|² ≤ R²/2` and `|Rm|² ≤ R²`, so
along a flow `∂R ≤ ΔR + R²`. Non-negative curvature is the hypothesis
`0 ≤ g(R(u, v) v, u)` for all `u`, `v`.

* `Riemannian.IsMetricOn.sectionalCurvature_nonneg_of_apply`, `sum_ric_nonneg_of_apply`: then the
  sectional curvatures and the Ricci tensor are non-negative, in every dimension.
* `Riemannian.ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg`: `0 ≤ R`, `|Ric|² ≤ R²/2` and
  `|Rm|² ≤ R²` at a point.
* `Riemannian.Coord.IsFlowOn.scal_le_div`: a flow on `ℝ³` with bounded, non-negative curvature and
  an exhaustion with bounded Laplacian has `R ≤ R₀ / (1 - R₀ t)` if `R ≤ R₀` at time `0`.
-/

open Matrix Set
open scoped ContDiff

namespace Riemannian

open Coord

namespace IsMetricOn

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- `0 ≤ g(R(u, v) v, u)` says that every sectional curvature is non-negative. -/
theorem sectionalCurvature_nonneg_of_apply (hg : IsMetricOn g U) (hy : y ∈ U)
    (hK : ∀ u v, 0 ≤ g y (curvature g y u v v) u) (u v : Space n) :
    0 ≤ sectionalCurvature g y u v := by
  refine div_nonneg ?_ ?_
  · rw [hg.apply_curvature_swap hy u v u v, neg_neg]
    exact hK u v
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hpos := hg.pos y hy u hu
      have hw : ∀ w, 0 ≤ g y w w := fun w => by
        rcases eq_or_ne w 0 with rfl | hw
        · simp
        · exact (hg.pos y hy w hw).le
      have h := hw (g y u u • v - g y u v • u)
      simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        hg.symm y v u] at h
      nlinarith

/-- Non-negative sectional curvature gives `0 ≤ R_ij v^i v^j`. -/
theorem sum_ric_nonneg_of_apply (hg : IsMetricOn g U) (hy : y ∈ U)
    (hK : ∀ u v, 0 ≤ g y (curvature g y u v v) u) (v : Space n) :
    0 ≤ ∑ i, ∑ j, v i * v j * ric g i j y := by
  rw [← ricci_eq_sum_ric hg hy]
  exact hg.ricci_nonneg_of_sectionalCurvature_nonneg hy
    (fun a b _ => hg.sectionalCurvature_nonneg_of_apply hy hK a b) v

end IsMetricOn

namespace ThreeDim

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- The three eigenvalues of a curvature operator that are non-negative: the sum of the squares
of their sums in pairs is at most half the square of the total. -/
theorem sum_sq_le_half_sq {d : Fin 3 → ℝ} (h : ∀ p q, p ≠ q → 0 ≤ d p + d q - (∑ i, d i) / 2) :
    0 ≤ ∑ i, d i ∧ ∑ i, d i ^ 2 ≤ (∑ i, d i) ^ 2 / 2 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  simp only [Fin.sum_univ_three] at h01 h02 h12 ⊢
  exact ⟨by linarith, by nlinarith [mul_nonneg h01 h02, mul_nonneg h01 h12, mul_nonneg h02 h12]⟩

/-- **Non-negative sectional curvature in dimension three** gives `0 ≤ R`, `|Ric|² ≤ R²/2` and
`|Rm|² ≤ R²`. -/
theorem ricci_bounds_of_sectionalCurvature_nonneg (hg : IsMetricOn g U) (hy : y ∈ U)
    (hsec : ∀ u v : Space 3, 0 ≤ g y (curvature g y u v v) u) :
    0 ≤ scal g y ∧ tensorInner g (ric g) (ric g) y ≤ scal g y ^ 2 / 2 ∧
      curvatureNormSq g y ≤ scal g y ^ 2 := by
  obtain ⟨P, d, hP, hd⟩ := exists_ricci_frame hg hy
  have h1 := trace_pow_inv_mul hP hd 1
  rw [pow_one, ← scal_eq_trace hg hy] at h1
  simp only [pow_one] at h1
  have hK : ∀ p q, p ≠ q → 0 ≤ d p + d q - (∑ i, d i) / 2 := fun p q hpq => by
    have h := hsec (column P p) (column P q)
    rw [apply_curvature_column hg hy hP hd] at h
    simp [hpq] at h
    linarith
  obtain ⟨h0, h2⟩ := sum_sq_le_half_sq hK
  have hT : tensorInner g (ric g) (ric g) y = ∑ i, d i ^ 2 := by
    rw [HamiltonIvey.tensorInner_ric_eq_trace hg hy, trace_pow_inv_mul hP hd 2]
  refine ⟨h1 ▸ h0, by rw [hT, h1]; exact h2, ?_⟩
  rw [curvatureNormSq_eq hg hy, trace_pow_inv_mul hP hd 2, ← scal_eq_trace hg hy, h1]
  linarith

end ThreeDim

namespace Coord

/-- **The ODE bound of the scalar curvature.** Along a flow on `ℝ³` of non-negative sectional
curvature with `R` bounded above, and with a proper `ρ ≥ 0` of Laplacian bounded above, a bound
`R ≤ R₀` at time `0` gives `R ≤ R₀ / (1 - R₀ t)` while `R₀ t < 1`. -/
theorem IsFlowOn.scal_le_div {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
    {ρ : Space 3 → ℝ} {τ R₀ B C : ℝ} (hτ : 0 < τ) (hG : IsFlowOn G (Icc 0 τ) univ)
    (hsec : ∀ t ∈ Icc 0 τ, ∀ y u v : Space 3, 0 ≤ G t y (curvature (G t) y u v v) u)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρc : ∀ c, IsCompact {y | ρ y ≤ c})
    (hΔρ : ∀ t ∈ Icc 0 τ, ∀ y, lap (G t) ρ y ≤ C)
    (hbd : ∀ t ∈ Icc 0 τ, ∀ y, scal (G t) y ≤ B) (hR₀ : 0 ≤ R₀) (hR₀τ : R₀ * τ < 1)
    (h0 : ∀ y, scal (G 0) y ≤ R₀) {t : ℝ} (ht : t ∈ Icc 0 τ) (y : Space 3) :
    scal (G t) y ≤ R₀ / (1 - R₀ * t) := by
  set φ : ℝ → ℝ := fun s => R₀ / (1 - R₀ * s)
  have hden : ∀ s ≤ τ, 0 < 1 - R₀ * s := fun s hs => by
    linarith [mul_le_mul_of_nonneg_left hs hR₀]
  have hφle : ∀ s ≤ τ, φ s ≤ φ τ := fun s hs =>
    div_le_div_of_nonneg_left hR₀ (hden τ le_rfl) (by linarith [mul_le_mul_of_nonneg_left hs hR₀])
  have hφd : ∀ s ≤ τ, HasDerivAt φ (φ s ^ 2) s := fun s hs => by
    have h := (hasDerivAt_const s R₀).div (((hasDerivAt_id' s).const_mul R₀).const_sub 1)
      (hden s hs).ne'
    refine h.congr_deriv ?_
    simp only [φ, div_pow]
    ring
  have hI : (Icc (0 : ℝ) τ).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 hτ.le) (right_mem_Icc.2 hτ.le) hτ.ne
  have hF := hG.isMetricFamilyOn ordConnected_Icc hI
  have hRc := hF.contDiffOn_scal.continuousOn
  have hφc : ContinuousOn (fun p : ℝ × Space 3 => φ p.1) (Icc 0 τ ×ˢ univ) :=
    fun p hp => ((hφd p.1 hp.1.2).continuousAt.comp continuousAt_fst).continuousWithinAt
  have hS : ∀ s, ContDiff ℝ ∞ (scal (G s)) := fun s =>
    contDiffOn_univ.1 (contDiffOn_scal (hG.isMetricOn s))
  refine sub_nonpos.1 (nonpos_of_exhaustion
    (v := fun s z => scal (G s) z - φ s)
    (v' := fun s z => lap (G s) (scal (G s)) z + 2 * tensorInner (G s) (ric (G s)) (ric (G s)) z
      - φ s ^ 2)
    (B := B) (L := B + φ τ) (fun s _ => hG.isMetricOn s) hρ hρ0 hρc
    (fun s hs => hΔρ s (Ioc_subset_Icc_self hs)) (hRc.sub hφc)
    (fun s _ => (hS s).sub contDiff_const)
    (fun s hs z => ?_) (fun s hs z => ?_) (fun s hs z hpos => ?_) (fun z => ?_) ht y)
  · have hpos : 0 ≤ φ s := div_nonneg hR₀ (hden s hs.2).le
    linarith [hbd s hs z]
  · exact ((hG.hasDerivWithinAt_scal ordConnected_Icc hI (Ioc_subset_Icc_self hs)
      (mem_univ z)).mono (Icc_subset_Icc_right hs.2)).sub (hφd s hs.2).hasDerivWithinAt
  · have hs' := Ioc_subset_Icc_self hs
    obtain ⟨hR, hT, -⟩ := ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg
      (hG.isMetricOn s) (mem_univ z) (hsec s hs' z)
    have he : lap (G s) (fun z => scal (G s) z - φ s) z = lap (G s) (scal (G s)) z := by
      rw [show (fun z => scal (G s) z - φ s) = scal (G s) - fun _ => φ s from rfl,
        lap_sub isOpen_univ (hS s).contDiffOn contDiffOn_const (mem_univ z), lap_const, sub_zero]
    rw [he]
    have hle : scal (G s) z + φ s ≤ B + φ τ := add_le_add (hbd s hs' z) (hφle s hs.2)
    nlinarith [mul_le_mul_of_nonneg_right hle hpos.le]
  · simpa [φ] using h0 z

end Coord

end Riemannian
