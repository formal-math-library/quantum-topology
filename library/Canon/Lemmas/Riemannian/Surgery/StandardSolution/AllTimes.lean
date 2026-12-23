/-
Canonical neighbourhoods of non-collapsed standard solutions at all times.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LongFlowCanonical
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Rescaled
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.UniformBound
import Canon.Lemmas.Riemannian.Warped
import Canon.Manifold.Orientation

/-!
# Canonical neighbourhoods of standard solutions at all times

Seen from a time `t` with large curvature a non-collapsed standard solution is a flow of nonnegative
curvature with a long past, as the curvature is bounded for a definite time. So large curvature
gives canonical neighbourhoods, with the two derivative bounds. These bound the curvature up to
each `θ < 1`: at bounded distance from a point of bounded curvature the volume bounds it. As the
curvature blows up everywhere at the time one, large curvature and a time bounded away from one
exhaust all cases. All constants are the same for all the solutions.

* `Riemannian.IsStandardSolution.exists_isCanonicalAt_of_le_scal`: large curvature.
* `Riemannian.IsStandardSolution.exists_derivSq_zero_le_of_noncollapsed`: the bound up to `θ < 1`.
* `Riemannian.IsStandardSolution.exists_forall_time_isCanonicalAt`: all times.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.IsStandardSolution

open Coord
open KappaSolutions (IsNoncollapsedPast)
open Surgery (IsCanonicalAt)

/-- The balls of radius at most `ρ` with `|Rm| ≤ r⁻²` in the slices have volume at least `κ r³`. -/
def IsNoncollapsedBelow (κ ρ : ℝ) (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ) :
    Prop :=
  ∀ t ∈ Ico 0 T, ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G t x) →
    ∀ x r, 0 < r → r ≤ ρ → (∀ z ∈ ball g x r, curvatureNorm g z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure g (ball g x r)

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T κ ρ θ ε : ℝ}

/-- **The past of a slice.** Seen from a time `t` a standard solution is a flow with a past of
length `t`. -/
theorem exists_isNoncollapsedPast (h : IsStandardSolution G T)
    (hnc : IsNoncollapsedBelow κ ρ G T) {t : ℝ} (ht0 : 0 < t) (ht : t < T) :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x),
      IsNoncollapsedPast κ ρ t g ∧ ∀ x, (g 0).inner x = G t x := by
  obtain ⟨g, hflow, hslice, hharn⟩ := h.exists_rescaled ht0 ht one_pos
  simp only [one_mul, div_one] at hflow hslice hharn
  have hin : ∀ s ∈ Icc (-t) 0, ∀ x, (g s).inner x = G (t + s) x := fun s hs x => by
    obtain ⟨-, -, g₀, hg₀, he, -⟩ := hslice s hs
    rw [he, ← hg₀ x]
    ext v w
    rw [scaleMetric_inner one_pos, one_mul]
  have h0 : (0 : ℝ) ∈ Icc (-t) 0 := ⟨by linarith, le_rfl⟩
  refine ⟨g, ⟨hflow, (hslice 0 h0).1, fun s hs => (hslice s hs).2.1, hharn, ?_, ?_⟩,
    fun x => by simpa using hin 0 h0 x⟩
  · obtain ⟨K, hK⟩ := h.bounded t ht 0
    obtain ⟨-, -, g₀, hg₀, -, hR⟩ := hslice 0 h0
    refine ⟨√(81 * K), fun y => ?_⟩
    rw [hR, add_zero]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine (sq_scal_le_derivSq_zero (h.isFlowOn.isMetricOn t) (mem_univ y)).trans ?_
    push_cast
    linarith [hK t (right_mem_Icc.2 ht0.le) y]
  · exact fun s hs => hnc (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (g s) (hin s hs)

/-- **Large curvature gives canonical neighbourhoods**, with one constant. -/
theorem exists_isCanonicalAt_of_le_scal (hκ : 0 < κ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ C Q₁ : ℝ, 1 ≤ C ∧ 0 < Q₁ ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → IsNoncollapsedBelow κ ρ G T → ∀ t ∈ Ico 0 T,
      ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G t x) →
      ∀ x, Q₁ ≤ scal (G t) x → IsCanonicalAt g ε C x := by
  obtain ⟨B, t₀, hB, ht₀, hearly⟩ := exists_pos_scal_le_of_le
  obtain ⟨C, L, hC, hL, hcan⟩ :=
    KappaSolutions.exists_isCanonicalAt_of_past.{0} hκ hε
  refine ⟨C, max (B + 1) (max (L / t₀) (L / ρ ^ 2)), hC, lt_max_of_lt_left (by linarith),
    fun G T h hnc t ht g hg x hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hxB, hxt, hxρ⟩ := hx
  have htt : t₀ < t := lt_of_not_ge fun hle => by linarith [hearly G T h t ht hle x]
  obtain ⟨g', hpast, hg'⟩ := h.exists_isNoncollapsedPast hnc (ht₀.trans htt) ht.2
  obtain rfl : g = g' 0 := ContMDiffRiemannianMetric.ext_inner fun y v w => by rw [hg, hg']
  have hR := (global_scal_eq_and_derivSq_eq hg x).1
  refine hcan (Space 3) g' ρ t
    ⟨Manifold.Orientation.ofModel (𝓡 3) (Module.finBasis ℝ (Space 3)).orientation⟩
    hρ hpast x ?_ ?_
  · rw [hR]
    exact ((div_le_iff₀ ht₀).1 hxt).trans
      (mul_le_mul_of_nonneg_left htt.le (by linarith))
  · rw [hR]
    exact (div_le_iff₀ (pow_pos hρ 2)).1 hxρ

/-- **The derivative bounds where the curvature is large**, with one constant. -/
theorem exists_derivative_bounds_of_le_scal (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ C Q₁ : ℝ, 1 ≤ C ∧ 0 < Q₁ ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → IsNoncollapsedBelow κ ρ G T → ∀ t ∈ Ico 0 T, ∀ x,
      Q₁ ≤ scal (G t) x →
        gradInner (G t) (scal (G t)) (scal (G t)) x ≤ C * scal (G t) x ^ 3 ∧
        |lap (G t) (scal (G t)) x + 2 * tensorInner (G t) (ric (G t)) (ric (G t)) x| ≤
          C * scal (G t) x ^ 2 := by
  obtain ⟨C, Q₁, hC, hQ₁, hcan⟩ :=
    exists_isCanonicalAt_of_le_scal hκ hρ one_pos
  refine ⟨C, Q₁, hC, hQ₁, fun G T h hnc t ht x hx => ?_⟩
  obtain ⟨g, hg⟩ := exists_metric_inner_eq (h.isFlowOn.isMetricOn t)
  obtain ⟨-, hgrad, htime⟩ := hcan G T h hnc t ht g hg x hx
  obtain ⟨h1, h2⟩ := Global.chartG_eq_of_inner hg x
  have hR : Global.scal g = scal (G t) := funext fun z => (global_scal_eq_and_derivSq_eq hg z).1
  rw [Global.gradInner, h1, h2, chartAt_self_eq, hR] at hgrad
  rw [Global.lap, Global.ricNormSq, h1, h2, chartAt_self_eq, hR] at htime
  exact ⟨hgrad, htime⟩

/-- **The uniform bound of the curvature up to `θ < 1`.** -/
theorem exists_derivSq_zero_le_of_noncollapsed (hκ : 0 < κ) (hρ : 0 < ρ) (hθ : θ < 1) :
    ∃ K, ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → IsNoncollapsedBelow κ ρ G T →
      ∀ t ∈ Ico 0 T, t ≤ θ → ∀ y, derivSq (G t) 0 y ≤ K := by
  obtain ⟨C, Q₁, hC, hQ₁, hbd⟩ := exists_derivative_bounds_of_le_scal hκ hρ
  obtain ⟨K, hK⟩ := exists_scal_le_of_noncollapsed (Q₀ := Q₁) hκ hρ
    (show (0 : ℝ) < C by linarith) hθ
  refine ⟨K ^ 2, fun G T h hnc t ht htθ y => ?_⟩
  obtain ⟨h0, h1⟩ := h.derivSq_zero_le_sq_scal ht y
  refine h1.trans (pow_le_pow_left₀ h0 (hK G T h hnc
    (fun s hs z hz => (hbd G T h hnc s hs z hz.le).1) (fun s hs z hz d hd => ?_) t ht htθ y) 2)
  have hder := (h.isFlowOn.hasDerivWithinAt_scal ordConnected_Ico h.nontrivial_Ico
    (Ioo_subset_Ico_self hs) (mem_univ z)).hasDerivAt (Ico_mem_nhds hs.1 hs.2)
  rw [hd.unique hder]
  exact (hbd G T h hnc s (Ioo_subset_Ico_self hs) z hz.le).2

/-- **Canonical neighbourhoods up to `θ < 1`**, with one constant. -/
theorem exists_isCanonicalAt_of_le_time (hκ : 0 < κ) (hρ : 0 < ρ) (hε : 0 < ε) (hθ0 : 0 < θ)
    (hθ : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → IsNoncollapsedBelow κ ρ G T → ∀ t ∈ Ico 0 T, t ≤ θ →
      ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G t x) →
      ∀ x, IsCanonicalAt g ε C x := by
  obtain ⟨K, hK⟩ := exists_derivSq_zero_le_of_noncollapsed hκ hρ hθ
  obtain ⟨C, hC, hall⟩ := exists_forall_isCanonicalAt (K := K) hθ0 hθ hε
  exact ⟨C, hC, fun G T h hnc t ht htθ => hall G T h t ht htθ
    fun s hs => hK G T h hnc s ⟨hs.1, hs.2.trans_lt ht.2⟩ (hs.2.trans htθ)⟩

/-- **Canonical neighbourhoods at all times**, with one constant: later than some `θ < 1` the
curvature is large everywhere. -/
theorem exists_forall_time_isCanonicalAt (hκ : 0 < κ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → IsNoncollapsedBelow κ ρ G T → ∀ t ∈ Ico 0 T,
      ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G t x) →
      ∀ x, IsCanonicalAt g ε C x := by
  obtain ⟨C₁, Q₁, hC₁, hQ₁, hbig⟩ :=
    exists_isCanonicalAt_of_le_scal hκ hρ hε
  obtain ⟨C₂, Q₂, hC₂, hQ₂, hbd⟩ := exists_derivative_bounds_of_le_scal hκ hρ
  obtain ⟨c, hc, hlow⟩ := exists_div_le_max_scal (C := C₂) hκ hρ
    (lt_max_of_lt_left hQ₁ : 0 < max Q₁ Q₂)
  obtain ⟨c₀, hc₀, hcap⟩ := StandardCap.exists_pos_le_scal_capCoord (n := 3) le_rfl
  set θ := max (1 / 2) (1 - c / max Q₁ Q₂)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (sub_lt_self 1 (div_pos hc (lt_max_of_lt_left hQ₁)))⟩
  obtain ⟨C₃, hC₃, hearly⟩ :=
    exists_isCanonicalAt_of_le_time hκ hρ hε hθ.1 hθ.2
  refine ⟨max C₁ C₃, hC₁.trans (le_max_left _ _), fun G T h hnc t ht g hg x => ?_⟩
  have hpos : 0 < Global.scal g x := by
    rw [(global_scal_eq_and_derivSq_eq hg x).1]
    exact hc₀.trans_le (h.le_scal hcap ht x)
  rcases le_or_gt t θ with hle | hlt
  · exact (hearly G T h hnc t ht hle g hg x).mono hpos le_rfl (le_max_right _ _)
  refine (hbig G T h hnc t ht g hg x (le_of_not_gt fun hlt' => ?_)).mono hpos le_rfl
    (le_max_left _ _)
  have h1 := hlow G T h hnc (fun s hs y hy =>
    (hbd G T h hnc s hs y (((le_max_right _ _).trans hy.le))).1) t ht x
  rw [max_eq_right (hlt'.le.trans (le_max_left _ _)),
    div_le_iff₀ (by linarith [ht.2.trans_le h.le_one])] at h1
  have h2 : c / max Q₁ Q₂ ≤ 1 - t := (div_le_iff₀' (lt_max_of_lt_left hQ₁)).2 h1
  linarith [le_max_right (1 / 2) (1 - c / max Q₁ Q₂)]

end Riemannian.IsStandardSolution
