/-
Link diagrams on a surface: moving a graph picture along the first coordinate.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPicture
import Canon.Lemmas.PlaneIsotopy.AxisScaling

/-!
# Moving a graph picture along the first coordinate

Let `θ` be an increasing diffeomorphism of the line which is the identity outside a range of the
first coordinate smaller than the one of a window, and let finitely many graphs over the window
lie strictly inside its range of heights.  The isotopy of the plane which moves the first
coordinate of a point towards its image under `θ`, by an amount which is `1` on a range of
heights containing all the graphs and `0` near the two ends of the window, carries the graph of
`f` to the graph of the function `g` with `g (θ x) = f x`, and each side of the one to the same
side of the other.  Hence a graph picture of a link diagram may be moved along the first
coordinate within its isotopy class.

## Main results

* `PlaneIsotopy.exists_isotopy_reparam`: the isotopy of the plane.
* `Skein.SurfaceDiagram.IsGraphPicture.exists_isotopic_of_reparam`: the graph picture moved by
  `θ`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace PlaneIsotopy

/-- An increasing map of the line which is the identity at the points of distance at least `r`
from `x₀` maps every closed interval of larger radius about `x₀` into itself. -/
theorem abs_apply_sub_le_of_deriv_pos {θ : ℝ → ℝ} (hθd : ∀ x, 0 < deriv θ x) {x₀ r r₁ : ℝ}
    (hr : r < r₁) (hθr : ∀ x, r ≤ |x - x₀| → θ x = x) {x : ℝ} (hx : |x - x₀| ≤ r₁) :
    |θ x - x₀| ≤ r₁ := by
  rcases le_or_gt r (|x - x₀|) with h | h
  · rwa [hθr x h]
  · have hmono : StrictMono θ := strictMono_of_deriv_pos hθd
    have hr0 : 0 ≤ r := (abs_nonneg _).trans h.le
    have h1 : θ (x₀ - r) = x₀ - r :=
      hθr _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr0])
    have h2 : θ (x₀ + r) = x₀ + r := hθr _ (by rw [add_sub_cancel_left, abs_of_nonneg hr0])
    obtain ⟨h3, h4⟩ := abs_lt.1 h
    have h5 := hmono (show x₀ - r < x by linarith)
    have h6 := hmono (show x < x₀ + r by linarith)
    rw [h1] at h5
    rw [h2] at h6
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A continuous map of the line which is the identity at the points of distance at least `r`
from `x₀` maps every closed interval of larger radius about `x₀` onto a set containing it. -/
theorem exists_abs_sub_le_apply_eq {θ : ℝ → ℝ} (hθ : Continuous θ) {x₀ r r₁ : ℝ} (hr : r < r₁)
    (hθr : ∀ x, r ≤ |x - x₀| → θ x = x) {x : ℝ} (hx : |x - x₀| ≤ r₁) :
    ∃ x', |x' - x₀| ≤ r₁ ∧ θ x' = x := by
  rcases le_or_gt r (|x - x₀|) with h | h
  · exact ⟨x, hx, hθr x h⟩
  · have hr0 : 0 ≤ r := (abs_nonneg _).trans h.le
    have h1 : θ (x₀ - r) = x₀ - r :=
      hθr _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr0])
    have h2 : θ (x₀ + r) = x₀ + r := hθr _ (by rw [add_sub_cancel_left, abs_of_nonneg hr0])
    obtain ⟨h3, h4⟩ := abs_lt.1 h
    have h5 : x ∈ Icc (θ (x₀ - r)) (θ (x₀ + r)) := by
      rw [h1, h2]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x', hx', e⟩ := intermediate_value_Icc (by linarith) hθ.continuousOn h5
    exact ⟨x', abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, e⟩

/-- **Moving graphs along the first coordinate by an isotopy of the plane.**  Let the graphs of
finitely many continuous functions `f i` over the range `|x - x₀| ≤ r₁` lie strictly inside the
range of heights `|y - y₀| < r₂`, let `θ` be an increasing diffeomorphism of the line which is
the identity at the points with `r ≤ |x - x₀|`, where `r < r₁`, and let `g i (θ x) = f i x`.
Then there is an isotopy of the plane, given as a diffeomorphism `G` of `ℝ × ℝ²` preserving the
time, the identity at time `0` and outside a compact subset `K` of the open window, which never
changes the second coordinate and whose time-one map moves the points of the graphs of the `f i`
over the window by `θ` and carries each side of the graph of `f i` in the window to the same
side of the graph of `g i`; the graphs of the `g i` over the window lie strictly inside its
range of heights as well. -/
theorem exists_isotopy_reparam {n : ℕ} {f g : Fin n → ℝ → ℝ} {x₀ y₀ r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hf : ∀ i, Continuous (f i)) (hfW : ∀ i x, |x - x₀| ≤ r₁ → |f i x - y₀| < r₂)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθd : ∀ x, 0 < deriv θ x) {r : ℝ} (hr : r < r₁)
    (hθr : ∀ x, r ≤ |x - x₀| → θ x = x) (hgf : ∀ i x, g i (θ x) = f i x) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
        (ℝ × EuclideanSpace ℝ (Fin 2))),
      IsCompact K ∧ K ⊆ {z | |z 0 - x₀| < r₁ ∧ |z 1 - y₀| < r₂} ∧
      (∀ q, (G q).1 = q.1) ∧ (∀ z, G (0, z) = (0, z)) ∧ (∀ t, ∀ z ∉ K, G (t, z) = (t, z)) ∧
      (∀ i x, |x - x₀| ≤ r₁ → |g i x - y₀| < r₂) ∧ (∀ z, (G (1, z)).2 1 = z 1) ∧
      (∀ z, |z 0 - x₀| ≤ r₁ → ∀ i, z 1 = f i (z 0) → (G (1, z)).2 0 = θ (z 0)) ∧
      ∀ z, |z 0 - x₀| ≤ r₁ → |z 1 - y₀| ≤ r₂ → ∀ i,
        SignType.sign ((G (1, z)).2 1 - g i ((G (1, z)).2 0)) =
          SignType.sign (z 1 - f i (z 0)) := by
  -- a range of heights, smaller than the one of the window, containing the graphs
  obtain ⟨w, hw, hfw⟩ : ∃ w > 0, ∀ i x, |x - x₀| ≤ r₁ → |f i x - y₀| ≤ r₂ - w := by
    have h1 : ∀ i, ∃ ε > 0, ∀ x ∈ Icc (x₀ - r₁) (x₀ + r₁), ε ≤ r₂ - |f i x - y₀| := fun i =>
      GraphField.exists_pos_le_of_isCompact isCompact_Icc (a := fun x => r₂ - |f i x - y₀|)
        (continuous_const.sub ((hf i).sub continuous_const).abs).continuousOn
        (fun x hx => sub_pos.2 (hfW i x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    choose ε hε hεle using h1
    obtain ⟨w, hw, hle⟩ := GraphField.exists_pos_le_of_finite hε
    refine ⟨w, hw, fun i x hx => ?_⟩
    have h2 := hεle i x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
    linarith [hle i]
  set rIn : ℝ := max (r₂ - w) (r₂ / 2) with hrIn
  have hrIn0 : 0 < rIn := lt_of_lt_of_le (half_pos hr₂) (le_max_right _ _)
  have hrIn1 : r₂ - w ≤ rIn := le_max_left _ _
  have hrIn2 : rIn < r₂ := max_lt (by linarith) (by linarith)
  set rOut : ℝ := (rIn + r₂) / 2 with hrOut
  have hrOut1 : rIn < rOut := by
    rw [hrOut]
    linarith
  have hrOut2 : rOut < r₂ := by
    rw [hrOut]
    linarith
  -- the bump function of the height
  let b : ContDiffBump y₀ := ⟨rIn, rOut, hrIn0, hrOut1⟩
  set lam : ℝ → ℝ := fun y => b y with hlamdef
  have hlamc : ContDiff ℝ ∞ lam := b.contDiff
  have hlam : ∀ y, 0 ≤ lam y ∧ lam y ≤ 1 := fun y => ⟨b.nonneg, b.le_one⟩
  have hlam1 : ∀ y : ℝ, |y - y₀| ≤ rIn → lam y = 1 := fun y hy =>
    b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hy)
  have hlam0 : ∀ y : ℝ, rOut ≤ |y - y₀| → lam y = 0 := fun y hy =>
    b.zero_of_le_dist (by rw [Real.dist_eq]; exact hy)
  have hθW : ∀ x, |x - x₀| ≤ r₁ → |θ x - x₀| ≤ r₁ := fun x hx =>
    abs_apply_sub_le_of_deriv_pos hθd hr hθr hx
  have hgw : ∀ i x, |x - x₀| ≤ r₁ → |g i x - y₀| ≤ r₂ - w := by
    intro i x hx
    obtain ⟨x', hx', e⟩ := exists_abs_sub_le_apply_eq hθ.continuous hr hθr hx
    rw [← e, hgf]
    exact hfw i x' hx'
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hΨρ : ∀ x, |x₀| + r ≤ |x| → θ x = x := fun x hx =>
    hθr x (by linarith [abs_sub_abs_le_abs_sub x x₀])
  obtain ⟨G, hG⟩ := exists_isotopy_of_bijective (h := axisShear θ lam 0 1)
    (contDiff_axisShear hθ hlamc 0 1) (bijective_axisShear h01 hθ hθd hΨρ hlam)
    (exists_hasFDerivAt_axisShear h01 hθ hθd hlamc hlam)
  have hG0 : ∀ z, (G (1, z)).2 0 = z 0 + lam (z 1) * (θ (z 0) - z 0) := by
    intro z
    rw [hG]
    show axisShear θ lam 0 1 1 z 0 = _
    rw [axisShear_apply_self, Real.smoothTransition.one, one_mul]
  have hG1 : ∀ z, (G (1, z)).2 1 = z 1 := by
    intro z
    rw [hG]
    exact axisShear_apply_of_ne θ lam 1 (by decide) 1 z
  refine ⟨(fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Icc (x₀ - r) (x₀ + r) ×ˢ Icc (y₀ - rOut) (y₀ + rOut)), G, ?_, ?_, ?_, ?_, ?_, ?_, hG1,
    ?_, ?_⟩
  · exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have e0 : (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) 0 = q.1 := by simp
    have e1 : (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) 1 = q.2 := by simp
    refine ⟨?_, ?_⟩
    · rw [e0]
      exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩) hr
    · rw [e1]
      exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩) hrOut2
  · rintro ⟨t, z⟩
    rw [hG]
  · intro z
    rw [hG]
    simp [axisShear]
  · intro t z hz
    rw [hG]
    have h : Real.smoothTransition t * lam (z 1) * (θ (z 0) - z 0) = 0 := by
      rcases le_or_gt rOut (|z 1 - y₀|) with h1 | h1
      · rw [hlam0 _ h1, mul_zero, zero_mul]
      · have h2 : r ≤ |z 0 - x₀| := by
          by_contra h2
          rw [not_le] at h2
          refine hz ⟨(z 0, z 1), ⟨?_, ?_⟩, (eq_mk_apply z).symm⟩
          · exact ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
          · exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
        rw [hθr _ h2, sub_self, mul_zero]
    simp [axisShear, h]
  · exact fun i x hx => lt_of_le_of_lt (hgw i x hx) (by linarith)
  · intro z hz i hzi
    rw [hG0, hlam1 (z 1) (by rw [hzi]; exact (hfw i _ hz).trans hrIn1)]
    ring
  · intro z hz0 _ i
    rw [hG1]
    rcases le_or_gt (|z 1 - y₀|) rIn with h | h
    · rw [hG0, hlam1 _ h, one_mul, add_sub_cancel, hgf]
    · have hc := hlam (z 1)
      have hw0 : |(G (1, z)).2 0 - x₀| ≤ r₁ := by
        rw [hG0]
        obtain ⟨a1, a2⟩ := abs_le.1 hz0
        obtain ⟨b1, b2⟩ := abs_le.1 (hθW _ hz0)
        refine abs_le.2 ⟨?_, ?_⟩
        · nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (by linarith : (0 : ℝ) ≤ z 0 - x₀ + r₁),
            mul_nonneg hc.1 (by linarith : (0 : ℝ) ≤ θ (z 0) - x₀ + r₁)]
        · nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (by linarith : (0 : ℝ) ≤ r₁ - (z 0 - x₀)),
            mul_nonneg hc.1 (by linarith : (0 : ℝ) ≤ r₁ - (θ (z 0) - x₀))]
      have hg1 := abs_le.1 ((hgw i _ hw0).trans hrIn1)
      have hf1 := abs_le.1 ((hfw i _ hz0).trans hrIn1)
      rcases lt_abs.1 h with h' | h'
      · rw [sign_pos (by linarith), sign_pos (by linarith)]
      · rw [sign_neg (by linarith), sign_neg (by linarith)]

end PlaneIsotopy

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {z₀ : EuclideanSpace ℝ (Fin 2)}
  {r₁ r₂ : ℝ}

/-- **Moving a graph picture along the first coordinate.**  Let `D` be a graph picture of the
graphs `f i` in a window of a smooth chart and `θ` an increasing diffeomorphism of the line
which is the identity outside a smaller range of the first coordinate.  Then there is a link
diagram isotopic to `D` which is the graph picture of the graphs moved by `θ`: of functions
`g i` with `g i (θ x) = f i x`, with signs `δ'` which at the image `θ x` of the abscissa of a
common point of two graphs are the signs `δ` at `x`; it agrees with `D` outside the open
window. -/
theorem IsGraphPicture.exists_isotopic_of_reparam [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθd : ∀ x, 0 < deriv θ x) {r : ℝ} (hr : r < r₁)
    (hθr : ∀ x, r ≤ |x - z₀ 0| → θ x = x) (hgf : ∀ i x, g i (θ x) = f i x)
    (hδ : ∀ i j, i < j → ∀ x, |x - z₀ 0| ≤ r₁ → f i x = f j x → δ' i j (θ x) = δ i j x) :
    ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧ IsGraphPicture e z₀ r₁ r₂ g δ' D' ∧
      AgreeOff e z₀ r₁ r₂ D D' := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · -- `θ` is the identity: nothing moves
    have hθid : ∀ x, θ x = x := fun x => hθr x (hr0.le.trans (abs_nonneg _))
    have hfg : f = g := by
      funext i x
      rw [← hgf i x, hθid]
    subst hfg
    refine ⟨D, IsotopicB.refl D, ⟨hg, hD.abs_sub_lt, hD.mem_iff, fun i j hij x hx hfx => ?_⟩,
      AgreeOff.refl D⟩
    rw [hD.mark_eq i j hij x hx hfx, ← hδ i j hij x hx.le hfx, hθid]
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · -- no graphs: nothing to move
    have hfg : f = g := funext fun i => isEmptyElim i
    have hδδ : δ = δ' := funext fun i => isEmptyElim i
    subst hfg hδδ
    exact ⟨D, IsotopicB.refl D, hD, AgreeOff.refl D⟩
  have hr₂ : 0 < r₂ := lt_of_le_of_lt (abs_nonneg _)
    (hD.abs_sub_lt i₀ (z₀ 0) (by rw [sub_self, abs_zero]; linarith))
  obtain ⟨K, G, hK, hKW, hG1, hG0, hGK, hgW, -, hGθ, hsign⟩ :=
    PlaneIsotopy.exists_isotopy_reparam hr₂ (fun i => (hD.contDiff i).continuous) hD.abs_sub_lt
      hθ hθd hr hθr hgf
  refine hD.exists_isotopic_of_isotopy hB he hW hg hgW hK hKW G hG1 hG0 hGK hsign
    fun z hz0 _ i j hij hi hj => ?_
  rw [hGθ z hz0 i hi]
  exact hδ i j hij (z 0) hz0 (hi.symm.trans hj)

end SurfaceDiagram

end Skein
