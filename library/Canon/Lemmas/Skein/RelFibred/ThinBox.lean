/-
Fold boxes: the local picture of the shadow of a rectangle of a regular relative band germ along
its centre line.
-/
import Canon.Lemmas.Analysis.FoldBox
import Canon.Lemmas.Skein.Fibred.ThickeningFamily
import Canon.Lemmas.Skein.RelFibred.Curves

/-!
# Fold boxes

Let `a` be a rectangle of a relative band germ whose system of centre lines is regular, and let
`P = e ∘ p ∘ a` be its shadow read in the base chart of a fibre chart.  Along the centre line of
the rectangle the shadow `P` is an immersion except at the vertical points of the rectangle,
where its Jacobian determinant has a simple zero: there `P` folds the rectangle over its centre
line.  A *fold box* is a square of the plane of parameters, centred on the axis, on which the
local picture of `Skein.exists_fold_box` holds; the thin closed band drawn in the rectangle
(`Skein.RelFibred.thinGerm`) is studied box by box.

## Main definitions

* `Skein.RelFibred.IsFoldBox`: a fold box of a rectangle in a fibre chart.

## Main results

* `Skein.RelFibred.IsFoldBox.mono`: the smaller squares inside a fold box are fold boxes.
* `Skein.RelFibred.twistDet_eq_paramJac`: the twist function of a germ is the Jacobian
  determinant of its shadow along the axis.
* `Skein.RelFibred.IsRelBandGerm.exists_isFoldBox`: every point of the centre line of a rectangle
  of a regular relative band germ, its two ends apart, is the centre of a fold box.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The square of size `r` about the point `(σ₁, 0)` of the plane of parameters is a **fold box**
of the rectangle `a` in the fibre chart `ψ` over `e`, with the bound `K`: on the square the
rectangle lies in the image of the chart and its shadow `P = e ∘ p ∘ a` is twice continuously
differentiable; a point of the axis and a point at a height `h > 0` of the square with the same
shadow have independent images of the velocities `(1, 0)` and `(x, c)`, if `x ≠ 0` and
`|c| ≤ K h |x|`; two points of the square with the same shadow whose heights differ by at most
`r` times the difference of their first coordinates are equal; and the derivative of `P` kills
no vector `(x, c)` with `x ≠ 0`, `|c| ≤ r |x|`, and neither does the derivative of the Jacobian
determinant of `P` at its zeros. -/
def IsFoldBox (p : W → F) (a : ℝ × ℝ → W)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → W) (K σ₁ r : ℝ) : Prop :=
  (∀ q : ℝ × ℝ, |q.1 - σ₁| < r → |q.2| < r →
    a q ∈ range ψ ∧ ContDiffAt ℝ 2 (fun q => e (p (a q))) q) ∧
  (∀ σ σ' h x c : ℝ, |σ - σ₁| < r → |σ' - σ₁| < r → 0 < h → h < r → x ≠ 0 →
    |c| ≤ K * h * |x| → p (a (σ, 0)) = p (a (σ', h)) →
    planeDet (fderiv ℝ (fun q => e (p (a q))) (σ, 0) (1, 0))
      (fderiv ℝ (fun q => e (p (a q))) (σ', h) (x, c)) ≠ 0) ∧
  (∀ q q' : ℝ × ℝ, |q.1 - σ₁| < r → |q.2| < r → |q'.1 - σ₁| < r → |q'.2| < r →
    |q.2 - q'.2| ≤ r * |q.1 - q'.1| → p (a q) = p (a q') → q = q') ∧
  ∀ q : ℝ × ℝ, |q.1 - σ₁| < r → |q.2| < r → ∀ x c : ℝ, x ≠ 0 → |c| ≤ r * |x| →
    fderiv ℝ (fun q => e (p (a q))) q (x, c) ≠ 0 ∧
      (paramJac (fun q => e (p (a q))) q = 0 →
        fderiv ℝ (paramJac fun q => e (p (a q))) q (x, c) ≠ 0)

variable {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ₀ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [TopologicalSpace W] [IsManifold I ∞ W] [ChartedSpace H W]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A fold box contains the fold boxes of smaller size about the points near its centre. -/
theorem IsFoldBox.mono {a : ℝ × ℝ → W} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → W} {K σ₁ r σ₂ r' : ℝ} (h : IsFoldBox p a e ψ K σ₁ r)
    (hle : |σ₂ - σ₁| + r' ≤ r) : IsFoldBox p a e ψ K σ₂ r' := by
  have hr : r' ≤ r := by linarith [abs_nonneg (σ₂ - σ₁)]
  have hx : ∀ x : ℝ, |x - σ₂| < r' → |x - σ₁| < r := fun x hx => by
    calc |x - σ₁| = |(x - σ₂) + (σ₂ - σ₁)| := by ring_nf
      _ ≤ |x - σ₂| + |σ₂ - σ₁| := abs_add_le _ _
      _ < r := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun q hq1 hq2 => h1 q (hx _ hq1) (hq2.trans_le hr),
    fun σ σ' h x c hσ hσ' hh hhr hx0 hc heq =>
      h2 σ σ' h x c (hx _ hσ) (hx _ hσ') hh (hhr.trans_le hr) hx0 hc heq,
    fun q q' hq1 hq2 hq1' hq2' hflat heq =>
      h3 q q' (hx _ hq1) (hq2.trans_le hr) (hx _ hq1') (hq2'.trans_le hr)
        (hflat.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))) heq,
    fun q hq1 hq2 x c hx0 hc =>
      h4 q (hx _ hq1) (hq2.trans_le hr) x c hx0
        (hc.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _)))⟩

omit [TopologicalSpace W] [IsManifold I ∞ W] [ChartedSpace H W]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Where the shadow `P = e ∘ p ∘ g x` of a germ of a system is differentiable at the point
`(σ, 0)` of the axis, the twist function of the germ is the Jacobian determinant of `P`. -/
theorem twistDet_eq_paramJac {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    (g : Fin N → ℝ × ℝ → W) (x : Fin N) {σ : ℝ}
    (hd : DifferentiableAt ℝ (fun q => e (p (g x q))) (σ, 0)) :
    twistDet p e g x σ = paramJac (fun q => e (p (g x q))) (σ, 0) := by
  have hγ : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) σ :=
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ 0)
  have hγ' : HasDerivAt (fun r : ℝ => (σ, r)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) σ).prodMk (hasDerivAt_id (0 : ℝ))
  have h1 := hd.hasFDerivAt.comp_hasDerivAt σ hγ
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ'
  rw [twistDet, paramJac, ← h1.deriv, ← h2.deriv]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Fold boxes along the centre lines of a regular relative band germ.**  Every point of the
centre line of a rectangle of a relative band germ with regular shadows, the two ends of the
centre line apart, is the centre of a fold box of the rectangle in some fibre chart, for every
bound `K`. -/
theorem IsRelBandGerm.exists_isFoldBox (hba : IsRelBandGerm I s χ δ₀ b a)
    (hp : IsSmoothlyFibred o p) (hreg : IsRegularGermOn o p (relGerm b a) (relPer n m))
    (j : Fin m) {σ₁ : ℝ} (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (K : ℝ) :
    ∃ e ψ, IsFibreChart o p e ψ ∧ ∃ r : ℝ, 0 < r ∧ IsFoldBox p (a j) e ψ K σ₁ r := by
  have hint := hba.isInteriorPoint j σ₁ hσ₁
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ hint
  refine ⟨e, ψ, hψ, ?_⟩
  have hx₀ : a j (σ₁, 0) ∈ range ψ := hψ.mem_range _ hint hsrc
  -- the rectangle is smooth on the open square, and near the point it lies in the chart
  have hsq : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∈ 𝓝 ((σ₁, 0) : ℝ × ℝ) :=
    prod_mem_nhds (Ioo_mem_nhds hσ₁.1 hσ₁.2) (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hsm : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) q :=
    fun q hq => (hba.contMDiffOn j).contMDiffAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hU : ∀ᶠ q in 𝓝 ((σ₁, 0) : ℝ × ℝ),
      q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ a j q ∈ range ψ :=
    (Filter.eventually_of_mem hsq fun q hq => hq).and
      ((hsm _ (mem_of_mem_nhds hsq)).continuousAt.preimage_mem_nhds
        (hψ.isOpen_range.mem_nhds hx₀))
  have hPq : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, a j q ∈ range ψ →
      ContDiffAt ℝ 2 (fun q => e (p (a j q))) q := by
    rintro q hq ⟨z, hz⟩
    refine (hψ.contDiffAt_chart_proj_comp (hsm q hq) (hz ▸ hψ.isInteriorPoint z) ?_).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    rw [← hz, hψ.proj]
    exact e.map_target (by rw [hψ.target_eq]; exact mem_univ _)
  obtain ⟨ρ₀, hρ₀, h₀⟩ := Metric.eventually_nhds_iff.1 hU
  have hP : ContDiffAt ℝ 2 (fun q => e (p (a j q))) (σ₁, 0) := hPq _ (mem_of_mem_nhds hsq) hx₀
  -- the centre line is immersed in the shadow and its vertical points are simple
  have hmem : σ₁ ∈ window (relPer n m) (Fin.natAdd n j) := by
    rw [window, relPer_natAdd]
    exact ⟨hσ₁.1.le, hσ₁.2.le⟩
  have hsrc' : p (relGerm b a (Fin.natAdd n j) (σ₁, 0)) ∈ e.source := by rwa [relGerm_natAdd]
  have hγ : ∀ σ : ℝ, HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) σ := fun σ =>
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ 0)
  have hax : HasDerivAt (fun r : ℝ => e (p (a j (r, 0))))
      (fderiv ℝ (fun q => e (p (a j q))) (σ₁, 0) (1, 0)) σ₁ := by
    have h := (hP.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt σ₁ (hγ σ₁)
    exact h
  have hv : fderiv ℝ (fun q => e (p (a j q))) (σ₁, 0) (1, 0) ≠ 0 := by
    have h := hreg.1.1 e ψ hψ (Fin.natAdd n j) σ₁ hmem (mem_univ _) hsrc'
    simp only [relGerm_natAdd] at h
    rwa [hax.deriv] at h
  have hT : paramJac (fun q => e (p (a j q))) (σ₁, 0) = 0 →
      fderiv ℝ (paramJac fun q => e (p (a j q))) (σ₁, 0) (1, 0) ≠ 0 := by
    intro h0
    have heq : twistDet p e (relGerm b a) (Fin.natAdd n j) =ᶠ[𝓝 σ₁]
        fun σ => paramJac (fun q => e (p (a j q))) (σ, 0) := by
      have hc : ContinuousAt (fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) σ₁ := by fun_prop
      filter_upwards [hc.eventually (hP.eventually (by norm_num))] with σ hσ
      have hd : DifferentiableAt ℝ (fun q => e (p (relGerm b a (Fin.natAdd n j) q))) (σ, 0) := by
        rw [relGerm_natAdd]
        exact hσ.differentiableAt (by norm_num)
      rw [twistDet_eq_paramJac _ _ hd, relGerm_natAdd]
    have h := hreg.2 e ψ hψ (Fin.natAdd n j) σ₁ hmem hsrc' (by rw [heq.self_of_nhds]; exact h0)
    rw [heq.deriv_eq] at h
    have hJ : HasDerivAt (fun σ => paramJac (fun q => e (p (a j q))) (σ, 0))
        (fderiv ℝ (paramJac fun q => e (p (a j q))) (σ₁, 0) (1, 0)) σ₁ := by
      have h := ((contDiffAt_paramJac hP).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt σ₁ (hγ σ₁)
      exact h
    rwa [hJ.deriv] at h
  obtain ⟨ρ, hρ, κ, hκ, -, f2, f3, f4⟩ := exists_fold_box hP hv hT K
  have hle : min (min ρ κ) ρ₀ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hle' : min (min ρ κ) ρ₀ ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min (min ρ κ) ρ₀, by positivity, fun q hq1 hq2 => ?_,
    fun σ σ' h x c hσ hσ' hh hhr hx hc heq => ?_,
    fun q q' hq1 hq2 hq1' hq2' hflat heq => ?_, fun q hq1 hq2 x c hx hc => ?_⟩
  · have hq := h₀ (dist_prod_zero_lt_iff.2
      ⟨hq1.trans_le (min_le_right _ _), hq2.trans_le (min_le_right _ _)⟩)
    exact ⟨hq.2, hPq q hq.1 hq.2⟩
  · exact f2 σ σ' h x c (hσ.trans_le hle) (hσ'.trans_le hle) hh (hhr.trans_le hle) hx hc
      (congrArg e heq)
  · exact f3 q q' (hq1.trans_le hle) (hq2.trans_le hle) (hq1'.trans_le hle) (hq2'.trans_le hle)
      (hflat.trans (mul_le_mul_of_nonneg_right hle' (abs_nonneg _))) (congrArg e heq)
  · exact f4 q (hq1.trans_le hle) (hq2.trans_le hle) x c hx
      (hc.trans (mul_le_mul_of_nonneg_right hle' (abs_nonneg _)))

end Skein.RelFibred
