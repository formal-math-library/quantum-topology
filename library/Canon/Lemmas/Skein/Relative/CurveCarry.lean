/-
Isotopy extension for moving curves, and relative framed links carried along.
-/
import Canon.Lemmas.Skein.Relative.AmbientFix
import Canon.Lemmas.Skein.Relative.FlatChart
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.WideStrip.Basic
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Isotopy extension for curves

A smooth family of systems of curves in a Hausdorff three-manifold, which moves only compact
pieces on which the curves are embedded interior arcs, is induced by an ambient isotopy: there
is a compactly supported diffeotopy of the manifold which carries each point of each curve of
the time `0` to the point with the same parameter of the time `1`.  The isotopy fixes every
point of a given closed set which the moving pieces do not meet, so the boundary of the
manifold and the ends of the rectangles of a relative framed link can be kept fixed, and the
link is carried to a relative framed link isotopic to it.

The curves are `C u i : ℝ → M`, `i : Fin N`, used at the parameters of `[0, 1]`; a closed curve
is given with period `1`.  Outside the compact sets `S i` of parameters nothing moves and nothing
is asked of the curves but continuity.

## Main results

* `Skein.isotopyCarriesFixing_of_curves`: isotopy extension for curves.
* `Skein.Directed.IsRelLink.exists_diffeomorph_of_curves`: a relative framed link is carried along
  by the isotopy, to a relative framed link isotopic to it.
-/

open scoped Manifold ContDiff Topology

open Set Function

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **A band through an immersed curve.**  Let `γ` be a curve in a three-manifold which is smooth
on an open set `O` of parameters, and let `s₀ ∈ O` be a parameter at which `γ` is immersed, with
`γ s₀` an interior point.  Then there are a smooth map `β` of the plane and `r > 0` such that
`β (s, 0) = γ s` for `|s - s₀| < r`, these parameters lying in `O`, and the differential of `β`
at `(s₀, 0)` is injective. -/
theorem exists_contMDiff_band_of_curve [IsManifold I ∞ M] (hE : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {O : Set ℝ} (hO : IsOpen O) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ O) {s₀ : ℝ}
    (hs₀ : s₀ ∈ O) (hint : I.IsInteriorPoint (γ s₀))
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ) I γ s₀)) :
    ∃ (β : ℝ × ℝ → M) (r : ℝ), 0 < r ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧
      (∀ s, |s - s₀| < r → s ∈ O ∧ β (s, 0) = γ s) ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s₀, 0)) := by
  have hsrc : γ s₀ ∈ (extChartAt I (γ s₀)).source := mem_extChartAt_source (γ s₀)
  -- the curve in the chart
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℝ, U = O ∩ γ ⁻¹' (extChartAt I (γ s₀)).source := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hUdef]
    exact hγ.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source _)
  have hs₀U : s₀ ∈ U := by
    rw [hUdef]
    exact ⟨hs₀, hsrc⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → E, g = extChartAt I (γ s₀) ∘ γ := ⟨_, rfl⟩
  have hg : ContDiffOn ℝ ∞ g U := by
    rw [hgdef, hUdef, ← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I (γ s₀)) (chartAt H (γ s₀)).source :=
      contMDiffOn_extChartAt
    rw [extChartAt_source]
    exact h1.comp (hγ.mono inter_subset_left) fun x hx => hx.2
  have hgd : HasDerivAt g (deriv g s₀) s₀ :=
    ((hg.contDiffAt (hUo.mem_nhds hs₀U)).differentiableAt (by simp)).hasDerivAt
  -- the velocity in the chart does not vanish
  have hv₀ : deriv g s₀ ≠ 0 := by
    intro h0
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s₀ :=
      (hγ.contMDiffAt (hO.mem_nhds hs₀)).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (γ s₀)) (γ s₀) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hsrc)
    have hcomp := mfderiv_comp s₀ hcd hfd
    rw [mfderiv_eq_fderiv, ← hgdef] at hcomp
    have hinv := isInvertible_mfderiv_extChartAt (I := I) hsrc
    have hcinj : Injective (fderiv ℝ g s₀) := by
      rw [hcomp]
      exact hinv.injective.comp hinj
    have h1 : fderiv ℝ g s₀ (1 : ℝ) = fderiv ℝ g s₀ (0 : ℝ) := by
      rw [map_zero, fderiv_apply_one_eq_deriv, h0]
    exact one_ne_zero (hcinj h1)
  -- a direction off the velocity
  obtain ⟨e, he⟩ : ∃ e : E, e ∉ Submodule.span ℝ {deriv g s₀} := by
    by_contra hcon
    push Not at hcon
    have htop : Submodule.span ℝ {deriv g s₀} = ⊤ := Submodule.eq_top_iff'.2 hcon
    have h1 := finrank_span_singleton (K := ℝ) hv₀
    rw [htop, finrank_top, hE] at h1
    norm_num at h1
  -- a box of parameters around the origin which stays in the chart
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ × ℝ → E, Λ = fun q => g (s₀ + q.1) + q.2 • e := ⟨_, rfl⟩
  have hpre : IsOpen {q : ℝ × ℝ | s₀ + q.1 ∈ U} := hUo.preimage (by fun_prop)
  have hΛc : ContinuousOn Λ {q : ℝ × ℝ | s₀ + q.1 ∈ U} := by
    rw [hΛdef]
    exact (hg.continuousOn.comp (by fun_prop : Continuous fun q : ℝ × ℝ => s₀ + q.1).continuousOn
      fun q hq => hq).add (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 • e).continuousOn
  have hQo : IsOpen ({q : ℝ × ℝ | s₀ + q.1 ∈ U} ∩ Λ ⁻¹' interior (extChartAt I (γ s₀)).target) :=
    hΛc.isOpen_inter_preimage hpre isOpen_interior
  have h0Q : (0 : ℝ × ℝ) ∈ {q : ℝ × ℝ | s₀ + q.1 ∈ U} ∩
      Λ ⁻¹' interior (extChartAt I (γ s₀)).target := by
    refine ⟨by simpa using hs₀U, ?_⟩
    rw [mem_preimage, hΛdef, hgdef]
    simp only [Prod.fst_zero, add_zero, Prod.snd_zero, zero_smul, comp_apply]
    exact Manifold.extChartAt_mem_interior_target hsrc hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hQo 0 h0Q
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ε / 4 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hbox : ∀ σ τ : ℝ, |σ| < ε → |τ| < ε → s₀ + σ ∈ U ∧
      g (s₀ + σ) + τ • e ∈ interior (extChartAt I (γ s₀)).target := by
    intro σ τ hσ hτ
    have h1 : ((σ, τ) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hσ hτ
    have h2 := hball h1
    rw [hΛdef] at h2
    exact h2
  -- the clamp
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ → ℝ, κ = fun x => r * compressLine 1 (x / r) := ⟨_, rfl⟩
  have hκ : ContDiff ℝ ∞ κ := by
    rw [hκdef]
    exact contDiff_const.mul ((contDiff_compressLine 1).comp (contDiff_id.div_const r))
  have hκid : ∀ x : ℝ, |x| ≤ 3 * r → κ x = x := by
    intro x hx
    have h1 : |x / r| ≤ 3 := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact hx
    rw [hκdef]
    simp only
    rw [compressLine_of_abs_le one_pos h1]
    field_simp
  have hκlt : ∀ x : ℝ, |κ x| < ε := by
    intro x
    have h1 := abs_compressLine_lt one_pos (x / r)
    rw [hκdef]
    simp only
    rw [abs_mul, abs_of_pos hr]
    have h4 : ε = r * 4 := by
      rw [hrdef]
      ring
    rw [h4]
    exact mul_lt_mul_of_pos_left (by linarith) hr
  have hκ0 : κ 0 = 0 := hκid 0 (by simpa using (by positivity : (0 : ℝ) ≤ 3 * r))
  -- the band
  obtain ⟨inner, hinnerdef⟩ : ∃ inner : ℝ × ℝ → E,
      inner = fun q => g (s₀ + κ (q.1 - s₀)) + κ q.2 • e := ⟨_, rfl⟩
  have hmem : ∀ q : ℝ × ℝ, s₀ + κ (q.1 - s₀) ∈ U ∧
      inner q ∈ interior (extChartAt I (γ s₀)).target := by
    intro q
    rw [hinnerdef]
    exact hbox _ _ (hκlt _) (hκlt _)
  have hinner : ContDiff ℝ ∞ inner := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => s₀ + κ (q.1 - s₀) :=
      contDiff_const.add (hκ.comp (contDiff_fst.sub contDiff_const))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => g (s₀ + κ (q.1 - s₀)) :=
      contDiffOn_univ.1 (hg.comp h1.contDiffOn fun q _ => (hmem q).1)
    rw [hinnerdef]
    exact h2.add ((hκ.comp contDiff_snd).smul contDiff_const)
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ × ℝ → M, β = fun q => (extChartAt I (γ s₀)).symm (inner q) :=
    ⟨_, rfl⟩
  have hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β := by
    rw [hβdef]
    exact (contMDiffOn_extChartAt_symm (γ s₀)).comp_contMDiff hinner.contMDiff
      fun q => interior_subset (hmem q).2
  -- near the point the band is the curve pushed along `e`
  have hnear : ∀ q : ℝ × ℝ, |q.1 - s₀| < r → |q.2| < r → q.1 ∈ U ∧ inner q = g q.1 + q.2 • e := by
    intro q h1 h2
    have e1 : κ (q.1 - s₀) = q.1 - s₀ := hκid _ (by linarith)
    have e2 : κ q.2 = q.2 := hκid _ (by linarith)
    have h3 := (hmem q).1
    rw [e1, add_sub_cancel] at h3
    refine ⟨h3, ?_⟩
    rw [hinnerdef]
    simp only
    rw [e1, e2, add_sub_cancel]
  have hβγ : ∀ s, |s - s₀| < r → s ∈ O ∧ β (s, 0) = γ s := by
    intro s hs
    obtain ⟨h1, h2⟩ := hnear (s, 0) hs (by simpa using hr)
    have h3 : s ∈ O ∩ γ ⁻¹' (extChartAt I (γ s₀)).source := by
      rw [← hUdef]
      exact h1
    refine ⟨h3.1, ?_⟩
    rw [hβdef]
    simp only
    rw [h2, zero_smul, add_zero, hgdef]
    exact (extChartAt I (γ s₀)).left_inv h3.2
  refine ⟨β, r, hr, hβ, hβγ, ?_⟩
  have hβ0 : β (s₀, 0) = γ s₀ := (hβγ s₀ (by simpa using hr)).2
  rw [injective_mfderiv_iff_fderiv_extChartAt_comp hβ (γ s₀) (by rw [hβ0]; exact hsrc)]
  have hev : (extChartAt I (γ s₀) ∘ β) =ᶠ[𝓝 ((s₀, 0) : ℝ × ℝ)] fun q => g q.1 + q.2 • e := by
    have hN : {q : ℝ × ℝ | |q.1 - s₀| < r ∧ |q.2| < r} ∈ 𝓝 ((s₀, 0) : ℝ × ℝ) := by
      refine IsOpen.mem_nhds ?_ ?_
      · exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      · exact ⟨by simpa using hr, by simpa using hr⟩
    filter_upwards [hN] with q hq
    obtain ⟨-, h2⟩ := hnear q hq.1 hq.2
    rw [comp_apply, hβdef]
    simp only
    rw [(extChartAt I (γ s₀)).right_inv (interior_subset (hmem q).2), h2]
  rw [hev.fderiv_eq]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => g q.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g s₀)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      ((s₀, 0) : ℝ × ℝ) :=
    hgd.hasFDerivAt.comp ((s₀, 0) : ℝ × ℝ)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((s₀, 0) : ℝ × ℝ)))
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 • e)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e) ((s₀, 0) : ℝ × ℝ) :=
    hasFDerivAt_snd.smul_const e
  rw [(h1.fun_add h2).fderiv, injective_iff_map_eq_zero]
  intro q hq
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hq
  have hq2 : q.2 = 0 := by
    by_contra hne
    apply he
    have h3 : e = (-(q.1 / q.2)) • deriv g s₀ := by
      have h4 : q.2 • e = -(q.1 • deriv g s₀) := eq_neg_of_add_eq_zero_right hq
      have h5 : e = q.2⁻¹ • (q.2 • e) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [h5, h4, smul_neg, smul_smul, neg_smul]
      congr 2
      field_simp
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hq2, zero_smul, add_zero] at hq
  have hq1 : q.1 = 0 := (smul_eq_zero.1 hq).resolve_right hv₀
  exact Prod.ext hq1 hq2

/-- The norm of a point of the plane `z = 0` of `ℝ³` is at most the sum of the absolute values
of its two coordinates. -/
theorem norm_planeIncl_le (p : ℝ × ℝ) : ‖planeIncl p‖ ≤ |p.1| + |p.2| := by
  have h1 : planeIncl p = p.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      p.2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    simp [planeIncl]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single]
  simp

/-- **Isotopy extension for curves.**  Let `C u i : ℝ → M`, `u ∈ ℝ`, `i : Fin N`, be a family of
curves in a Hausdorff three-manifold, continuous in the time and the parameter on `[0, 1]`, which
during the times of `[0, 1]` does not move the parameters of `[0, 1]` outside compact sets
`S i ⊆ [0, 1]`, and is smooth in the time and the parameter near `S i`.  Suppose that at every
time of `[0, 1]` the points of the parameters of `S i` are interior points off a closed set `Z`,
that the curves are immersed there, and that such a point is the point of another parameter
`s ∈ [0, 1]` of a curve only if the curve is the same and the parameters differ by an integer
which is a period of the curve at all times.  Then the curves of the time `0` are carried to
those of the time `1`, parameter by parameter, by an ambient isotopy with compact support which
fixes every point of `Z` at all times. -/
theorem isotopyCarriesFixing_of_curves [T2Space M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3) {N : ℕ} {C : ℝ → Fin N → ℝ → M}
    (hCc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => C q.1 i q.2) (univ ×ˢ Icc (0 : ℝ) 1))
    {S O : Fin N → Set ℝ} (hS : ∀ i, IsCompact (S i)) (hS01 : ∀ i, S i ⊆ Icc (0 : ℝ) 1)
    (hO : ∀ i, IsOpen (O i)) (hSO : ∀ i, S i ⊆ O i)
    (hC : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => C q.1 i q.2) (univ ×ˢ O i))
    (hstat : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ S i → ∀ u ∈ Icc (0 : ℝ) 1, C u i s = C 0 i s)
    {Z : Set M} (hZ : IsClosed Z)
    (hmove : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ S i, I.IsInteriorPoint (C u i s) ∧ C u i s ∉ Z ∧
      Injective (mfderiv 𝓘(ℝ, ℝ) I (C u i) s))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i₀, ∀ s₀ ∈ S i₀, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      C u i s = C u i₀ s₀ → i = i₀ ∧ ∃ k : ℤ, s₀ = s + k ∧ ∀ u' t, C u' i₀ (t + k) = C u' i₀ t) :
    IsotopyCarriesFixing I Z ((univ : Set (Fin N)) ×ˢ Icc (0 : ℝ) 1) (fun x => C 0 x.1 x.2)
      fun x => C 1 x.1 x.2 := by
  classical
  -- the parameters and the moving part
  obtain ⟨A, hAdef⟩ : ∃ A : Set (Fin N × ℝ), A = univ ×ˢ Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁def⟩ : ∃ A₁ : Set (Fin N × ℝ), A₁ = ⋃ i, ({i} : Set (Fin N)) ×ˢ S i :=
    ⟨_, rfl⟩
  have hA : IsCompact A := by
    rw [hAdef]
    exact isCompact_univ.prod isCompact_Icc
  have hA₁ : IsCompact A₁ := by
    rw [hA₁def]
    exact isCompact_iUnion fun i => isCompact_singleton.prod (hS i)
  have hmemA : ∀ x : Fin N × ℝ, x ∈ A ↔ x.2 ∈ Icc (0 : ℝ) 1 := fun x => by
    rw [hAdef]
    simp
  have hmemA₁ : ∀ x : Fin N × ℝ, x ∈ A₁ ↔ x.2 ∈ S x.1 := fun x => by
    rw [hA₁def]
    simp
  have hA₁A : A₁ ⊆ A := fun x hx => (hmemA x).2 (hS01 x.1 ((hmemA₁ x).1 hx))
  have hGc : ContinuousOn (fun z : ℝ × Fin N × ℝ => C z.1 z.2.1 z.2.2) (univ ×ˢ A) := by
    rintro ⟨u, i, s⟩ ⟨-, hx⟩
    have hs : s ∈ Icc (0 : ℝ) 1 := (hmemA (i, s)).1 hx
    have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => C q.1 i q.2) (univ ×ˢ Icc (0 : ℝ) 1) (u, s) :=
      hCc i (u, s) ⟨mem_univ _, hs⟩
    have h2 : ContinuousWithinAt (fun z : ℝ × Fin N × ℝ => ((z.1, z.2.2) : ℝ × ℝ)) (univ ×ˢ A)
        (u, i, s) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousWithinAt
    have h3 : ContinuousWithinAt (fun z : ℝ × Fin N × ℝ => C z.1 i z.2.2) (univ ×ˢ A)
        (u, i, s) :=
      h1.comp_of_eq h2 (fun z hz => ⟨mem_univ _, (hmemA z.2).1 hz.2⟩) rfl
    refine h3.congr_of_eventuallyEq ?_ rfl
    have hopen : IsOpen {z : ℝ × Fin N × ℝ | z.2.1 = i} :=
      (isOpen_discrete {i}).preimage (continuous_fst.comp continuous_snd)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds rfl)] with z hz
    have hz' : z.2.1 = i := hz
    rw [hz']
  rw [← hAdef]
  refine isotopyCarriesFixing_of_charts (G := fun u x => C u x.1 x.2) hA hA₁ hA₁A hGc
    (fun x hx hx₁ u hu => hstat x.1 x.2 ((hmemA x).1 hx) (fun h => hx₁ ((hmemA₁ x).2 h)) u hu)
    ?_
  rintro u₀ hu₀ ⟨i₀, s₀⟩ hx₀
  have hs₀ : s₀ ∈ S i₀ := (hmemA₁ (i₀, s₀)).1 hx₀
  obtain ⟨hint, hnotZ, himm⟩ := hmove u₀ hu₀ i₀ s₀ hs₀
  -- a band through the curve of the time `u₀` and a flat chart of it
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (C u₀ i₀) (O i₀) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((u₀, s) : ℝ × ℝ) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact (hC i₀).comp h1.contMDiffOn fun s hs => ⟨mem_univ _, hs⟩
  obtain ⟨β, r, hr, hβ, hβγ, hβinj⟩ :=
    exists_contMDiff_band_of_curve hE (hO i₀) hγ (hSO i₀ hs₀) hint himm
  have hβ0 : β (s₀, 0) = C u₀ i₀ s₀ := (hβγ s₀ (by simpa using hr)).2
  obtain ⟨χ₀, T, hTo, h0T, hχ₀inj, hχ₀loc, hχ₀plane⟩ :=
    exists_flatChart_at hE hβ (q₀ := (s₀, 0)) (by rw [hβ0]; exact hint) hβinj
  have hχ₀0 : χ₀ 0 = C u₀ i₀ s₀ := by
    have h1 := hχ₀plane 0 h0T (by simp)
    rwa [map_zero, add_zero, hβ0] at h1
  -- the parameters near `s₀` lie in the chart
  obtain ⟨r', hr', hr'r, hr'T⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ p : ℝ × ℝ, ‖p‖ < r' → planeIncl p ∈ T := by
    have h1 : planeIncl ⁻¹' T ∈ 𝓝 (0 : ℝ × ℝ) :=
      planeIncl.continuous.continuousAt.preimage_mem_nhds
        (by rw [map_zero]; exact hTo.mem_nhds h0T)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨min ρ r, lt_min hρ hr, min_le_right _ _, fun p hp =>
      hsub (mem_ball_zero_iff.2 (hp.trans_le (min_le_left _ _)))⟩
  have hnorm : ∀ σ : ℝ, ‖((σ, 0) : ℝ × ℝ)‖ = |σ| := fun σ => by
    simp [Prod.norm_def]
  have haxis : ∀ σ : ℝ, |σ| < r' →
      s₀ + σ ∈ O i₀ ∧ χ₀ (planeIncl (σ, 0)) = C u₀ i₀ (s₀ + σ) := by
    intro σ hσ
    have h2 := hχ₀plane _ (hr'T (σ, 0) (by rwa [hnorm])) (planeIncl_apply_two _)
    rw [planeProj_planeIncl] at h2
    have h3 := hβγ (s₀ + σ) (by simpa using hσ.trans_le hr'r)
    have e : ((s₀, 0) : ℝ × ℝ) + (σ, 0) = (s₀ + σ, 0) := by simp
    rw [e, h3.2] at h2
    exact ⟨h3.1, h2⟩
  -- the parameters of the curves away from `s₀` stay away from the point
  obtain ⟨Nr, hNrdef⟩ : ∃ Nr : Set (Fin N × ℝ), Nr = {x | x.1 = i₀ ∧ ∃ k : ℤ,
      (∀ u' t, C u' i₀ (t + k) = C u' i₀ t) ∧ |x.2 + k - s₀| < r'} := ⟨_, rfl⟩
  have hNro : IsOpen Nr := by
    have h1 : IsOpen {x : Fin N × ℝ | x.1 = i₀} :=
      (isOpen_discrete {i₀}).preimage continuous_fst
    have h2 : IsOpen {x : Fin N × ℝ | ∃ k : ℤ,
        (∀ u' t, C u' i₀ (t + k) = C u' i₀ t) ∧ |x.2 + k - s₀| < r'} := by
      have h3 : {x : Fin N × ℝ | ∃ k : ℤ,
          (∀ u' t, C u' i₀ (t + k) = C u' i₀ t) ∧ |x.2 + k - s₀| < r'} =
          ⋃ k : ℤ, {x : Fin N × ℝ | ∀ u' t, C u' i₀ (t + k) = C u' i₀ t} ∩
            {x | |x.2 + k - s₀| < r'} := by
        ext x
        simp
      rw [h3]
      exact isOpen_iUnion fun k => isOpen_const.inter
        (isOpen_lt ((continuous_snd.add continuous_const).sub continuous_const).abs
          continuous_const)
    rw [hNrdef]
    exact h1.inter h2
  have hcont : ContinuousOn (fun x : Fin N × ℝ => C u₀ x.1 x.2) A := by
    have h1 : Continuous fun x : Fin N × ℝ => ((u₀, x) : ℝ × Fin N × ℝ) :=
      continuous_const.prodMk continuous_id
    exact hGc.comp h1.continuousOn fun x hx => ⟨mem_univ _, hx⟩
  have hKc : IsCompact ((fun x : Fin N × ℝ => C u₀ x.1 x.2) '' (A \ Nr)) :=
    (hA.diff hNro).image_of_continuousOn (hcont.mono sdiff_subset)
  obtain ⟨V, hVdef⟩ : ∃ V : Set M,
      V = ((fun x : Fin N × ℝ => C u₀ x.1 x.2) '' (A \ Nr))ᶜ ∩ Zᶜ := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hVdef]
    exact hKc.isClosed.isOpen_compl.inter hZ.isOpen_compl
  have hx₀V : C u₀ i₀ s₀ ∈ V := by
    rw [hVdef]
    refine ⟨?_, hnotZ⟩
    rintro ⟨⟨i, s⟩, ⟨hxA, hxN⟩, hx⟩
    obtain ⟨hi, k, hk, hper⟩ := hinj u₀ hu₀ i₀ s₀ hs₀ i s ((hmemA (i, s)).1 hxA) hx
    apply hxN
    rw [hNrdef]
    refine ⟨hi, k, hper, ?_⟩
    change |s + k - s₀| < r'
    rw [← hk, sub_self, abs_zero]
    exact hr'
  have hsep : ∀ x ∈ A, C u₀ x.1 x.2 ∈ V → x.1 = i₀ ∧ ∃ k : ℤ,
      (∀ u' t, C u' i₀ (t + k) = C u' i₀ t) ∧ |x.2 + k - s₀| < r' := by
    intro x hx hV
    rw [hVdef] at hV
    by_contra hN
    exact hV.1 ⟨x, ⟨hx, by rw [hNrdef]; exact hN⟩, rfl⟩
  have hχ₀cont : ContinuousOn χ₀ T := fun y hy =>
    (hχ₀loc y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hT'o : IsOpen (T ∩ χ₀ ⁻¹' V) := hχ₀cont.isOpen_inter_preimage hTo hVo
  have h0T' : (0 : E3) ∈ T ∩ χ₀ ⁻¹' V := ⟨h0T, by rw [mem_preimage, hχ₀0]; exact hx₀V⟩
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.1 hT'o 0 h0T'
  -- the scale of the compression of `ℝ³` into a small cube
  obtain ⟨c, hc, hcr, hcρ⟩ : ∃ c : ℝ, 0 < c ∧ 8 * c ≤ r' ∧ 16 * c ≤ ρ :=
    ⟨min (r' / 8) (ρ / 16), lt_min (by positivity) (by positivity),
      by linarith [min_le_left (r' / 8) (ρ / 16)], by linarith [min_le_right (r' / 8) (ρ / 16)]⟩
  have hcl0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by simp)
  have hclinj : Injective (compressLine 1) :=
    (strictMono_of_deriv_pos fun t => deriv_compressLine_pos one_pos t).injective
  have hcb : ∀ y : E3, ‖c • ballCompress 1 y‖ < 8 * c := by
    intro y
    have h1 : ‖ballCompress 1 y‖ < 8 := by
      have hk : ∀ k, ‖ballCompress 1 y k‖ ^ 2 < 16 := fun k => by
        have := abs_ballCompress_lt one_pos y k
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (ballCompress 1 y k)]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
      linarith [hk 0, hk 1, hk 2]
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    nlinarith [norm_nonneg (ballCompress 1 y)]
  have hcT : ∀ y : E3, c • ballCompress 1 y ∈ T ∩ χ₀ ⁻¹' V := fun y =>
    hρT (mem_ball_zero_iff.2 ((hcb y).trans_le (by linarith)))
  -- the inverse of the chart on the ball of radius `ρ`
  obtain ⟨B, hBdef⟩ : ∃ B : Set E3, B = Metric.ball (0 : E3) ρ := ⟨_, rfl⟩
  have hBo : IsOpen B := by
    rw [hBdef]
    exact Metric.isOpen_ball
  have hBT : B ⊆ T := fun y hy => (hρT (by rwa [hBdef] at hy)).1
  have hBinj : InjOn χ₀ B := hχ₀inj.mono hBT
  obtain ⟨inv, hinvdef⟩ : ∃ inv : M → E3, inv = invFunOn χ₀ B := ⟨_, rfl⟩
  have hinv : ∀ y ∈ B, inv (χ₀ y) = y := fun y hy => by
    rw [hinvdef]
    exact hBinj.leftInvOn_invFunOn hy
  have hinvs : ∀ y ∈ B, ContMDiffAt I 𝓘(ℝ, E3) ∞ inv (χ₀ y) := fun y hy => by
    rw [hinvdef]
    exact contMDiffAt_invFunOn hBo hBinj hy (hχ₀loc y (hBT hy))
  have hhalf : Metric.ball (0 : E3) (ρ / 2) ⊆ B := by
    rw [hBdef]
    exact Metric.ball_subset_ball (by linarith)
  obtain ⟨O', hO'def⟩ : ∃ O' : Set M, O' = χ₀ '' Metric.ball (0 : E3) (ρ / 2) := ⟨_, rfl⟩
  have hO'o : IsOpen O' := by
    rw [hO'def]
    exact Manifold.isOpen_image_of_isLocalDiffeomorphAt Metric.isOpen_ball
      fun z hz => hχ₀loc z (hBT (hhalf hz))
  have hO'B : ∀ x ∈ O', inv x ∈ Metric.ball (0 : E3) (ρ / 2) ∧ χ₀ (inv x) = x := by
    intro x hx
    rw [hO'def] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hinv y (hhalf hy)]
    exact ⟨hy, rfl⟩
  -- the moving piece of the curve
  obtain ⟨base, hbasedef⟩ : ∃ base : ℝ × ℝ → M,
      base = fun q => C (u₀ + q.1) i₀ (s₀ + q.2) := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : Set (ℝ × ℝ), J = {q | |q.2| < r'} := ⟨_, rfl⟩
  have hJo : IsOpen J := by
    rw [hJdef]
    exact isOpen_lt continuous_snd.abs continuous_const
  have hbase : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ base J := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun q : ℝ × ℝ => ((u₀ + q.1, s₀ + q.2) : ℝ × ℝ) :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd)).contMDiff
    rw [hbasedef]
    exact (hC i₀).comp h1.contMDiffOn fun q hq =>
      ⟨mem_univ _, (haxis q.2 (by rwa [hJdef] at hq)).1⟩
  have hbase0 : ∀ σ : ℝ, |σ| ≤ 4 * c → base (0, σ) ∈ O' := by
    intro σ hσ
    have hσ' : |σ| < r' := by linarith
    rw [hbasedef, hO'def]
    simp only [add_zero]
    refine ⟨planeIncl (σ, 0), ?_, (haxis σ hσ').2⟩
    rw [mem_ball_zero_iff]
    have h1 := norm_planeIncl_le (σ, 0)
    simp only [abs_zero, add_zero] at h1
    linarith
  obtain ⟨v₀, hv₀, hbaseO'⟩ : ∃ v₀ : ℝ, 0 < v₀ ∧
      ∀ v σ : ℝ, |v| ≤ v₀ → |σ| ≤ 4 * c → base (v, σ) ∈ O' := by
    have hTo' : IsOpen (J ∩ base ⁻¹' O') := hbase.continuousOn.isOpen_inter_preimage hJo hO'o
    have hK₀ : IsCompact (({0} : Set ℝ) ×ˢ Icc (-(4 * c)) (4 * c)) :=
      isCompact_singleton.prod isCompact_Icc
    have hsub : ({0} : Set ℝ) ×ˢ Icc (-(4 * c)) (4 * c) ⊆ J ∩ base ⁻¹' O' := by
      rintro ⟨v, σ⟩ ⟨hv, hσ⟩
      have hv0 : v = 0 := hv
      subst hv0
      have hσ' : |σ| ≤ 4 * c := abs_le.2 hσ
      refine ⟨?_, hbase0 σ hσ'⟩
      rw [hJdef]
      change |σ| < r'
      linarith
    obtain ⟨δ, hδ, hδsub⟩ := hK₀.exists_thickening_subset_open hTo' hsub
    refine ⟨δ / 2, by positivity, fun v σ hv hσ => ?_⟩
    have hmem : ((v, σ) : ℝ × ℝ) ∈
        Metric.thickening δ (({0} : Set ℝ) ×ˢ Icc (-(4 * c)) (4 * c)) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(0, σ), ⟨rfl, abs_le.1 hσ⟩, ?_⟩
      have hd : dist ((v, σ) : ℝ × ℝ) (0, σ) = |v| := by
        simp [Prod.dist_eq]
      rw [hd]
      linarith
    exact (hδsub hmem).2
  -- a bump in the time
  obtain ⟨w, hw, hw0, hwz, hw1⟩ : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ w 0 = 1 ∧
      (∀ v, v₀ / 2 ≤ |v| → w v = 0) ∧ ∀ v, |w v| ≤ 1 := by
    let f : ContDiffBump (0 : ℝ) := ⟨v₀ / 4, v₀ / 2, by positivity, by linarith⟩
    refine ⟨f, f.contDiff, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le),
      fun v hv => f.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), fun v => ?_⟩
    rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  -- the motion of the plane of the chart
  obtain ⟨a1, ha1def⟩ : ∃ a1 : ℝ → ℝ, a1 = fun t => c * compressLine 1 t := ⟨_, rfl⟩
  have ha1 : ContDiff ℝ ∞ a1 := by
    rw [ha1def]
    exact contDiff_const.mul (contDiff_compressLine 1)
  have ha1lt : ∀ t, |a1 t| < 4 * c := fun t => by
    have h1 := abs_compressLine_lt one_pos t
    rw [ha1def]
    simp only
    rw [abs_mul, abs_of_pos hc]
    nlinarith
  have ha10 : a1 0 = 0 := by
    rw [ha1def]
    simp [hcl0]
  obtain ⟨g₂, hg₂def⟩ : ∃ g₂ : ℝ × ℝ × ℝ → M, g₂ = fun z => base (z.1, a1 z.2.1) := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁def⟩ : ∃ g₁ : ℝ × ℝ × ℝ → M,
      g₁ = fun z => χ₀ (inv (g₂ z) + w z.1 • planeIncl (0, a1 z.2.2)) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ × ℝ × ℝ → M,
      g = fun z => if |z.1| < v₀ then g₁ z else g₂ z := ⟨_, rfl⟩
  have hg₂O' : ∀ z : ℝ × ℝ × ℝ, |z.1| ≤ v₀ → g₂ z ∈ O' := fun z hz => by
    rw [hg₂def]
    exact hbaseO' z.1 (a1 z.2.1) hz (ha1lt _).le
  have hg₂s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g₂ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun z : ℝ × ℝ × ℝ => ((z.1, a1 z.2.1) : ℝ × ℝ) :=
      (contDiff_fst.prodMk (ha1.comp (contDiff_fst.comp contDiff_snd))).contMDiff
    rw [hg₂def]
    refine hbase.comp_contMDiff h1 fun z => ?_
    rw [hJdef]
    change |a1 z.2.1| < r'
    linarith [ha1lt z.2.1]
  have hargB : ∀ z : ℝ × ℝ × ℝ, |z.1| ≤ v₀ →
      inv (g₂ z) + w z.1 • planeIncl (0, a1 z.2.2) ∈ B := by
    intro z hz
    have h1 := (hO'B _ (hg₂O' z hz)).1
    rw [mem_ball_zero_iff] at h1
    rw [hBdef, mem_ball_zero_iff]
    have h2 : ‖w z.1 • planeIncl (0, a1 z.2.2)‖ ≤ 4 * c := by
      rw [norm_smul, Real.norm_eq_abs]
      have h3 := norm_planeIncl_le (0, a1 z.2.2)
      simp only [abs_zero, zero_add] at h3
      have h4 := ha1lt z.2.2
      have h5 := hw1 z.1
      nlinarith [abs_nonneg (w z.1), norm_nonneg (planeIncl (0, a1 z.2.2))]
    calc ‖inv (g₂ z) + w z.1 • planeIncl (0, a1 z.2.2)‖
        ≤ ‖inv (g₂ z)‖ + ‖w z.1 • planeIncl (0, a1 z.2.2)‖ := norm_add_le _ _
      _ < ρ := by linarith
  have hg₁s : ∀ z : ℝ × ℝ × ℝ, |z.1| < v₀ → ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g₁ z := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞ (fun z : ℝ × ℝ × ℝ => inv (g₂ z)) z := by
      have hb := hg₂O' z hz.le
      rw [hO'def] at hb
      obtain ⟨y, hy, hyx⟩ := hb
      have h2 := hinvs y (hhalf hy)
      rw [hyx] at h2
      exact h2.comp z (hg₂s z)
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞
        (fun z : ℝ × ℝ × ℝ => w z.1 • planeIncl ((0 : ℝ), a1 z.2.2)) z := by
      have h4 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => w z.1 • planeIncl ((0 : ℝ), a1 z.2.2) :=
        (hw.comp contDiff_fst).smul (planeIncl.contDiff.comp
          (contDiff_const.prodMk (ha1.comp (contDiff_snd.comp contDiff_snd))))
      exact h4.contMDiff.contMDiffAt
    have h5 : ContMDiffAt 𝓘(ℝ, E3) I ∞ χ₀ (inv (g₂ z) + w z.1 • planeIncl (0, a1 z.2.2)) :=
      (hχ₀loc _ (hBT (hargB z hz.le))).contMDiffAt
    rw [hg₁def]
    exact h5.comp z (h1.add h3)
  have hgs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g := by
    intro z
    by_cases hz : |z.1| < v₀
    · refine (hg₁s z hz).congr_of_eventuallyEq ?_
      have hopen : IsOpen {z : ℝ × ℝ × ℝ | |z.1| < v₀} :=
        isOpen_lt continuous_fst.abs continuous_const
      filter_upwards [hopen.mem_nhds hz] with z' hz'
      rw [hgdef]
      exact if_pos hz'
    · refine (hg₂s z).congr_of_eventuallyEq ?_
      have hopen : IsOpen {z : ℝ × ℝ × ℝ | v₀ / 2 < |z.1|} :=
        isOpen_lt continuous_const continuous_fst.abs
      have hzm : z ∈ {z : ℝ × ℝ × ℝ | v₀ / 2 < |z.1|} := by
        change v₀ / 2 < |z.1|
        linarith [not_lt.1 hz]
      filter_upwards [hopen.mem_nhds hzm] with z' hz'
      have hz'' : v₀ / 2 < |z'.1| := hz'
      rw [hgdef]
      simp only
      split_ifs with h
      · rw [hg₁def]
        simp only
        rw [hwz z'.1 hz''.le, zero_smul, add_zero]
        exact (hO'B _ (hg₂O' z' h.le)).2
      · rfl
  -- the chart
  obtain ⟨χ, hχdef⟩ : ∃ χ : E3 → M, χ = fun y => χ₀ (c • ballCompress 1 y) := ⟨_, rfl⟩
  have hcomp : ∀ p : ℝ × ℝ, c • ballCompress 1 (planeIncl p) = planeIncl (a1 p.1, a1 p.2) := by
    intro p
    ext k
    fin_cases k <;> simp [ha1def, hcl0]
  refine ⟨χ, g, ?_, ?_, ?_, hgs, ?_, ?_, ?_⟩
  · intro y y' h
    rw [hχdef] at h
    exact injective_ballCompress one_pos
      (smul_right_injective E3 hc.ne' (hχ₀inj (hcT y).1 (hcT y').1 h))
  · intro y
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ballCompress 1) y :=
      isLocalDiffeomorph_of_preserves (contDiff_ballCompress 1).contMDiff
        (preserves_ballCompress one_pos) y
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
        (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        (ballCompress 1 y) :=
      (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        |>.isLocalDiffeomorph _
    have h3 := (h1.comp 𝓘(ℝ, E3) E3 h2).comp I M (hχ₀loc _ (hcT y).1)
    rw [hχdef]
    exact h3
  · rw [Set.disjoint_left]
    rintro x ⟨y, rfl⟩ hxZ
    have h1 : χ y ∈ V := by
      rw [hχdef]
      exact (hcT y).2
    rw [hVdef] at h1
    exact h1.2 hxZ
  · intro p
    have hv0 : |(0 : ℝ)| < v₀ := by simpa using hv₀
    have e1 : g (0, p) = g₁ (0, p) := by
      rw [hgdef]
      exact if_pos hv0
    have h1 : |a1 p.1| < r' := by linarith [ha1lt p.1]
    have h2 : g₂ (0, p) = χ₀ (planeIncl (a1 p.1, 0)) := by
      rw [hg₂def, hbasedef]
      simp only [add_zero]
      exact (haxis _ h1).2.symm
    have h3 : planeIncl (a1 p.1, (0 : ℝ)) ∈ B := by
      rw [hBdef, mem_ball_zero_iff]
      have h4 := norm_planeIncl_le (a1 p.1, (0 : ℝ))
      simp only [abs_zero, add_zero] at h4
      linarith [ha1lt p.1]
    rw [e1, hg₁def, hχdef]
    simp only
    rw [hcomp, hw0, one_smul, h2, hinv _ h3, ← map_add]
    simp
  · rintro ⟨i, s⟩ hxA ⟨y, hy⟩
    have hy' : χ₀ (c • ballCompress 1 y) = C u₀ i s := by
      rw [← hy, hχdef]
    have hyV : C u₀ i s ∈ V := by
      rw [← hy']
      exact (hcT y).2
    obtain ⟨hi, k, hper, hk⟩ := hsep (i, s) hxA hyV
    have hi' : i = i₀ := hi
    subst hi'
    have hk' : |s + k - s₀| < r' := hk
    have hs' := haxis (s + k - s₀) hk'
    have e1 : s₀ + (s + k - s₀) = s + k := by ring
    rw [e1] at hs'
    have h3 : c • ballCompress 1 y = planeIncl (s + k - s₀, 0) := by
      apply hχ₀inj (hcT y).1 (hr'T _ (by rwa [hnorm]))
      rw [hs'.2, hper u₀ s, hy']
    have hy1 : y 1 = 0 := by
      have h4 := congrArg (fun z : E3 => z 1) h3
      simp only [PiLp.smul_apply, ballCompress_apply, planeIncl_apply_one, smul_eq_mul,
        mul_eq_zero] at h4
      rcases h4 with h4 | h4
      · exact absurd h4 hc.ne'
      · exact hclinj (h4.trans hcl0.symm)
    have hy2 : y 2 = 0 := by
      have h4 := congrArg (fun z : E3 => z 2) h3
      simp only [PiLp.smul_apply, ballCompress_apply, planeIncl_apply_two, smul_eq_mul,
        mul_eq_zero] at h4
      rcases h4 with h4 | h4
      · exact absurd h4 hc.ne'
      · exact hclinj (h4.trans hcl0.symm)
    have hy0 : a1 (y 0) = s + k - s₀ := by
      have h4 := congrArg (fun z : E3 => z 0) h3
      simp only [PiLp.smul_apply, ballCompress_apply, planeIncl_apply_zero, smul_eq_mul] at h4
      rw [ha1def]
      exact h4
    have hyp : planeIncl (y 0, (0 : ℝ)) = y := by
      ext j
      fin_cases j <;> simp [hy1, hy2]
    refine ⟨(y 0, 0), ?_, fun u hu => ?_⟩
    · change C u₀ i s = χ (planeIncl (y 0, 0))
      rw [hyp, hχdef]
      exact hy'.symm
    · change C u i s = g (u - u₀, (y 0, 0))
      have e2 : g₂ (u - u₀, (y 0, (0 : ℝ))) = C u i s := by
        rw [hg₂def, hbasedef]
        simp only
        have e3 : u₀ + (u - u₀) = u := by ring
        rw [hy0, e1, e3, hper u s]
      rw [hgdef]
      simp only
      split_ifs with h
      · rw [hg₁def]
        simp only
        rw [ha10, Prod.mk_zero_zero, map_zero, smul_zero, add_zero,
          (hO'B _ (hg₂O' _ h.le)).2, e2]
      · exact e2.symm
  · change χ 0 = C u₀ i₀ s₀
    have h1 : ballCompress 1 (0 : E3) = 0 := by
      ext k
      simp [hcl0]
    rw [hχdef]
    simp only
    rw [h1, smul_zero, hχ₀0]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W]
  {R : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **A relative framed link carried along moving curves.**  Under the hypotheses of
`Skein.isotopyCarriesFixing_of_curves`, with a closed set `Z` which contains the complement of
the interior of the region `R` and the boundary of the manifold, there is a diffeomorphism `Θ`
of the manifold which fixes every point of `Z`, sends the point of every parameter of `[0, 1]`
of every curve of the time `0` to the point with the same parameter of the time `1`, and carries
every relative framed link `L` of `R` to a relative framed link isotopic to `L`. -/
theorem exists_diffeomorph_of_curves (hE : Module.finrank ℝ E = 3) {N : ℕ}
    {C : ℝ → Fin N → ℝ → W}
    (hCc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => C q.1 i q.2) (univ ×ˢ Icc (0 : ℝ) 1))
    {S O : Fin N → Set ℝ} (hS : ∀ i, IsCompact (S i)) (hS01 : ∀ i, S i ⊆ Icc (0 : ℝ) 1)
    (hO : ∀ i, IsOpen (O i)) (hSO : ∀ i, S i ⊆ O i)
    (hC : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => C q.1 i q.2) (univ ×ˢ O i))
    (hstat : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ S i → ∀ u ∈ Icc (0 : ℝ) 1, C u i s = C 0 i s)
    {Z : Set W} (hZ : IsClosed Z) (hR : (interior R)ᶜ ⊆ Z) (hbd : I.boundary W ⊆ Z)
    (hmove : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ S i, I.IsInteriorPoint (C u i s) ∧ C u i s ∉ Z ∧
      Injective (mfderiv 𝓘(ℝ, ℝ) I (C u i) s))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i₀, ∀ s₀ ∈ S i₀, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      C u i s = C u i₀ s₀ → i = i₀ ∧ ∃ k : ℤ, s₀ = s + k ∧ ∀ u' t, C u' i₀ (t + k) = C u' i₀ t) :
    ∃ Θ : W ≃ₘ⟮I, I⟯ W, (∀ x ∈ Z, Θ x = x) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Θ (C 0 i s) = C 1 i s) ∧
      (∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}, IsRelLinkParam I R ξ b a →
        IsRelLinkParam I R ξ (fun i p => Θ (b i p)) fun j p => Θ (a j p)) ∧
      ∀ L, Directed.IsRelLink I R ξ L → Directed.RelBandIsotopic I R ξ L (Θ '' L) := by
  obtain ⟨Θ, hΘ, h0, hfix, hcarry⟩ :=
    (isotopyCarriesFixing_of_curves hE hCc hS hS01 hO hSO hC hstat hZ hmove
      hinj).exists_diffeomorph_family
  exact ⟨Θ 1, hfix 1, fun i s hs => hcarry (i, s) ⟨mem_univ _, hs⟩,
    fun hp => hp.comp_of_fixing (Θ 1) (hfix 1) hR hbd,
    fun L hL => hL.relBandIsotopic_image_of_fixing Θ hΘ h0 hfix hR hbd⟩

end Skein
