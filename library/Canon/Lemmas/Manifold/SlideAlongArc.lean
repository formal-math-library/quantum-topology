/-
Sliding points along embedded arcs by diffeomorphisms of the ambient manifold.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Sliding along embedded arcs

Let finitely many disjoint arcs be embedded in a closed manifold `M`, parametrised by `[-1, 1]`,
and let every parameter interval be reparametrised by a diffeomorphism `φ` fixing its ends.  An
orientation-preserving diffeomorphism of `M` then carries every point `γ t` to `γ (φ t)`: it is
the time-one map of a vector field on `M × ℝ` extending the velocities of the curves
`s ↦ (γ (t + τ s • (φ t - t)), s)`, with `τ` a smooth transition from `0` to `1`.

## Main results

* `Manifold.exists_diffeotopy_slide`: the family.
* `Manifold.exists_diffeomorph_slide`: the diffeomorphism at its end.
-/

open Set Function Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.SlideAlongArc

/-- The position at time `s` of the parameter `u` slid to `φ u`. -/
def slide (φ : ℝ → ℝ) (s u : ℝ) : ℝ :=
  u + smoothTransition s * (φ u - u)

/-- At the time zero nothing has moved. -/
theorem slide_zero (φ : ℝ → ℝ) (u : ℝ) : slide φ 0 u = u := by
  simp [slide, smoothTransition.zero_of_nonpos le_rfl]

/-- At the time one the parameters have arrived. -/
theorem slide_one (φ : ℝ → ℝ) (u : ℝ) : slide φ 1 u = φ u := by
  simp [slide, smoothTransition.one_of_one_le le_rfl]

/-- The slide is smooth in time and parameter together. -/
theorem contDiff_slide {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => slide φ p.1 p.2 :=
  contDiff_snd.add ((smoothTransition.contDiff.comp contDiff_fst).mul
    ((hφ.comp contDiff_snd).sub contDiff_snd))

/-- The derivative of the slide in the parameter. -/
theorem hasDerivAt_slide {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (s u : ℝ) :
    HasDerivAt (slide φ s) (1 + smoothTransition s * (deriv φ u - 1)) u :=
  (hasDerivAt_id u).add (((hφ.differentiable (by simp) u).hasDerivAt.sub
    (hasDerivAt_id u)).const_mul _)

/-- A derivative of the slide in the parameter is positive where that of `φ` is. -/
theorem slide_deriv_pos {φ : ℝ → ℝ} {u : ℝ} (h : 0 < deriv φ u) (s : ℝ) :
    0 < 1 + smoothTransition s * (deriv φ u - 1) := by
  have h0 := smoothTransition.nonneg s
  have h1 := smoothTransition.le_one s
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]; norm_num
  · nlinarith

variable {φ : ℝ → ℝ}

/-- The conditions on a reparametrisation of `[-1, 1]`. -/
structure IsReparam (φ : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- Its derivative is positive on `[-1, 1]`. -/
  deriv_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv φ t
  /-- It fixes the left end. -/
  left : φ (-1) = -1
  /-- It fixes the right end. -/
  right : φ 1 = 1

/-- The slide stays in `[-1, 1]`. -/
theorem IsReparam.slide_mem (h : IsReparam φ) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    slide φ s u ∈ Icc (-1 : ℝ) 1 := by
  have hm : MonotoneOn φ (Icc (-1) 1) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) h.contDiff.continuous.continuousOn
      fun t ht => h.deriv_pos t (interior_subset ht)).monotoneOn
  have h0 : -1 ≤ φ u := h.left ▸ hm ⟨le_rfl, by norm_num⟩ hu hu.1
  have h1 : φ u ≤ 1 := h.right ▸ hm hu ⟨by norm_num, le_rfl⟩ hu.2
  have a := smoothTransition.nonneg s
  have b := smoothTransition.le_one s
  constructor <;> simp only [slide] <;> nlinarith [hu.1, hu.2]

/-- At every time the slide is injective on `[-1, 1]`. -/
theorem IsReparam.injOn_slide (h : IsReparam φ) (s : ℝ) : InjOn (slide φ s) (Icc (-1) 1) :=
  (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u _ => (hasDerivAt_slide h.contDiff s u).continuousAt.continuousWithinAt) fun u hu => by
      rw [(hasDerivAt_slide h.contDiff s u).deriv]
      exact slide_deriv_pos (h.deriv_pos u (interior_subset hu)) s).injOn

/-- A cut-off in time, `1` on `[-1, 2]` and `0` outside `(-2, 3)`. -/
def cutoff (s : ℝ) : ℝ :=
  smoothTransition (s + 2) * smoothTransition (3 - s)

/-- The cut-off is one on `[-1, 2]`. -/
theorem cutoff_eq_one {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) : cutoff s = 1 := by
  rw [cutoff, smoothTransition.one_of_one_le (by linarith [hs.1]),
    smoothTransition.one_of_one_le (by linarith [hs.2]), mul_one]

/-- A time which runs at the speed of the cut-off runs at speed one on `[0, 1]`. -/
theorem eq_add_of_hasDerivAt_cutoff {y : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (cutoff (y t)) t)
    {t : ℝ} (h0 : y 0 ∈ Icc (0 : ℝ) 1) (h1 : y 0 + t ∈ Icc (0 : ℝ) 1) : y t = y 0 + t := by
  have hmono : Monotone y := monotone_of_hasDerivAt_nonneg hy fun u => by
    exact mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hanti : Monotone fun u => u - y u :=
    monotone_of_hasDerivAt_nonneg (fun u => (hasDerivAt_id u).sub (hy u)) fun u => by
      have : cutoff (y u) ≤ 1 := mul_le_one₀ (smoothTransition.le_one _)
        (smoothTransition.nonneg _) (smoothTransition.le_one _)
      show (0 : ℝ) ≤ 1 - cutoff (y u)
      linarith
  have hin : ∀ u ∈ uIcc 0 t, y u ∈ Icc (-1 : ℝ) 2 := by
    intro u hu
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hu
      have a := hmono hu.1
      have b : 0 - y 0 ≤ u - y u := hanti hu.1
      exact ⟨by linarith [h0.1], by linarith [h1.2, hu.2]⟩
    · rw [uIcc_of_ge ht] at hu
      have a := hmono hu.2
      have b : u - y u ≤ 0 - y 0 := hanti hu.2
      exact ⟨by linarith [h1.1, hu.1], by linarith [h0.2]⟩
  have hd : ∀ u ∈ uIcc 0 t, HasDerivWithinAt (fun u => y u - u) 0 (uIcc 0 t) u := fun u hu => by
    have h := ((hy u).sub (hasDerivAt_id u)).hasDerivWithinAt (s := uIcc 0 t)
    rw [cutoff_eq_one (hin u hu), sub_self] at h
    exact h
  have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun u _ => by simp) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, sub_zero] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The differential of an extended chart, applied to a vector. -/
theorem mfderiv_extChartAt_apply {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x v = tangentCoordChange I x x₀ x v := by
  have h := (trivializationAt E (TangentSpace I) x₀).linearMapAt_apply (R := ℝ) (b := x) v
  rw [if_pos (by exact hx)] at h
  exact ((DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt hx).symm v)).trans h

omit [FiniteDimensional ℝ E] in
/-- The unit vector field of the line is smooth. -/
theorem contMDiff_unitField : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
    (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ))).2 contDiff_const

/-- The velocity of the curve `σ ↦ (γ (slide φ σ u), σ)`. -/
def velocity (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (γ : ℝ → M) (φ : ℝ → ℝ) (s u : ℝ) :
    E × ℝ :=
  ((mfderiv 𝓘(ℝ, ℝ) I (fun σ => γ (slide φ σ u)) s (1 : ℝ) : E), 1)

omit [I.Boundaryless] in
/-- Near a point of the slid arc a vector field on `M × ℝ` has the velocities of the slide. -/
theorem exists_local_field {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (-1) 1))
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t ≠ 0)
    (hφ : IsReparam φ) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (-1 : ℝ) 1) (s₀ : ℝ) :
    ∃ U ∈ 𝓝 (γ (slide φ s₀ u₀), s₀), ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (s₀, u₀) ∈ W ∧
      ∃ X : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
        ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
          (fun q => (⟨q, X q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) U ∧
        (∀ q, (X q).2 = (1 : ℝ)) ∧
        ∀ s u, (s, u) ∈ W → u ∈ Icc (-1 : ℝ) 1 → (γ (slide φ s u), s) ∈ U →
          X (γ (slide φ s u), s) = velocity I γ φ s u := by
  set r₀ := slide φ s₀ u₀ with hr₀def
  have hr₀ : r₀ ∈ Icc (-1 : ℝ) 1 := hφ.slide_mem s₀ hu₀
  set x₀ := γ r₀ with hx₀def
  set e := extChartAt I x₀ with hedef
  -- a piece `[a, b]` of the interval around `r₀`, carried into the chart
  obtain ⟨δ, hδ, hsrc⟩ : ∃ δ > 0, ∀ r ∈ Icc (-1 : ℝ) 1, |r - r₀| ≤ δ →
      γ r ∈ (chartAt H x₀).source := by
    have h := (hγ.continuousOn r₀ hr₀).preimage_mem_nhdsWithin
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨δ / 2, by positivity, fun r hr hrr =>
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq]; linarith, hr⟩⟩
  set a := max (-1) (r₀ - δ) with hadef
  set b := min 1 (r₀ + δ) with hbdef
  have hab : a < b := max_lt (lt_min (by norm_num) (by linarith [hr₀.1]))
    (lt_min (by linarith [hr₀.2]) (by linarith))
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hnear : ∀ r ∈ Icc (-1 : ℝ) 1, |r - r₀| ≤ δ → r ∈ Icc a b := fun r hr hrr =>
    ⟨max_le hr.1 (by linarith [(abs_le.1 hrr).1]), le_min hr.2 (by linarith [(abs_le.1 hrr).2])⟩
  have hchart : ∀ r ∈ Icc a b, γ r ∈ (chartAt H x₀).source := fun r hr =>
    hsrc r (hsub hr) (abs_le.2 ⟨by linarith [(le_max_right (-1 : ℝ) (r₀ - δ)).trans hr.1],
      by linarith [hr.2.trans (min_le_right (1 : ℝ) (r₀ + δ))]⟩)
  have hr₀ab : r₀ ∈ Icc a b := hnear r₀ hr₀ (by simpa using hδ.le)
  have heγ : ContDiffOn ℝ ∞ (e ∘ γ) (Icc a b) :=
    ((contMDiffOn_extChartAt (n := ∞)).comp (hγ.mono hsub)
      fun r hr => hchart r hr).contDiffOn
  -- a smooth extension of the arc in the chart, regular at `r₀`
  obtain ⟨g₂, hg₂, hg₂e⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := E) (V := E) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ hab
    (f := fun q => e (γ q.2))
    (heγ.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  set g : ℝ → E := fun r => g₂ ((0 : E), r) with hgdef
  rw [univ_prod_univ, contDiffOn_univ] at hg₂
  have hg : ContDiff ℝ ∞ g := hg₂.comp (contDiff_const.prodMk contDiff_id)
  have hge : EqOn g (e ∘ γ) (Icc a b) := fun r hr => hg₂e 0 trivial r hr
  have hg' : deriv g r₀ ≠ 0 := by
    intro h0
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) r₀ :=
      (uniqueDiffOn_Icc hab r₀ hr₀ab).uniqueMDiffWithinAt
    have he : MDifferentiableAt I 𝓘(ℝ, E) e (γ r₀) := mdifferentiableAt_extChartAt (hchart r₀ hr₀ab)
    have hγ' : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r₀ :=
      (hγ r₀ hr₀).mdifferentiableWithinAt (by simp)
    have hcomp := mfderiv_comp_mfderivWithin r₀ he (hγ'.mono hsub) hu
    rw [mfderivWithin_congr (fun r hr => (hge hr).symm) (hge hr₀ab).symm,
      mfderivWithin_eq_fderivWithin,
      (hg.differentiable (by simp) r₀).fderivWithin (uniqueDiffOn_Icc hab r₀ hr₀ab),
      mfderivWithin_subset hsub hu hγ'] at hcomp
    refine hd r₀ hr₀ (ContinuousLinearMap.ext_ring ?_)
    have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
    have h2 : fderiv ℝ g r₀ (1 : ℝ) = 0 := h0
    have h3 : (0 : E) = mfderiv I 𝓘(ℝ, E) e (γ r₀)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r₀ (1 : ℝ)) := h2.symm.trans h1
    have hinj := (isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := γ r₀)
      (by rw [extChartAt_source]; exact hchart r₀ hr₀ab)).injective
    exact hinj (h3.symm.trans (map_zero _).symm)
  -- coordinates: the time and the place along the arc
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hg'
  set G : ℝ × ℝ → E := fun p => g (slide φ p.1 p.2) with hGdef
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_slide hφ.contDiff)
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ℓ (G p)) with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (ℓ.contDiff.comp hG)
  have hker : LinearMap.ker (fderiv ℝ F (s₀, u₀)).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨v₁, v₂⟩ hv
    have hder : fderiv ℝ F (s₀, u₀) = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ℓ.comp (fderiv ℝ G (s₀, u₀))) :=
      (hasFDerivAt_fst.prodMk
        (ℓ.hasFDerivAt.comp _ (hG.differentiable (by simp) _).hasFDerivAt)).fderiv
    change fderiv ℝ F (s₀, u₀) (v₁, v₂) = 0 at hv
    rw [hder] at hv
    obtain rfl : v₁ = 0 := congrArg Prod.fst hv
    have hu2 : fderiv ℝ G (s₀, u₀) (0, v₂) =
        v₂ • ((1 + smoothTransition s₀ * (deriv φ u₀ - 1)) • deriv g r₀) := by
      have hline : HasDerivAt (g ∘ slide φ s₀)
          ((1 + smoothTransition s₀ * (deriv φ u₀ - 1)) • deriv g r₀) u₀ :=
        HasDerivAt.scomp (g₁ := g) u₀ (hg.differentiable (by simp) r₀).hasDerivAt
          (hasDerivAt_slide hφ.contDiff s₀ u₀)
      have hcomp := ((hG.differentiable (by simp) (s₀, u₀)).hasFDerivAt.comp_hasDerivAt u₀
        ((hasDerivAt_const u₀ s₀).prodMk (hasDerivAt_id u₀))).unique hline
      rw [← hcomp, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    have hv2 : ℓ (fderiv ℝ G (s₀, u₀) (0, v₂)) = 0 := congrArg Prod.snd hv
    rw [hu2, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv2
    rcases mul_eq_zero.1 hv2 with h | h
    · rw [h]; rfl
    · exact absurd h (mul_ne_zero (slide_deriv_pos (hφ.deriv_pos u₀ hu₀) s₀).ne' hℓ)
  set F' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ F (s₀, u₀)).toLinearMap
      ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.surjective_of_injective
        (LinearMap.ker_eq_bot.1 hker)⟩).toContinuousLinearEquiv
  have hF' : HasFDerivAt F (F' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s₀, u₀) := by
    have h : (F' : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ F (s₀, u₀) := ContinuousLinearMap.ext fun _ => rfl
    rw [h]
    exact (hF.differentiable (by simp) _).hasFDerivAt
  let Φ := ContDiffAt.toOpenPartialHomeomorph F hF.contDiffAt hF' (by simp)
  have hΦ : (Φ : ℝ × ℝ → ℝ × ℝ) = F := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have hp₀ : (s₀, u₀) ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  -- the inverse is smooth near `F (s₀, u₀)`
  obtain ⟨V, hV, hVopen, hVt, hinv⟩ : ∃ V : Set (ℝ × ℝ), Φ (s₀, u₀) ∈ V ∧ IsOpen V ∧
      V ⊆ Φ.target ∧ ContDiffOn ℝ ∞ Φ.symm V := by
    have hopen : IsOpen {p : ℝ × ℝ | ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
        (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ F p} :=
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ)).preimage
        (hF.continuous_fderiv (by simp))
    refine ⟨Φ.target ∩ Φ.symm ⁻¹' {p | ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
        (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ F p},
      ⟨Φ.map_source hp₀, F', ?_⟩, Φ.isOpen_inter_preimage_symm hopen, inter_subset_left,
      fun z ⟨hz, L, hL⟩ => ?_⟩
    · rw [Φ.left_inv hp₀]
      exact ContinuousLinearMap.ext fun _ => rfl
    · refine (Φ.contDiffAt_symm hz (f₀' := L) ?_ ?_).contDiffWithinAt
      · rw [hΦ, hL]
        exact (hF.differentiable (by simp) _).hasFDerivAt
      · rw [hΦ]
        exact hF.contDiffAt
  -- the field
  set w : M × ℝ → E := fun q => fderiv ℝ G (Φ.symm (q.2, ℓ (e q.1))) (1, 0) with hwdef
  set U : Set (M × ℝ) := ((chartAt H x₀).source ×ˢ univ) ∩
    (fun q => (q.2, ℓ (e q.1))) ⁻¹' V with hUdef
  have hcoord : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : M × ℝ => (q.2, ℓ (e q.1)))
      ((chartAt H x₀).source ×ˢ univ) :=
    contMDiffOn_snd.prodMk_space (ℓ.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (n := ∞)).comp contMDiffOn_fst fun q hq => hq.1))
  have hUopen : IsOpen U :=
    hcoord.continuousOn.isOpen_inter_preimage ((chartAt H x₀).open_source.prod isOpen_univ) hVopen
  have hw : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ w U := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ G p (1, 0) :=
      (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact h1.contMDiff.comp_contMDiffOn
      (hinv.contMDiffOn.comp (hcoord.mono inter_subset_left) fun q hq => hq.2)
  have hFrame : ∀ q : M × ℝ, q.1 ∈ (chartAt H x₀).source → ∀ v : E,
      tangentCoordChange I q.1 x₀ q.1 (tangentCoordChange I x₀ q.1 q.1 v) = v := by
    intro q hq v
    have h : q.1 ∈ (extChartAt I x₀).source ∩ (extChartAt I q.1).source ∩
        (extChartAt I x₀).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hq, mem_chart_source H _⟩, hq⟩
    exact (tangentCoordChange_comp (I := I) (v := v) h).trans
      (tangentCoordChange_self (by rwa [extChartAt_source]))
  have hmem : (γ r₀, s₀) ∈ U := by
    refine ⟨⟨mem_chart_source H _, trivial⟩, ?_⟩
    show (s₀, ℓ (e (γ r₀))) ∈ V
    rw [← show g r₀ = e (γ r₀) from hge hr₀ab]
    rw [hΦ] at hV
    exact hV
  refine ⟨U, hUopen.mem_nhds hmem, Φ.source ∩ {p | |slide φ p.1 p.2 - r₀| < δ},
    Φ.open_source.inter (isOpen_lt ((contDiff_slide hφ.contDiff).continuous.sub
      continuous_const).abs continuous_const), ⟨hp₀, ?_⟩,
    fun q => ((tangentCoordChange I x₀ q.1 q.1 (w q) : E), (1 : ℝ)), ?_, fun q => rfl, ?_⟩
  · show |slide φ s₀ u₀ - r₀| < δ
    rw [← hr₀def, sub_self, abs_zero]
    exact hδ
  · have h1 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun q : M × ℝ =>
        (⟨q.1, tangentCoordChange I x₀ q.1 q.1 (w q)⟩ : TangentBundle I M)) U := by
      refine ((trivializationAt E (TangentSpace I) x₀).contMDiffOn_iff ?_).2
        ⟨contMDiffOn_fst, hw.congr fun q hq => hFrame q hq.1.1 (w q)⟩
      intro q hq
      rw [Bundle.Trivialization.mem_source]
      exact hq.1.1
    have h2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        (fun q : M × ℝ => (⟨q.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_unitField.comp contMDiff_snd
    exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (h1.prodMk h2.contMDiffOn)
  · rintro s u ⟨hsrcΦ, hδ'⟩ hu hU
    have hmemI : ∀ σ, slide φ σ u ∈ Icc (-1 : ℝ) 1 := fun σ => hφ.slide_mem σ hu
    have hrab : slide φ s u ∈ Icc a b := hnear _ (hmemI s) (le_of_lt hδ')
    have hinvU : Φ.symm (s, ℓ (e (γ (slide φ s u)))) = (s, u) := by
      rw [← show g (slide φ s u) = e (γ (slide φ s u)) from hge hrab]
      have : (s, ℓ (g (slide φ s u))) = Φ (s, u) := by rw [hΦ]
      rw [this, Φ.left_inv hsrcΦ]
    have hline : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun σ => γ (slide φ σ u) :=
      hγ.comp_contMDiff
        ((contDiff_slide hφ.contDiff).comp (contDiff_id.prodMk contDiff_const)).contMDiff hmemI
    have hD : mfderiv I 𝓘(ℝ, E) e (γ (slide φ s u))
        (mfderiv 𝓘(ℝ, ℝ) I (fun σ => γ (slide φ σ u)) s (1 : ℝ)) =
        fderiv ℝ G (s, u) (1, 0) := by
      have hev : (fun σ => e (γ (slide φ σ u))) =ᶠ[𝓝 s] fun σ => G (σ, u) := by
        have : ∀ᶠ σ in 𝓝 s, |slide φ σ u - r₀| < δ :=
          (isOpen_lt (((contDiff_slide hφ.contDiff).continuous.comp
            (continuous_id.prodMk continuous_const)).sub continuous_const).abs
            continuous_const).mem_nhds hδ'
        filter_upwards [this] with σ hσ
        exact (hge (hnear _ (hmemI σ) hσ.le)).symm
      have hGline : HasDerivAt (fun σ => G (σ, u)) (fderiv ℝ G (s, u) (1, 0)) s :=
        HasFDerivAt.comp_hasDerivAt (l := G) (f := fun σ => (σ, u)) s
          (hG.differentiable (by simp) (s, u)).hasFDerivAt
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))
      have hc := mfderiv_comp s (g := e) (f := fun σ => γ (slide φ σ u)) (mdifferentiableAt_extChartAt (hchart _ hrab))
        (hline.mdifferentiableAt (by simp))
      have hc' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => e (γ (slide φ σ u))) s (1 : ℝ) =
          fderiv ℝ G (s, u) (1, 0) := by
        rw [mfderiv_eq_fderiv]
        show fderiv ℝ (fun σ => e (γ (slide φ σ u))) s (1 : ℝ) = _
        exact (fderiv_apply_one_eq_deriv).trans (hGline.congr_of_eventuallyEq hev).deriv
      rw [← hc']
      exact (DFunLike.congr_fun hc (1 : ℝ)).symm
    refine Prod.ext ?_ rfl
    show tangentCoordChange I x₀ (γ (slide φ s u)) (γ (slide φ s u))
      (fderiv ℝ G (Φ.symm (s, ℓ (e (γ (slide φ s u))))) (1, 0)) = _
    rw [hinvU, ← hD, hedef, mfderiv_extChartAt_apply (hchart _ hrab)]
    have h : γ (slide φ s u) ∈ (extChartAt I (γ (slide φ s u))).source ∩
        (extChartAt I x₀).source ∩ (extChartAt I (γ (slide φ s u))).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source H _, hchart _ hrab⟩, mem_chart_source H _⟩
    exact (tangentCoordChange_comp (I := I) h).trans
      (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source H _))

omit [I.Boundaryless] in
/-- A vector field on `M × ℝ`, of speed one in time, with the velocities of all the slid arcs. -/
theorem exists_field [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι] {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsReparam (φ i)) :
    ∃ X : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
        (fun q => (⟨q, X q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) ∧
      (∀ q, (X q).2 = (1 : ℝ)) ∧
      ∀ i, ∀ s ∈ Icc (-1 : ℝ) 2, ∀ u ∈ Icc (-1 : ℝ) 1,
        X (γ i (slide (φ i) s u), s) = velocity I (γ i) (φ i) s u := by
  let Y := Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1
  let c : ι → ℝ × ℝ → M × ℝ := fun i p => (γ i (slide (φ i) p.1 p.2), p.1)
  have hcont : ∀ i, ContinuousOn (c i) Y := fun i =>
    (((hγ i).continuousOn.comp (contDiff_slide (hφ i).contDiff).continuous.continuousOn
      fun p hp => (hφ i).slide_mem p.1 hp.2).prodMk continuousOn_fst)
  let t : (q : M × ℝ) → Set (TangentSpace (I.prod 𝓘(ℝ, ℝ)) q) := fun q =>
    {w | w.2 = (1 : ℝ) ∧ ∀ i, ∀ p ∈ Y, c i p = q → w = velocity I (γ i) (φ i) p.1 p.2}
  have ht : ∀ q, Convex ℝ (t q) := by
    intro q v hv v' hv' α β _ _ hαβ
    refine ⟨?_, fun i p hp hpq => ?_⟩
    · show α * (v.2 : ℝ) + β * (v'.2 : ℝ) = 1
      rw [hv.1, hv'.1]; linarith
    · rw [hv.2 i p hp hpq, hv'.2 i p hp hpq]
      show α • velocity I (γ i) (φ i) p.1 p.2 + β • velocity I (γ i) (φ i) p.1 p.2 = _
      rw [← add_smul, hαβ, one_smul]
  have huniq : ∀ i j, ∀ p ∈ Y, ∀ p' ∈ Y, c i p = c j p' → i = j ∧ p = p' := by
    rintro i j ⟨s, u⟩ ⟨-, hu⟩ ⟨s', u'⟩ ⟨-, hu'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change s = s' at h2
    subst h2
    obtain ⟨rfl, hsl⟩ :=
      hinj i j _ ((hφ i).slide_mem s hu) _ ((hφ j).slide_mem s hu') h1
    have hu2 : u = u' := (hφ i).injOn_slide s hu hu' hsl
    subst hu2
    exact ⟨rfl, rfl⟩
  have hloc : ∀ q₀ : M × ℝ, ∃ U ∈ 𝓝 q₀, ∃ X : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
        (fun q => (⟨q, X q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) U ∧
      ∀ q ∈ U, X q ∈ t q := by
    intro q₀
    by_cases hq₀ : ∃ i, ∃ p ∈ Y, c i p = q₀
    · obtain ⟨i₀, ⟨s₀, u₀⟩, ⟨hs₀, hu₀⟩, rfl⟩ := hq₀
      obtain ⟨U, hU, W, hWo, hW, X, hX, hX2, hXv⟩ :=
        exists_local_field (hγ i₀) (hd i₀) (hφ i₀) hu₀ s₀
      classical
      let W' : ι → Set (ℝ × ℝ) := fun i => if i = i₀ then W else ∅
      have hK : IsClosed (⋃ i, c i '' (Y \ W' i)) :=
        isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).diff
          (by simp only [W']; split_ifs; exacts [hWo, isOpen_empty])).image_of_continuousOn
          ((hcont i).mono sdiff_subset) |>.isClosed
      refine ⟨U ∩ (⋃ i, c i '' (Y \ W' i))ᶜ, Filter.inter_mem hU (hK.isOpen_compl.mem_nhds ?_), X,
        hX.mono inter_subset_left, fun q hq => ⟨hX2 q, fun i p hp hpq => ?_⟩⟩
      · rintro hmem
        obtain ⟨i, p, ⟨hp, hpW⟩, hpq⟩ := mem_iUnion.1 hmem
        obtain ⟨rfl, rfl⟩ := huniq i i₀ p hp _ ⟨hs₀, hu₀⟩ hpq
        exact hpW (by simp only [W', if_pos]; exact hW)
      · have hpW : p ∈ W' i := by
          by_contra h
          exact hq.2 (mem_iUnion.2 ⟨i, p, ⟨hp, h⟩, hpq⟩)
        simp only [W'] at hpW
        split_ifs at hpW with hi
        · subst hi
          subst hpq
          exact hXv p.1 p.2 hpW hp.2 hq.1
        · exact hpW.elim
    · have hK : IsClosed (⋃ i, c i '' Y) := isClosed_iUnion_of_finite fun i =>
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hcont i)).isClosed
      refine ⟨(⋃ i, c i '' Y)ᶜ, hK.isOpen_compl.mem_nhds fun h => hq₀ ?_,
        fun _ => ((0 : E), (1 : ℝ)), ?_, fun q hq => ?_⟩
      · obtain ⟨i, p, hp, hpq⟩ := mem_iUnion.1 h
        exact ⟨i, p, hp, hpq⟩
      · exact (contMDiff_equivTangentBundleProd_symm.comp
          ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst)).prodMk
            (contMDiff_unitField.comp contMDiff_snd))).contMDiffOn
      · exact ⟨rfl, fun i p hp hpq => (hq (mem_iUnion.2 ⟨i, p, hp, hpq⟩)).elim⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I.prod 𝓘(ℝ, ℝ))
    (TangentSpace (I.prod 𝓘(ℝ, ℝ))) (n := ⊤) t ht hloc
  exact ⟨fun q => X q, X.contMDiff, fun q => (hX q).1,
    fun i s hs u hu => (hX _).2 i (s, u) ⟨hs, hu⟩ rfl⟩

end SlideAlongArc

open SlideAlongArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The inverse of an equivalence carries orientations back. -/
private theorem orientation_map_symm_eq {ι : Type*} {e : E ≃ₗ[ℝ] E}
    {x y : _root_.Orientation ℝ E ι} (h : _root_.Orientation.map ι e x = y) :
    _root_.Orientation.map ι e.symm y = x := by
  rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
  exact h.symm

/-- Injective maps near a bijective one differ from it by equivalences of positive determinant. -/
private theorem eventually_exists_det_pos {L₀ : E →L[ℝ] E} (h₀ : Bijective L₀) :
    ∀ᶠ N : E →L[ℝ] E in 𝓝 L₀, Injective N →
      ∃ C : E ≃ₗ[ℝ] E, (∀ v, C (L₀ v) = N v) ∧ 0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
  obtain ⟨A, hA⟩ : ∃ A : E ≃L[ℝ] E, ∀ v, A v = L₀ v :=
    ⟨(LinearEquiv.ofBijective L₀.toLinearMap h₀).toContinuousLinearEquiv, fun _ => rfl⟩
  have hc : Continuous fun N : E →L[ℝ] E => (N.comp (A.symm : E →L[ℝ] E)).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have h1 : (L₀.comp (A.symm : E →L[ℝ] E)).det = 1 := by
    have h : L₀.comp (A.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun v => (hA _).symm.trans (A.apply_symm_apply v)
    rw [h]
    exact LinearMap.det_id
  have h2 : {N : E →L[ℝ] E | 0 < (N.comp (A.symm : E →L[ℝ] E)).det} ∈ 𝓝 L₀ :=
    (isOpen_lt continuous_const hc).mem_nhds (by rw [mem_setOf_eq, h1]; exact one_pos)
  filter_upwards [h2] with N hN hinj
  have hinj' : Injective N.toLinearMap := hinj
  refine ⟨A.symm.toLinearEquiv.trans (LinearEquiv.ofBijective N.toLinearMap
    ⟨hinj', LinearMap.surjective_of_injective hinj'⟩), fun v => ?_, ?_⟩
  · show N (A.symm (L₀ v)) = N v
    rw [← hA, A.symm_apply_apply]
  · have h : ((A.symm.toLinearEquiv.trans (LinearEquiv.ofBijective N.toLinearMap
        ⟨hinj', LinearMap.surjective_of_injective hinj'⟩) : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        (N.comp (A.symm : E →L[ℝ] E)).toLinearMap := LinearMap.ext fun _ => rfl
    rw [h]
    exact hN

omit [I.Boundaryless] in
/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_family {o : Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  have hloc : IsLocallyConstant fun t => o.PreservesAt o (f t) x₀ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    have hD : ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) t₀) t₀ :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf t₀) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf t₀).continuousAt h1
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have hfx₀ : f t₀ x₀ ∈ (chartAt H (f t₀ x₀)).source := mem_chart_source H (f t₀ x₀)
    have hD₀ : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) t₀ t₀ = mfderiv I I (f t₀) x₀ := by
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
      refine key.trans ?_
      ext v
      have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h2 : ∀ u, tangentCoordChange I (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
        tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
      exact (h2 _).trans (congrArg (mfderiv I I (f t₀) x₀) h1)
    have hD' := hD.tendsto
    rw [hD₀] at hD'
    have h3 := hD'.eventually
      (eventually_exists_det_pos (E := E) (L₀ := mfderiv I I (f t₀) x₀) (hbij t₀))
    have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H (f t₀ x₀)).source :=
      hc.eventually ((chartAt H (f t₀ x₀)).open_source.mem_nhds hfx₀)
    have h7 := hc.eventually (o.locally_const (f t₀ x₀))
    filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
    obtain ⟨B', hB', hB'o⟩ := ht7
    let N : E →L[ℝ] E := inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₀ t
    have hDx : ∀ v, inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
        B' (mfderiv I I (f t) x₀ v) := by
      intro v
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
      have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h9 : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I (f t) x₀) t₀ t v =
          tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
            (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
        congrArg (fun L : E →L[ℝ] E => L v) key
      rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I (f t) x₀ v)]
      exact congrArg (fun u => tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
        (mfderiv I I (f t) x₀ u)) h8
    obtain ⟨C, hC, hdet⟩ := ht3 fun v w h =>
      (hbij t).injective (B'.injective ((hDx v).symm.trans (h.trans (hDx w))))
    let o₁ : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)) := o.toFun (f t₀ x₀)
    have hCo := (_root_.Orientation.map_eq_iff_det_pos (M := E) o₁ C
      (Fintype.card_fin _)).2 hdet
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t₀ x₀)) N :=
        CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B'.symm
          (by rw [_root_.Orientation.map_refl]; rfl) (orientation_map_symm_eq (E := E) hB'o) h
          fun v => (B'.symm_apply_eq.2 (hDx v)).symm
      exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C
        (by rw [_root_.Orientation.map_refl]; rfl) hCo h' fun v => (hC v).symm
    · have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t₀ x₀)) N :=
        CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C.symm
          (by rw [_root_.Orientation.map_refl]; rfl) (orientation_map_symm_eq (E := E) hCo) h
          fun v => (C.symm_apply_eq.2 (hC v).symm).symm
      exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B'
        (by rw [_root_.Orientation.map_refl]; rfl) hB'o h' hDx
  exact Eq.mp (hloc.apply_eq_of_preconnectedSpace t₀ t) h₀

/-- **The slide as a family.** Finitely many disjoint embedded arcs of a closed manifold are slid
along themselves by a smooth family of diffeomorphisms, the identity at the time `0`. -/
theorem exists_diffeotopy_slide [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι]
    {γ : ι → ℝ → M} (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv (φ i) t)
    (hφ₀ : ∀ i, φ i (-1) = -1) (hφ₁ : ∀ i, φ i 1 = 1) :
    ∃ D : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => D p.1 p.2) ∧
      (∀ x, D 0 x = x) ∧ (∀ (o : Orientation I M) s, o.Preserves o (D s)) ∧
      ∀ i s, ∀ t ∈ Icc (-1 : ℝ) 1,
        D s (γ i t) = γ i (slide (φ i) (smoothTransition s) t) := by
  obtain ⟨X, hX, hX2, hXv⟩ := exists_field hγ hd hinj
    fun i => ⟨hφ i, hφ' i, hφ₀ i, hφ₁ i⟩
  set v : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q := fun q => cutoff q.2 • X q with hvdef
  have hcut : ContDiff ℝ ∞ cutoff :=
    (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hv : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun q => (⟨q, v q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    (hcut.contMDiff.comp contMDiff_snd).smul_section hX
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, horbit⟩ := exists_contMDiff_flow hv
    (K := (univ : Set M) ×ˢ Icc (-2 : ℝ) 3) (isCompact_univ.prod isCompact_Icc)
    (fun q _ => BoundarylessManifold.isInteriorPoint) fun q hq => by
      have hq2 : q.2 < -2 ∨ 3 < q.2 := by
        by_contra h
        push Not at h
        exact hq ⟨trivial, h.1, h.2⟩
      have : cutoff q.2 = 0 := by
        rcases hq2 with h | h
        · rw [cutoff, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
        · rw [cutoff, smoothTransition.zero_of_nonpos (x := 3 - q.2) (by linarith), mul_zero]
      simp [v, this]
  -- the time runs at speed one on `[0, 1]`
  have htime : ∀ (q : M × ℝ) (t : ℝ), q.2 ∈ Icc (0 : ℝ) 1 → q.2 + t ∈ Icc (0 : ℝ) 1 →
      (Θ t q).2 = q.2 + t := by
    intro q t hq hqt
    have hy : ∀ u, HasDerivAt (fun u => (Θ u q).2) (cutoff (Θ u q).2) u := by
      intro u
      have h := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (Θ u q)).comp u (hint q u)
      have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => (Θ u q).2) u
          ((1 : ℝ →L[ℝ] ℝ).smulRight (cutoff (Θ u q).2)) :=
        h.congr_mfderiv (ContinuousLinearMap.ext_ring (by
          show (1 : ℝ) * (cutoff (Θ u q).2 * (X (Θ u q)).2) = (1 : ℝ) * cutoff (Θ u q).2
          rw [hX2, mul_one]))
      have h'' : HasFDerivAt (fun u => (Θ u q).2)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (cutoff (Θ u q).2)) u := hasMFDerivAt_iff_hasFDerivAt.1 h'
      exact h''.hasDerivAt.congr_deriv (by simp)
    have h := eq_add_of_hasDerivAt_cutoff hy (t := t)
    simp only [h0] at h
    exact h hq hqt
  -- the diffeomorphisms of the times in `[0, 1]`
  have hsmooth : ∀ g : ℝ × M → ℝ × (M × ℝ), ContMDiff (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞ g →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p => (Θ (g p).1 (g p).2).1 :=
    fun g hg => contMDiff_fst.comp (hΘ.comp hg)
  have hfwd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      fun p : ℝ × M => (Θ (smoothTransition p.1) (p.2, (0 : ℝ))).1 :=
    hsmooth (fun p => (smoothTransition p.1, (p.2, (0 : ℝ))))
      ((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_snd.prodMk contMDiff_const))
  have hbwd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      fun p : ℝ × M => (Θ (-smoothTransition p.1) (p.2, smoothTransition p.1)).1 :=
    hsmooth (fun p => (-smoothTransition p.1, (p.2, smoothTransition p.1)))
      ((smoothTransition.contDiff.neg.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_snd.prodMk (smoothTransition.contDiff.contMDiff.comp contMDiff_fst)))
  have hT : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hleft : ∀ s x, (Θ (-smoothTransition s)
      ((Θ (smoothTransition s) (x, 0)).1, smoothTransition s)).1 = x := by
    intro s x
    have h := htime (x, 0) (smoothTransition s) ⟨le_rfl, zero_le_one⟩
      (by simpa using hT s)
    rw [zero_add] at h
    have heq : ((Θ (smoothTransition s) (x, 0)).1, smoothTransition s) =
        Θ (smoothTransition s) (x, 0) := Prod.ext rfl h.symm
    rw [heq, ← hadd, neg_add_cancel, h0]
  have hright : ∀ s x, (Θ (smoothTransition s)
      ((Θ (-smoothTransition s) (x, smoothTransition s)).1, 0)).1 = x := by
    intro s x
    have h := htime (x, smoothTransition s) (-smoothTransition s) (hT s) (by simp)
    rw [add_neg_cancel] at h
    have heq : ((Θ (-smoothTransition s) (x, smoothTransition s)).1, (0 : ℝ)) =
        Θ (-smoothTransition s) (x, smoothTransition s) := Prod.ext rfl h.symm
    rw [heq, ← hadd, add_neg_cancel, h0]
  let D : ℝ → M ≃ₘ⟮I, I⟯ M := fun s =>
    { toFun := fun x => (Θ (smoothTransition s) (x, 0)).1
      invFun := fun x => (Θ (-smoothTransition s) (x, smoothTransition s)).1
      left_inv := hleft s
      right_inv := hright s
      contMDiff_toFun := hfwd.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hbwd.comp (contMDiff_const.prodMk contMDiff_id) }
  have hD₀ : ∀ y, D 0 y = y := fun y => by
    show (Θ (smoothTransition 0) (y, 0)).1 = y
    rw [smoothTransition.zero_of_nonpos le_rfl, h0]
  refine ⟨D, hfwd, hD₀, fun o τ => ?_, fun i τ t ht => ?_⟩
  · intro x
    refine preservesAt_of_family (f := fun s => D s) (t₀ := 0)
      (fun s => (hfwd.of_le (by simp)).contMDiffAt)
      (fun s => (((D s).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective) ?_ τ
    have hid : D 0 = Diffeomorph.refl I M ∞ := Diffeomorph.ext hD₀
    rw [hid]
    exact Orientation.preserves_diffeomorph_refl o x
  · have hcurve : IsMIntegralCurveOn (fun s => (γ i (slide (φ i) s t), s)) v (Ioo (-1 : ℝ) 2) := by
      intro s hs
      have hsI : s ∈ Icc (-1 : ℝ) 2 := ⟨hs.1.le, hs.2.le⟩
      have hline : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun σ => γ i (slide (φ i) σ t) :=
        (hγ i).comp_contMDiff
          ((contDiff_slide (hφ i)).comp (contDiff_id.prodMk contDiff_const)).contMDiff
          fun σ => (IsReparam.mk (hφ i) (hφ' i) (hφ₀ i) (hφ₁ i)).slide_mem σ ht
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      refine ((hline.mdifferentiableAt (by simp)).prodMk mdifferentiableAt_id).hasMFDerivAt.congr_mfderiv ?_
      rw [(hline.mdifferentiableAt (by simp)).mfderiv_prod mdifferentiableAt_id]
      refine ContinuousLinearMap.ext_ring ?_
      rw [mfderiv_id]
      show _ = (1 : ℝ) • cutoff s • X (γ i (slide (φ i) s t), s)
      rw [cutoff_eq_one hsI, one_smul, one_smul, hXv i s hsI t ht]
      rfl
    have h := horbit _ (-1) 2 ⟨by norm_num, by norm_num⟩ hcurve (smoothTransition τ)
      ⟨by linarith [(hT τ).1], by linarith [(hT τ).2]⟩
    simp only [slide_zero] at h
    show (Θ (smoothTransition τ) (γ i t, 0)).1 = _
    rw [← h]

/-- **Sliding along arcs.** Finitely many disjoint embedded arcs of a closed manifold are slid
along themselves, by reparametrisations fixing their ends, by one diffeomorphism of the manifold,
which preserves every orientation. -/
theorem exists_diffeomorph_slide [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι]
    {γ : ι → ℝ → M} (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv (φ i) t)
    (hφ₀ : ∀ i, φ i (-1) = -1) (hφ₁ : ∀ i, φ i 1 = 1) :
    ∃ f : M ≃ₘ⟮I, I⟯ M, (∀ o : Orientation I M, o.Preserves o f) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, f (γ i t) = γ i (φ i t) := by
  obtain ⟨D, -, -, hor, hD⟩ := exists_diffeotopy_slide hγ hd hinj hφ hφ' hφ₀ hφ₁
  refine ⟨D 1, fun o => hor o 1, fun i t ht => ?_⟩
  rw [hD i 1 t ht, smoothTransition.one_of_one_le le_rfl, slide_one]

end Manifold
