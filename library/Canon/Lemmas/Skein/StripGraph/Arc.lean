/-
Smooth arcs of a surface with straight ends.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Skein.StripGraph.SmoothLoops
import Canon.Lemmas.Skein.Wall.WallSard
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth arcs between two points of the boundary of a domain

Let `U` be a connected open subset of a surface and let two coordinate systems be centred at two
points `p`, `q` outside `U`, in each of which `U` is the left half plane.  Then `p` and `q` are
joined by an embedded arc which runs in `U`, is regular at each of its inner points and is the
radius `[-δ, 0]` of the coordinates near either end.

The arc starts as the radius at `p`; a diffeomorphism with compact support in `U` carries a
point of this radius near `q`; where it first crosses, transversally, a small circle around `q`
it is continued inside that circle as a graph over the distance from `q`.

## Main results

* `Skein.exists_radial_tail`: the continuation inside the circle.
* `Skein.exists_isArc_straight_ends`: the arc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Skein

/-- A curve of the left half plane parametrised by its distance from the origin, given near the
distance `r`, continues down to the origin, again parametrised by the distance, and reaches it
along the negative real axis. -/
theorem exists_radial_tail {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) {w : ℝ → ℂ}
    (hw : ContDiffOn ℝ ∞ w (Ioo (r - ε) (r + ε)))
    (hn : ∀ ρ ∈ Ioo (r - ε) (r + ε), ‖w ρ‖ = ρ)
    (hre : ∀ ρ ∈ Ioo (r - ε) (r + ε), (w ρ).re < 0) :
    ∃ v : ℝ → ℂ, ContDiffOn ℝ ∞ v (Iio (r + ε)) ∧ (∀ ρ < r + ε, ‖v ρ‖ = |ρ|) ∧
      (∀ ρ, 0 < ρ → ρ < r + ε → (v ρ).re < 0) ∧ (∀ ρ < r + ε, deriv v ρ ≠ 0) ∧
      (∀ ρ ∈ Ioo (r - ε / 4) (r + ε), v ρ = w ρ) ∧ ∀ ρ < r - ε / 2, v ρ = -(ρ : ℂ) := by
  -- the slope, cut off below `r`
  let χ : ℝ → ℝ := fun ρ => Real.smoothTransition ((ρ - (r - ε / 2)) / (ε / 4))
  let M : ℝ → ℝ := fun ρ => if r - ε < ρ then χ ρ * ((w ρ).im / (w ρ).re) else 0
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ ρ, ρ ≤ r - ε / 2 → χ ρ = 0 := fun ρ hρ =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hM0 : ∀ ρ, ρ < r - ε / 2 → M ρ = 0 := fun ρ hρ => by
    simp only [M]
    split_ifs
    · rw [hχ0 ρ hρ.le, zero_mul]
    · rfl
  have hMs : ∀ ρ < r + ε, ContDiffAt ℝ ∞ M ρ := by
    intro ρ hρ
    rcases lt_or_ge (r - ε) ρ with h | h
    · have h1 : ContDiffAt ℝ ∞ w ρ := hw.contDiffAt (Ioo_mem_nhds h hρ)
      have h2 : ContDiffAt ℝ ∞ (fun ρ => χ ρ * ((w ρ).im / (w ρ).re)) ρ :=
        hχ.contDiffAt.mul ((Complex.imCLM.contDiff.contDiffAt.comp ρ h1).div
          (Complex.reCLM.contDiff.contDiffAt.comp ρ h1) (hre ρ ⟨h, hρ⟩).ne)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with x hx
      exact if_pos hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show ρ < r - ε / 2 by linarith)] with x hx
      exact hM0 x hx
  let v : ℝ → ℂ := fun ρ =>
    ((-ρ / Real.sqrt (1 + M ρ ^ 2) : ℝ) : ℂ) * (1 + (M ρ : ℂ) * Complex.I)
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have hsq : ∀ x : ℝ, 0 < Real.sqrt (1 + x ^ 2) := fun x => Real.sqrt_pos.2 (hpos x)
  have hnorm : ∀ ρ, ‖v ρ‖ = |ρ| := fun ρ => by
    have h1 : ‖(1 : ℂ) + (M ρ : ℂ) * Complex.I‖ = Real.sqrt (1 + M ρ ^ 2) := by
      simpa using Complex.norm_add_mul_I 1 (M ρ)
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, h1,
      abs_of_pos (hsq _), div_mul_cancel₀ _ (hsq (M ρ)).ne']
  have hvs : ContDiffOn ℝ ∞ v (Iio (r + ε)) := fun ρ hρ => by
    have h1 : ContDiffAt ℝ ∞ (fun ρ => -ρ / Real.sqrt (1 + M ρ ^ 2)) ρ :=
      contDiffAt_id.neg.div ((contDiffAt_const.add ((hMs ρ hρ).pow 2)).sqrt (hpos _).ne')
        (hsq _).ne'
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ h1).mul (contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (hMs ρ hρ)).mul
        contDiffAt_const))).contDiffWithinAt
  have hlin : ∀ ρ < r - ε / 2, v ρ = -(ρ : ℂ) := fun ρ hρ => by
    simp [v, hM0 ρ hρ]
  refine ⟨v, hvs, fun ρ _ => hnorm ρ, fun ρ h0 _ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, hlin⟩
  · have : (v ρ).re = -ρ / Real.sqrt (1 + M ρ ^ 2) := by simp [v]
    rw [this]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h0) (hsq _)
  · rcases lt_or_ge ρ (r - ε / 2) with h | h
    · have hev : v =ᶠ[𝓝 ρ] fun x : ℝ => -(x : ℂ) := by
        filter_upwards [gt_mem_nhds h] with x hx
        exact hlin x hx
      have hd : HasDerivAt (fun x : ℝ => -(x : ℂ)) (-1) ρ := by
        simpa using (hasDerivAt_id' ρ).ofReal_comp.fun_neg
      rw [hev.deriv_eq, hd.deriv]
      simp
    · intro h0
      have hρ0 : 0 < ρ := by linarith
      have hd : DifferentiableAt ℝ v ρ :=
        (hvs.contDiffAt (Iio_mem_nhds hρ)).differentiableAt (by simp)
      have h1 : HasDerivAt (fun x => ‖v x‖ ^ 2) 0 ρ := by
        have := hd.hasDerivAt.norm_sq
        rwa [h0, inner_zero_right, mul_zero] at this
      have h2 : HasDerivAt (fun x => ‖v x‖ ^ 2) (2 * ρ) ρ := by
        simpa [hnorm, sq_abs] using hasDerivAt_pow 2 ρ
      linarith [h1.unique h2]
  · have hmem : ρ ∈ Ioo (r - ε) (r + ε) := ⟨by linarith [hρ.1], hρ.2⟩
    have hχ1 : χ ρ = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by linarith)]
      linarith [hρ.1])
    have hMρ : M ρ = (w ρ).im / (w ρ).re := by
      simp only [M, if_pos hmem.1, hχ1, one_mul]
    have hrho : ρ = -(w ρ).re * Real.sqrt (1 + M ρ ^ 2) := by
      have h1 : Real.sqrt ((w ρ).re ^ 2 + (w ρ).im ^ 2) = ρ := by
        rw [← Complex.norm_eq_sqrt_sq_add_sq]; exact hn ρ hmem
      conv_lhs => rw [← h1]
      rw [show (w ρ).re ^ 2 + (w ρ).im ^ 2 = (-(w ρ).re) ^ 2 * (1 + M ρ ^ 2) by
        rw [hMρ]
        have := (hre ρ hmem).ne
        field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hre ρ hmem])]
    have hcoef : -ρ / Real.sqrt (1 + M ρ ^ 2) = (w ρ).re := by
      rw [div_eq_iff (hsq _).ne']
      linarith
    simp only [v, hcoef]
    rw [hMρ]
    apply Complex.ext <;> simp
    field_simp [(hre ρ hmem).ne]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A connected open neighbourhood of two points of a connected open set of a surface with
compact closure in the set. -/
theorem exists_connected_nhds_of_mem {U : Set F} (hU : IsOpen U) (hUc : IsPreconnected U)
    {x y : F} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ W : Set F, IsOpen W ∧ IsPreconnected W ∧ x ∈ W ∧ y ∈ W ∧
      IsCompact (closure W) ∧ closure W ⊆ U := by
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) F
  have : LocallyConnectedSpace F := inferInstance
  obtain ⟨γ, hγ⟩ := ((hU.isConnected_iff_isPathConnected).1 ⟨⟨x, hx⟩, hUc⟩).joinedIn x hx y hy
  set S := range γ
  have hS : IsCompact S := isCompact_range γ.continuous
  have hSU : S ⊆ U := range_subset_iff.2 hγ
  have hV : ∀ z ∈ S, ∃ V : Set F, IsOpen V ∧ z ∈ V ∧ IsPreconnected V ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ V ⊆ K := by
    intro z hz
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (hU.mem_nhds (hSU hz))
    obtain ⟨V, ⟨hVo, hzV, hVc⟩, hVK⟩ :=
      (LocallyConnectedSpace.open_connected_basis z).mem_iff.1 hK
    exact ⟨V, hVo, hzV, hVc.isPreconnected, K, hKc, hKU, hVK⟩
  choose! V hVo hzV hVc K hK hKU hVK using hV
  obtain ⟨s, hsS, hs⟩ := hS.elim_nhds_subcover V fun z hz => (hVo z hz).mem_nhds (hzV z hz)
  have hsub : S ⊆ ⋃ z ∈ s, V z := hs
  have hcl : closure (⋃ z ∈ s, V z) ⊆ ⋃ z ∈ s, K z :=
    closure_minimal (iUnion₂_mono fun z hz => hVK z (hsS z hz))
      (isClosed_biUnion_finset fun z hz => (hK z (hsS z hz)).isClosed)
  refine ⟨⋃ z ∈ s, V z, isOpen_biUnion fun z hz => hVo z (hsS z hz), ?_,
    hsub ⟨0, γ.source⟩, hsub ⟨1, γ.target⟩,
    (s.finite_toSet.isCompact_biUnion fun z hz => hK z (hsS z hz)).of_isClosed_subset
      isClosed_closure hcl, hcl.trans (iUnion₂_subset fun z hz => hKU z (hsS z hz))⟩
  refine isPreconnected_of_forall x fun w hw => ?_
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
  exact ⟨S ∪ V z, union_subset hsub (subset_biUnion_of_mem (u := V) hz), Or.inl ⟨0, γ.source⟩,
    Or.inr hwz, (isConnected_range γ.continuous).isPreconnected.union z (hsS z hz)
      (hzV z (hsS z hz)) (hVc z (hsS z hz))⟩

/-- **An arc with straight ends.**  Two points outside a connected open set `U`, with
coordinates in which `U` is the left half plane, are joined by an arc of `U` which is regular
inside and is the negative real axis near either end. -/
theorem exists_isArc_straight_ends {U : Set F} (hU : IsOpen U) (hUc : IsPreconnected U)
    {e f : OpenPartialHomeomorph F ℂ}
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target)
    (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hf' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ f.symm f.target)
    (h0e : (0 : ℂ) ∈ e.target) (h0f : (0 : ℂ) ∈ f.target)
    (hsideE : ∀ z ∈ e.target, e.symm z ∈ U ↔ z.re < 0)
    (hsideF : ∀ z ∈ f.target, f.symm z ∈ U ↔ z.re < 0) (hne : e.symm 0 ≠ f.symm 0) :
    ∃ A : Set F, Jordan.IsArc A (e.symm 0) (f.symm 0) ∧ A ⊆ U ∪ {e.symm 0, f.symm 0} ∧
      (∀ y ∈ A, y ∈ U → IsLocalArc (𝓡 2) A y) ∧ ∃ δ > 0, ball (0 : ℂ) δ ⊆ e.target ∧
        ball (0 : ℂ) δ ⊆ f.target ∧
        A ∩ e.symm '' ball 0 δ = e.symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-δ) 0) ∧
        A ∩ f.symm '' ball 0 δ = f.symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-δ) 0) := by
  -- a radius at which the coordinates see separate parts of the surface
  obtain ⟨δ, hδ, hδe, hδf, hdisj⟩ : ∃ δ > 0, closedBall (0 : ℂ) δ ⊆ e.target ∧
      closedBall (0 : ℂ) δ ⊆ f.target ∧
      Disjoint (e.symm '' closedBall 0 δ) (f.symm '' closedBall 0 δ) := by
    obtain ⟨O, O', hO, hO', hp, hq, hOO⟩ := t2_separation hne
    obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((e.isOpen_inter_preimage_symm hO).mem_nhds ⟨h0e, hp⟩)
      ((f.isOpen_inter_preimage_symm hO').mem_nhds ⟨h0f, hq⟩))
    exact ⟨δ, hδ, fun z hz => (hball hz).1.1, fun z hz => (hball hz).2.1,
      hOO.mono (image_subset_iff.2 fun z hz => (hball hz).1.2)
        (image_subset_iff.2 fun z hz => (hball hz).2.2)⟩
  have hreal : ∀ {t : ℝ}, |t| ≤ δ → -(t : ℂ) ∈ closedBall (0 : ℂ) δ := fun {t} ht => by
    simpa using ht
  set x₀ := e.symm (-((δ / 2 : ℝ) : ℂ))
  set y₀ := f.symm (-((δ / 4 : ℝ) : ℂ))
  have habs : ∀ {t : ℝ}, 0 ≤ t → t ≤ δ → |t| ≤ δ := fun {t} h h' => by rwa [abs_of_nonneg h]
  have hx₀ : x₀ ∈ U := (hsideE _ (hδe (hreal (habs (by linarith) (by linarith))))).2
    (by simp only [Complex.neg_re, Complex.ofReal_re]; linarith)
  have hy₀ : y₀ ∈ U := (hsideF _ (hδf (hreal (habs (by linarith) (by linarith))))).2
    (by simp only [Complex.neg_re, Complex.ofReal_re]; linarith)
  obtain ⟨W, hWo, hWc, hxW, hyW, hWK, hWU⟩ := exists_connected_nhds_of_mem hU hUc hx₀ hy₀
  obtain ⟨Φ, hΦx, hΦW, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (by rw [finrank_euclideanSpace_fin]; norm_num) hWo hWc
    (fun x _ => BoundarylessManifold.isInteriorPoint) (ι := Unit) (x := fun _ => x₀)
    (y := fun _ => y₀) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (fun _ => hxW) fun _ => hyW
  have hΦU : ∀ x, Φ x ∈ U ↔ x ∈ U := by
    intro x
    by_cases hxW : x ∈ W
    · refine iff_of_true ?_ (hWU (subset_closure hxW))
      by_contra h
      have h1 : Φ x ∉ W := fun hW => h (hWU (subset_closure hW))
      exact h1 (by rw [Φ.injective (hΦW (Φ x) h1)]; exact hxW)
    · rw [hΦW x hxW]
  -- the radius at `p`, moved
  set γ : ℝ → F := fun t => Φ (e.symm (-(t : ℂ)))
  have hmem : ∀ {t : ℝ}, t ∈ Ioo (-δ) δ → -(t : ℂ) ∈ e.target := fun {t} ht =>
    hδe (hreal (abs_le.2 ⟨ht.1.le, ht.2.le⟩))
  have hγs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo (-δ) δ) :=
    Φ.contMDiff.comp_contMDiffOn (he'.comp
      (Complex.ofRealCLM.contDiff.neg.contMDiff.contMDiffOn) fun t ht => hmem ht)
  have hγi : InjOn γ (Ioo (-δ) δ) := fun s hs t ht h => by
    simpa using e.symm.injOn (hmem hs) (hmem ht) (Φ.injective h)
  have hγd : ∀ t ∈ Ioo (-δ) δ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0 := by
    intro t ht h
    have hγm := (hγs.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
    have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => e (Φ.symm x)) (γ t) := by
      refine (he.contMDiffAt (e.open_source.mem_nhds ?_)).comp _ (Φ.symm.contMDiff _)
      simp only [γ, Φ.symm_apply_apply]
      exact e.map_target (hmem ht)
    have hcomp : ((fun x => e (Φ.symm x)) ∘ γ) =ᶠ[𝓝 t] fun s : ℝ => -(s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [Function.comp, γ, Φ.symm_apply_apply]
      exact e.right_inv (hmem hs)
    have h1 := mfderiv_comp t (hinv.mdifferentiableAt (by simp)) hγm
    rw [h, hcomp.mfderiv_eq, mfderiv_eq_fderiv] at h1
    have h2 := DFunLike.congr_fun h1 (1 : ℝ)
    have h3 : HasFDerivAt (fun s : ℝ => -(s : ℂ)) (-Complex.ofRealCLM) t :=
      Complex.ofRealCLM.hasFDerivAt.fun_neg
    rw [h3.fderiv] at h2
    simp at h2
    have h4 : (-Complex.ofRealCLM) (1 : ℝ) = (0 : ℂ) := h2
    simp at h4
  have hγU : ∀ t ∈ Ioo (-δ) δ, γ t ∈ U ↔ 0 < t := fun t ht => by
    rw [hΦU, hsideE _ (hmem ht)]
    simp
  obtain ⟨δ₁, hδ₁, hδ₁δ, hstraight⟩ : ∃ δ₁ > 0, δ₁ ≤ δ ∧
      ∀ z ∈ ball (0 : ℂ) δ₁, Φ (e.symm z) = e.symm z := by
    have hpW : e.symm 0 ∈ (closure W)ᶜ := fun h =>
      lt_irrefl (0 : ℝ) (by simpa using (hsideE 0 h0e).1 (hWU h))
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1
      ((e.continuousAt_symm h0e).preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hpW))
    exact ⟨min δ₁ δ, lt_min hδ₁ hδ, min_le_right _ _, fun z hz => hΦW _ fun h =>
      hball (ball_subset_ball (min_le_left _ _) hz) (subset_closure h)⟩
  have hγ₀ : γ 0 = e.symm 0 := by
    simpa [γ] using hstraight 0 (mem_ball_self hδ₁)
  have hγend : γ (δ / 2) = y₀ := hΦx ()
  -- a regular radius at `q`
  set T := Ioo (-δ) δ ∩ γ ⁻¹' (f.source ∩ f ⁻¹' ball 0 δ)
  have hTo : IsOpen T := hγs.continuousOn.isOpen_inter_preimage isOpen_Ioo
    (f.isOpen_inter_preimage isOpen_ball)
  set h : ℝ → ℝ := fun t => ‖f (γ t)‖ ^ 2
  have hfγ : ∀ t ∈ T, ContDiffAt ℝ ∞ (fun t => f (γ t)) t := fun t ht =>
    contMDiffAt_iff_contDiffAt.1 ((hf.contMDiffAt (f.open_source.mem_nhds ht.2.1)).comp t
      (hγs.contMDiffAt (isOpen_Ioo.mem_nhds ht.1)))
  have hhs : ∀ t ∈ T, ContDiffAt ℝ ∞ h t := fun t ht => (hfγ t ht).norm_sq ℝ
  obtain ⟨r, hr4, hr2, hreg⟩ : ∃ r, δ / 4 < r ∧ r < δ / 2 ∧
      ∀ t ∈ T, h t = r ^ 2 → deriv h t ≠ 0 := by
    have hae := Skein.KRel.ae_forall_deriv_add_mul_ne_zero (x := h) (f := fun _ => (-1 : ℝ))
      (O := T) (fun t ht => (hhs t ht).differentiableAt (by simp))
      (fun _ _ => differentiableAt_const _) fun _ _ => by norm_num
    have hne : (MeasureTheory.volume (Ioo ((δ / 4) ^ 2) ((δ / 2) ^ 2))) ≠ 0 := by
      rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le]
      nlinarith
    obtain ⟨w, hwI, hw⟩ : ∃ w ∈ Ioo ((δ / 4) ^ 2) ((δ / 2) ^ 2), ∀ s ∈ T, h s + w * -1 = 0 →
        deriv (fun t => h t + w * -1) s ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hne (MeasureTheory.measure_mono_null (fun w hw => ?_) hae)
      obtain ⟨s, hs, hs0, hsd⟩ := hno w hw
      exact fun hall => hall s hs hs0 hsd
    have hw0 : 0 ≤ w := (sq_nonneg _).trans hwI.1.le
    refine ⟨Real.sqrt w, (Real.lt_sqrt (by linarith)).2 hwI.1,
      (Real.sqrt_lt' (by linarith)).2 hwI.2, fun t ht htr => ?_⟩
    rw [Real.sq_sqrt hw0] at htr
    have := hw t ht (by linarith)
    rwa [deriv_add_const] at this
  -- the first point of the moved radius in the closed disc of radius `r`
  have hball_r : f.symm '' closedBall 0 r ⊆ f.symm '' closedBall 0 δ :=
    image_mono (closedBall_subset_closedBall (by linarith))
  have hrT : closedBall (0 : ℂ) r ⊆ f.target :=
    (closedBall_subset_closedBall (by linarith)).trans hδf
  set S := Icc 0 (δ / 2) ∩ γ ⁻¹' (f.symm '' closedBall 0 r)
  have hIcc : Icc 0 (δ / 2) ⊆ Ioo (-δ) δ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγc : ContinuousOn γ (Icc 0 (δ / 2)) := hγs.continuousOn.mono hIcc
  have hScl : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hγc.preimage_isClosed_of_isClosed isClosed_Icc
      ((isCompact_closedBall _ _).image_of_continuousOn
        (f.continuousOn_symm.mono hrT)).isClosed) inter_subset_left
  have hend : δ / 2 ∈ S := ⟨right_mem_Icc.2 (by linarith),
    ⟨-((δ / 4 : ℝ) : ℂ), by simp [abs_of_pos hδ]; linarith, hγend.symm⟩⟩
  obtain ⟨ts, hts, htsle⟩ := hScl.exists_isLeast ⟨_, hend⟩
  have hSnorm : ∀ t ∈ S, t ∈ T ∧ ‖f (γ t)‖ ≤ r := by
    rintro t ⟨ht, z, hz, hzt⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    have hfz : f (γ t) = z := hzt ▸ f.right_inv (hrT hz)
    exact ⟨⟨hIcc ht, hzt ▸ f.map_target (hrT hz),
      by rw [mem_preimage, hfz, mem_ball_zero_iff]; linarith⟩, hfz.symm ▸ hz'⟩
  have hts0 : 0 < ts := by
    refine lt_of_le_of_ne hts.1.1 fun he0 => ?_
    have h2 : γ ts ∈ f.symm '' closedBall 0 δ := hball_r hts.2
    rw [← he0, hγ₀] at h2
    exact Set.disjoint_left.1 hdisj ⟨0, mem_closedBall_self hδ.le, rfl⟩ h2
  have hbefore : ∀ t ∈ T, 0 ≤ t → t < ts → r < ‖f (γ t)‖ := by
    intro t ht ht0 htt
    by_contra hle
    exact not_le.2 htt (htsle ⟨⟨ht0, by linarith [hts.1.2]⟩,
      ⟨f (γ t), mem_closedBall_zero_iff.2 (not_lt.1 hle), f.left_inv ht.2.1⟩⟩)
  obtain ⟨htsT, htsr⟩ := hSnorm ts hts
  have hnorm_ts : ‖f (γ ts)‖ = r := by
    refine le_antisymm htsr (ge_of_tendsto
      ((((hfγ ts htsT).continuousAt).norm).mono_left (nhdsWithin_le_nhds (s := Iio ts))) ?_)
    filter_upwards [inter_mem_nhdsWithin (Iio ts)
      (Filter.inter_mem (hTo.mem_nhds htsT) (lt_mem_nhds hts0))] with t ht
    exact (hbefore t ht.2.1 ht.2.2.le ht.1).le
  have hd : deriv h ts < 0 := by
    refine lt_of_le_of_ne ?_ (hreg ts htsT (by simp [h, hnorm_ts]))
    have hD := ((hhs ts htsT).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt (s := Iio ts)
    have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hD
    rw [sdiff_singleton_eq_self (by simp : ts ∉ Iio ts)] at hsl
    refine le_of_tendsto hsl ?_
    filter_upwards [inter_mem_nhdsWithin (Iio ts)
      (Filter.inter_mem (hTo.mem_nhds htsT) (lt_mem_nhds hts0))] with t ht
    have h1 := hbefore t ht.2.1 ht.2.2.le ht.1
    rw [slope_def_field]
    refine div_nonpos_of_nonneg_of_nonpos ?_ (by linarith [show t < ts from ht.1])
    simp only [h, hnorm_ts]
    have : 0 ≤ r := by linarith
    nlinarith
  -- the parameter as a function of the distance from `q`
  set g : ℝ → ℝ := fun t => ‖f (γ t)‖
  have hr0 : 0 < r := by linarith
  have hgs : ∀ t ∈ T, f (γ t) ≠ 0 → ContDiffAt ℝ ∞ g t := fun t ht h0 =>
    (hfγ t ht).norm ℝ h0
  have hne0 : f (γ ts) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm_ts]; exact hr0.ne')
  have hgd : HasDerivAt g (deriv g ts) ts :=
    ((hgs ts htsT hne0).differentiableAt (by simp)).hasDerivAt
  have hgd0 : deriv g ts < 0 := by
    have h1 : deriv h ts = 2 * g ts * deriv g ts := by
      have := (hgd.pow 2).deriv
      simpa [h, g, Pi.pow_def] using this
    rw [h1, show g ts = r from hnorm_ts] at hd
    nlinarith
  let K : ℝ ≃L[ℝ] ℝ :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ) (Units.mk0 (deriv g ts) hgd0.ne)
  have hgF : HasFDerivAt g (K : ℝ →L[ℝ] ℝ) ts := by
    refine hgd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [K]
  set G := (hgs ts htsT hne0).toOpenPartialHomeomorph g hgF (by simp)
  have hGcoe : (G : ℝ → ℝ) = g := rfl
  -- an interval on which the distance decreases
  obtain ⟨η, hη, hηsub⟩ : ∃ η > 0, Icc (ts - η) (ts + η) ⊆
      (G.source ∩ T ∩ Ioi 0) ∩ {t | ContDiffAt ℝ ∞ g t ∧ deriv g t < 0} := by
    have hcont : ContinuousAt (deriv g) ts :=
      (((hgs ts htsT hne0).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
        continuousAt_const
    have hev : ∀ᶠ t in 𝓝 ts, t ∈ T ∧ f (γ t) ≠ 0 :=
      Filter.Eventually.and (hTo.mem_nhds htsT)
        ((hfγ ts htsT).continuousAt.eventually_ne hne0)
    have hmem : (G.source ∩ T ∩ Ioi 0) ∩ {t | ContDiffAt ℝ ∞ g t ∧ deriv g t < 0} ∈ 𝓝 ts := by
      refine inter_mem (inter_mem (inter_mem (G.open_source.mem_nhds
        (ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _)) (hTo.mem_nhds htsT))
        (lt_mem_nhds hts0)) ?_
      filter_upwards [hev, hcont.eventually (gt_mem_nhds hgd0)] with t ht htd
      exact ⟨hgs t ht.1 ht.2, htd⟩
    obtain ⟨η, hη, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hmem
    exact ⟨η, hη, Real.closedBall_eq_Icc ▸ hsub⟩
  have hanti : StrictAntiOn g (Icc (ts - η) (ts + η)) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (hηsub ht).2.1.continuousAt.continuousWithinAt)
    fun t ht => (hηsub (interior_subset ht)).2.2
  have hgts : g ts = r := hnorm_ts
  have htsI : ts ∈ Icc (ts - η) (ts + η) := ⟨by linarith, by linarith⟩
  obtain ⟨ε, hε, hεr, hεδ, hεlo, hεhi⟩ : ∃ ε > 0, ε ≤ r ∧ r + ε ≤ δ ∧
      g (ts + η) ≤ r - ε ∧ r + ε ≤ g (ts - η) := by
    have h1 := hanti htsI (right_mem_Icc.2 (by linarith)) (by linarith : ts < ts + η)
    have h2 := hanti (left_mem_Icc.2 (by linarith)) htsI (by linarith : ts - η < ts)
    rw [hgts] at h1 h2
    refine ⟨min (min r (δ - r)) (min (r - g (ts + η)) (g (ts - η) - r)),
      lt_min (lt_min hr0 (by linarith)) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · linarith [(min_le_left _ _).trans (min_le_right r (δ - r)) |>.trans' (le_refl
        (min (min r (δ - r)) (min (r - g (ts + η)) (g (ts - η) - r))))]
    · linarith [(min_le_right (min r (δ - r)) (min (r - g (ts + η)) (g (ts - η) - r))).trans
        (min_le_left _ _)]
    · linarith [(min_le_right (min r (δ - r)) (min (r - g (ts + η)) (g (ts - η) - r))).trans
        (min_le_right _ _)]
  have hgc : ContinuousOn g (Icc (ts - η) (ts + η)) :=
    fun t ht => (hηsub ht).2.1.continuousAt.continuousWithinAt
  have hrange : ∀ ρ ∈ Ioo (r - ε) (r + ε), ∃ t ∈ Ioo (ts - η) (ts + η), g t = ρ := by
    intro ρ hρ
    exact intermediate_value_Ioo' (by linarith) hgc ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hG : ∀ ρ ∈ Ioo (r - ε) (r + ε), ρ ∈ G.target ∧
      G.symm ρ ∈ Ioo (ts - η) (ts + η) ∧ g (G.symm ρ) = ρ := by
    intro ρ hρ
    obtain ⟨t, ht, rfl⟩ := hrange ρ hρ
    have hs := (hηsub (Ioo_subset_Icc_self ht)).1.1.1
    rw [show g t = G t from rfl]
    exact ⟨G.map_source hs, by rwa [G.left_inv hs], by rw [G.left_inv hs]; rfl⟩
  set w : ℝ → ℂ := fun ρ => f (γ (G.symm ρ))
  have hw : ContDiffOn ℝ ∞ w (Ioo (r - ε) (r + ε)) := fun ρ hρ => by
    obtain ⟨hρt, hin, -⟩ := hG ρ hρ
    have hτ : ContDiffAt ℝ ∞ G.symm ρ :=
      G.contDiffAt_symm_deriv (hηsub (Ioo_subset_Icc_self hin)).2.2.ne hρt
        ((hηsub (Ioo_subset_Icc_self hin)).2.1.differentiableAt (by simp)).hasDerivAt
        (hηsub (Ioo_subset_Icc_self hin)).2.1
    exact ((hfγ _ (hηsub (Ioo_subset_Icc_self hin)).1.1.2).comp ρ hτ).contDiffWithinAt
  obtain ⟨v, hv, hvn, hvre, hvd, hvw, hvlin⟩ := exists_radial_tail hε hεr hw
    (fun ρ hρ => (hG ρ hρ).2.2) fun ρ hρ => by
      have hin := hηsub (Ioo_subset_Icc_self (hG ρ hρ).2.1)
      have h1 := (hγU _ hin.1.1.2.1).2 hin.1.2
      rw [← f.left_inv hin.1.1.2.2.1] at h1
      exact (hsideF _ (f.map_source hin.1.1.2.2.1)).1 h1
  set c : ℝ → F := fun ρ => f.symm (v ρ)
  have hvm : ∀ {ρ : ℝ}, ρ ∈ Ioo (-r) (r + ε) → v ρ ∈ closedBall (0 : ℂ) δ := fun {ρ} hρ => by
    rw [mem_closedBall_zero_iff, hvn ρ hρ.2, abs_le]
    constructor <;> linarith [hρ.1, hρ.2]
  have hcI : Icc 0 r ⊆ Ioo (-r) (r + ε) := fun ρ hρ => ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ c (Ioo (-r) (r + ε)) :=
    hf'.comp (hv.mono fun ρ hρ => hρ.2).contMDiffOn fun ρ hρ => hδf (hvm hρ)
  have hcd : ∀ ρ ∈ Ioo (-r) (r + ε), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c ρ ≠ 0 := by
    intro ρ hρ h
    have hcm := (hcs.contMDiffAt (isOpen_Ioo.mem_nhds hρ)).mdifferentiableAt (by simp)
    have hfm : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f (c ρ) :=
      (hf.contMDiffAt (f.open_source.mem_nhds (f.map_target (hδf (hvm hρ))))).mdifferentiableAt
        (by simp)
    have hcomp : (f ∘ c) =ᶠ[𝓝 ρ] v := by
      filter_upwards [isOpen_Ioo.mem_nhds hρ] with s hs
      exact f.right_inv (hδf (hvm hs))
    have h1 := mfderiv_comp ρ hfm hcm
    rw [h, hcomp.mfderiv_eq, mfderiv_eq_fderiv] at h1
    refine hvd ρ hρ.2 ?_
    rw [← fderiv_apply_one_eq_deriv]
    have h2 := DFunLike.congr_fun h1 (1 : ℝ)
    simp at h2
    exact h2
  have hci : ∀ ρ ρ', 0 ≤ ρ → ρ < r + ε → 0 ≤ ρ' → ρ' < r + ε → c ρ = c ρ' → ρ = ρ' := by
    intro ρ ρ' h0 h1 h0' h1' he
    have hv' := f.symm.injOn (hδf (hvm ⟨by linarith, h1⟩)) (hδf (hvm ⟨by linarith, h1'⟩)) he
    simpa [hvn ρ h1, hvn ρ' h1', abs_of_nonneg h0, abs_of_nonneg h0'] using congrArg norm hv'
  have hc0 : c 0 = f.symm 0 := by
    simp only [c, hvlin 0 (by linarith), Complex.ofReal_zero, neg_zero]
  -- near the crossing the two curves agree
  have hglue : ∀ t ∈ Icc (ts - η) (ts + η), g t ∈ Ioo (r - ε / 4) (r + ε) → c (g t) = γ t := by
    intro t ht htg
    have hs := (hηsub ht).1.1
    simp only [c, hvw _ htg, w]
    rw [show g t = G t from rfl, G.left_inv hs.1, f.left_inv hs.2.2.1]
  have hnot : ∀ t ∈ Icc 0 ts, γ t ∈ f.symm '' closedBall 0 r → t = ts := fun t ht hmem =>
    le_antisymm ht.2 (htsle ⟨⟨ht.1, ht.2.trans hts.1.2⟩, hmem⟩)
  have hcball : ∀ ρ ∈ Icc 0 r, c ρ ∈ f.symm '' closedBall 0 r := fun ρ hρ =>
    ⟨v ρ, by rw [mem_closedBall_zero_iff, hvn ρ (by linarith [hρ.2]), abs_of_nonneg hρ.1]
             exact hρ.2, rfl⟩
  have hcr : c r = γ ts := by
    rw [← hglue ts htsI (hgts ▸ ⟨by linarith, by linarith⟩), hgts]
  have hsubI : Icc 0 ts ⊆ Icc 0 (δ / 2) := Icc_subset_Icc le_rfl hts.1.2
  -- the arc
  set A := γ '' Icc 0 ts ∪ c '' Icc 0 r with hA
  have hγA : IsCompact (γ '' Icc 0 ts) := isCompact_Icc.image_of_continuousOn (hγc.mono hsubI)
  have hcA : IsCompact (c '' Icc 0 r) :=
    isCompact_Icc.image_of_continuousOn (hcs.continuousOn.mono hcI)
  have harc : Jordan.IsArc A (e.symm 0) (f.symm 0) := by
    have h1 : Jordan.IsArc (γ '' Icc 0 ts) (e.symm 0) (γ ts) :=
      hγ₀ ▸ Jordan.IsArc.of_Icc hts0 (hγc.mono hsubI) (hγi.mono (hsubI.trans hIcc))
    have h2 : Jordan.IsArc (c '' Icc 0 r) (c r) (f.symm 0) :=
      hc0 ▸ (Jordan.IsArc.of_Icc hr0 (hcs.continuousOn.mono hcI) fun ρ hρ ρ' hρ' he =>
        hci ρ ρ' hρ.1 (by linarith [hρ.2]) hρ'.1 (by linarith [hρ'.2]) he).symm
    rw [hcr] at h2
    refine h1.union h2 (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨t, ht, rfl⟩, ρ, hρ, hρt⟩
      rw [hnot t ht (hρt ▸ hcball ρ hρ)]
      rfl
    · rintro _ rfl
      exact ⟨⟨ts, right_mem_Icc.2 hts0.le, rfl⟩, r, right_mem_Icc.2 hr0.le, hcr⟩
  have hAU : A ⊆ U ∪ {e.symm 0, f.symm 0} := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨ρ, hρ, rfl⟩)
    · rcases ht.1.lt_or_eq with h0 | h0
      · exact Or.inl ((hγU t (hIcc (hsubI ht))).2 h0)
      · exact Or.inr (Or.inl (by rw [← h0, hγ₀]))
    · rcases hρ.1.lt_or_eq with h0 | h0
      · exact Or.inl ((hsideF _ (hδf (hvm (hcI hρ)))).2 (hvre ρ h0 (by linarith [hρ.2])))
      · exact Or.inr (Or.inr (by rw [← h0, hc0]; rfl))
  have hloc : ∀ y ∈ A, y ∈ U → IsLocalArc (𝓡 2) A y := by
    intro y hy hyU
    -- the point of the crossing
    have hjoin : IsLocalArc (𝓡 2) A (γ ts) := by
      obtain ⟨a, ha, haη, hats, hag⟩ : ∃ a > 0, a < η ∧ a < ts ∧
          ∀ t ∈ Icc ts (ts + a), r - ε / 4 < g t := by
        obtain ⟨b, hb, hball⟩ := nhds_basis_closedBall.mem_iff.1
          ((hηsub htsI).2.1.continuousAt.preimage_mem_nhds
            (lt_mem_nhds (show r - ε / 4 < g ts by rw [hgts]; linarith)))
        refine ⟨min b (min (η / 2) (ts / 2)), lt_min hb (lt_min (by linarith) (by linarith)),
          (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)),
          (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)), fun t ht => ?_⟩
        refine hball (Real.closedBall_eq_Icc ▸ ⟨by linarith [ht.1], ?_⟩)
        linarith [ht.2, min_le_left b (min (η / 2) (ts / 2))]
      have hsubη : Icc (ts - a) (ts + a) ⊆ Icc (ts - η) (ts + η) :=
        Icc_subset_Icc (by linarith) (by linarith)
      have hsubT : Icc (ts - a) (ts + a) ⊆ Ioo (-δ) δ := fun t ht =>
        ((hηsub (hsubη ht)).1.1.2).1
      have hga : g (ts + a) ≤ r := hgts ▸ (hanti htsI (hsubη (right_mem_Icc.2 (by linarith)))
        (by linarith : ts < ts + a)).le
      have hga0 : 0 ≤ g (ts + a) := norm_nonneg _
      have hcγ : ∀ t ∈ Icc ts (ts + a), c (g t) = γ t := fun t ht => by
        refine hglue t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨hag t ht, ?_⟩
        have := hanti.antitoneOn htsI ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
        rw [hgts] at this
        linarith
      refine isLocalArc_of_union ha
        (R := γ '' Icc 0 (ts - a) ∪ c '' Icc 0 (g (ts + a)))
        (hγs.continuousOn.mono hsubT) (hγs.mono (Ioo_subset_Icc_self.trans hsubT))
        (fun s hs => hγd s (hsubT (Ioo_subset_Icc_self hs))) (hγi.mono hsubT)
        ((isCompact_Icc.image_of_continuousOn (hγc.mono ((Icc_subset_Icc le_rfl
          (by linarith)).trans hsubI))).union (isCompact_Icc.image_of_continuousOn
            (hcs.continuousOn.mono ((Icc_subset_Icc le_rfl hga).trans hcI)))).isClosed ?_ ?_
      · rw [disjoint_union_right]
        constructor <;> rw [Set.disjoint_left] <;> rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
        · have := hγi (hIcc ⟨hs.1, by linarith [hs.2, hts.1.2]⟩)
            (hsubT (Ioo_subset_Icc_self ht)) hst
          linarith [hs.2, ht.1]
        · rcases lt_or_ge t ts with h1 | h1
          · refine h1.ne (hnot t ⟨by linarith [ht.1], h1.le⟩ ?_)
            exact hst ▸ hcball s ⟨hs.1, hs.2.trans hga⟩
          · rw [← hcγ t ⟨h1, ht.2.le⟩] at hst
            have hgt : g t ≤ r := hgts ▸ hanti.antitoneOn htsI
              (hsubη (Ioo_subset_Icc_self ht)) h1
            have := hci s (g t) hs.1 (by linarith [hs.2]) (norm_nonneg _) (by linarith) hst
            have h3 : g (ts + a) < g t := hanti (hsubη (Ioo_subset_Icc_self ht))
              (hsubη (right_mem_Icc.2 (by linarith))) ht.2
            linarith [hs.2]
      · refine Subset.antisymm ?_ (union_subset ?_ (union_subset
          ((image_mono (Icc_subset_Icc le_rfl (by linarith))).trans subset_union_left)
          ((image_mono (Icc_subset_Icc le_rfl hga)).trans subset_union_right)))
        · rintro _ (⟨t, ht, rfl⟩ | ⟨ρ, hρ, rfl⟩)
          · rcases le_total t (ts - a) with h1 | h1
            · exact Or.inr (Or.inl ⟨t, ⟨ht.1, h1⟩, rfl⟩)
            · exact Or.inl ⟨t, ⟨h1, by linarith [ht.2]⟩, rfl⟩
          · rcases le_total ρ (g (ts + a)) with h1 | h1
            · exact Or.inr (Or.inr ⟨ρ, ⟨hρ.1, h1⟩, rfl⟩)
            · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' (show ts ≤ ts + a by linarith)
                (hgc.mono (fun t ht => hsubη ⟨by linarith [ht.1], ht.2⟩))
                (show ρ ∈ Icc (g (ts + a)) (g ts) from ⟨h1, hgts ▸ hρ.2⟩)
              exact Or.inl ⟨t, ⟨by linarith [ht.1], ht.2⟩, (hcγ t ht).symm⟩
        · rintro _ ⟨t, ht, rfl⟩
          rcases le_total t ts with h1 | h1
          · exact Or.inl ⟨t, ⟨by linarith [ht.1], h1⟩, rfl⟩
          · rw [← hcγ t ⟨h1, ht.2⟩]
            refine Or.inr ⟨g t, ⟨norm_nonneg _, ?_⟩, rfl⟩
            exact hgts ▸ hanti.antitoneOn htsI (hsubη ht) h1
    rcases hy with ⟨t, ht, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · rcases ht.2.lt_or_eq with ht1 | rfl
      · have ht0 : 0 < t := (hγU t (hIcc (hsubI ht))).1 hyU
        obtain ⟨a, ha, ha0, ha1⟩ : ∃ a > 0, 0 < t - a ∧ t + a < ts :=
          ⟨min t (ts - t) / 2, by have := lt_min ht0 (sub_pos.2 ht1); linarith,
            by linarith [min_le_left t (ts - t)], by linarith [min_le_right t (ts - t)]⟩
        have hsub : Icc (t - a) (t + a) ⊆ Icc 0 ts :=
          Icc_subset_Icc (by linarith) (by linarith)
        have hsubT := hsub.trans (hsubI.trans hIcc)
        refine isLocalArc_of_union ha
          (R := γ '' Icc 0 (t - a) ∪ γ '' Icc (t + a) ts ∪ c '' Icc 0 r)
          (hγs.continuousOn.mono hsubT) (hγs.mono (Ioo_subset_Icc_self.trans hsubT))
          (fun s hs => hγd s (hsubT (Ioo_subset_Icc_self hs))) (hγi.mono hsubT)
          (((isCompact_Icc.image_of_continuousOn (hγc.mono ((Icc_subset_Icc le_rfl
            (by linarith)).trans hsubI))).union (isCompact_Icc.image_of_continuousOn (hγc.mono
              ((Icc_subset_Icc (by linarith) le_rfl).trans hsubI)))).union hcA).isClosed ?_ ?_
        · rw [disjoint_union_right, disjoint_union_right]
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [Set.disjoint_left] <;>
            rintro _ ⟨s, hs, rfl⟩ ⟨u, hu, hus⟩
          · have := hγi (hIcc ⟨hu.1, by linarith [hu.2, hts.1.2]⟩)
              (hsubT (Ioo_subset_Icc_self hs)) hus
            linarith [hu.2, hs.1]
          · have := hγi (hIcc ⟨by linarith [hu.1], by linarith [hu.2, hts.1.2]⟩)
              (hsubT (Ioo_subset_Icc_self hs)) hus
            linarith [hu.1, hs.2]
          · have := hnot s (hsub (Ioo_subset_Icc_self hs)) (hus ▸ hcball u hu)
            linarith [hs.2]
        · rw [hA, ← union_assoc, ← union_assoc, ← image_union, ← image_union,
            union_comm (Icc (t - a) (t + a)) (Icc 0 (t - a)),
            Icc_union_Icc_eq_Icc (by linarith) (by linarith),
            Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
      · exact hjoin
    · rcases hρ.2.lt_or_eq with hρ1 | rfl
      · have hρ0 : 0 < ρ := by
          refine lt_of_le_of_ne hρ.1 fun h0 => ?_
          rw [← h0, hc0] at hyU
          simpa using (hsideF 0 h0f).1 hyU
        obtain ⟨a, ha, ha0, ha1⟩ : ∃ a > 0, 0 < ρ - a ∧ ρ + a < r :=
          ⟨min ρ (r - ρ) / 2, by have := lt_min hρ0 (sub_pos.2 hρ1); linarith,
            by linarith [min_le_left ρ (r - ρ)], by linarith [min_le_right ρ (r - ρ)]⟩
        have hsub : Icc (ρ - a) (ρ + a) ⊆ Icc 0 r :=
          Icc_subset_Icc (by linarith) (by linarith)
        refine isLocalArc_of_union ha
          (R := γ '' Icc 0 ts ∪ (c '' Icc 0 (ρ - a) ∪ c '' Icc (ρ + a) r))
          (hcs.continuousOn.mono (hsub.trans hcI))
          (hcs.mono (Ioo_subset_Icc_self.trans (hsub.trans hcI)))
          (fun s hs => hcd s (hcI (hsub (Ioo_subset_Icc_self hs))))
          (fun s hs u hu he => hci s u (hsub hs).1 (by linarith [(hsub hs).2])
            (hsub hu).1 (by linarith [(hsub hu).2]) he)
          (hγA.union ((isCompact_Icc.image_of_continuousOn (hcs.continuousOn.mono
            ((Icc_subset_Icc le_rfl (by linarith)).trans hcI))).union
              (isCompact_Icc.image_of_continuousOn (hcs.continuousOn.mono
                ((Icc_subset_Icc (by linarith) le_rfl).trans hcI))))).isClosed ?_ ?_
        · rw [disjoint_union_right, disjoint_union_right]
          refine ⟨?_, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;>
            rintro _ ⟨s, hs, rfl⟩ ⟨u, hu, hus⟩
          · have h1 : u = ts := hnot u hu (hus ▸ hcball s (hsub (Ioo_subset_Icc_self hs)))
            rw [h1, ← hcr] at hus
            have := hci r s hr0.le (by linarith) (hsub (Ioo_subset_Icc_self hs)).1
              (by linarith [(hsub (Ioo_subset_Icc_self hs)).2]) hus
            linarith [hs.2]
          · have := hci u s hu.1 (by linarith [hu.2]) (hsub (Ioo_subset_Icc_self hs)).1
              (by linarith [(hsub (Ioo_subset_Icc_self hs)).2]) hus
            linarith [hu.2, hs.1]
          · have := hci u s (by linarith [hu.1]) (by linarith [hu.2])
              (hsub (Ioo_subset_Icc_self hs)).1
              (by linarith [(hsub (Ioo_subset_Icc_self hs)).2]) hus
            linarith [hu.1, hs.2]
        · rw [hA, union_left_comm (c '' Icc (ρ - a) (ρ + a)), ← union_assoc (c '' Icc _ _),
            ← image_union, ← image_union, union_comm (Icc (ρ - a) (ρ + a)) (Icc 0 (ρ - a)),
            Icc_union_Icc_eq_Icc (by linarith) (by linarith),
            Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
      · exact hcr ▸ hjoin
  -- the ends
  have hq : f.symm 0 ∉ γ '' Icc 0 ts := by
    rintro ⟨t, ht, htq⟩
    have h1 : t = ts := hnot t ht (htq ▸ ⟨0, mem_closedBall_self hr0.le, rfl⟩)
    have h2 : f (γ ts) = 0 := by rw [← h1, htq, f.right_inv h0f]
    exact hne0 h2
  obtain ⟨d, hd0, hdp, hdq⟩ : ∃ d > 0,
      (∀ z ∈ ball (0 : ℂ) d, z ∈ e.target ∧
        e.symm z ∉ γ '' Icc (min δ₁ ts / 2) ts) ∧
      ∀ z ∈ ball (0 : ℂ) d, z ∈ f.target ∧ f.symm z ∉ γ '' Icc 0 ts := by
    have hp : e.symm 0 ∉ γ '' Icc (min δ₁ ts / 2) ts := by
      rintro ⟨t, ht, htp⟩
      have hpos : 0 < min δ₁ ts := lt_min hδ₁ hts0
      have := hγi (hIcc (hsubI ⟨by linarith [ht.1], ht.2⟩))
        ⟨by linarith, hδ⟩ (htp.trans hγ₀.symm)
      linarith [ht.1]
    have hclp : IsClosed (γ '' Icc (min δ₁ ts / 2) ts) :=
      (isCompact_Icc.image_of_continuousOn (hγc.mono ((Icc_subset_Icc
        (by have := lt_min hδ₁ hts0; linarith) le_rfl).trans hsubI))).isClosed
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (inter_mem (e.open_target.mem_nhds h0e)
        ((e.continuousAt_symm h0e).preimage_mem_nhds (hclp.isOpen_compl.mem_nhds hp)))
      (inter_mem (f.open_target.mem_nhds h0f)
        ((f.continuousAt_symm h0f).preimage_mem_nhds (hγA.isClosed.isOpen_compl.mem_nhds hq))))
    exact ⟨d, hd, fun z hz => (hball hz).1, fun z hz => (hball hz).2⟩
  refine ⟨A, harc, hAU, hloc, min (min d (min δ₁ ts / 2)) (r - ε / 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min hd0 (by have := lt_min hδ₁ hts0; linarith)) (by linarith)
  · exact fun z hz => (hdp z (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).1
  · exact fun z hz => (hdq z (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).1
  · set D := min (min d (min δ₁ ts / 2)) (r - ε / 2)
    have hDd : D ≤ d := (min_le_left _ _).trans (min_le_left _ _)
    have hDm : D ≤ min δ₁ ts / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h1 := min_le_left δ₁ ts
    have h2 := min_le_right δ₁ ts
    have hpos : 0 < min δ₁ ts := lt_min hδ₁ hts0
    have hst : ∀ t, 0 ≤ t → t < δ₁ → γ t = e.symm (-(t : ℂ)) := fun t ht0 ht1 =>
      hstraight _ (by simp [abs_of_nonneg ht0, ht1])
    ext x
    constructor
    · rintro ⟨hx, z, hz, rfl⟩
      have hz' : ‖z‖ < D := mem_ball_zero_iff.1 hz
      rcases hx with ⟨t, ht, htz⟩ | ⟨ρ, hρ, hρz⟩
      · have ht' : t < min δ₁ ts / 2 := not_le.1 fun h =>
          (hdp z (mem_ball_zero_iff.2 (hz'.trans_le hDd))).2 ⟨t, ⟨h, ht.2⟩, htz⟩
        have hzt : -(t : ℂ) = z := by
          refine e.symm.injOn (hmem (hIcc (hsubI ht)))
            (hdp z (mem_ball_zero_iff.2 (hz'.trans_le hDd))).1 ?_
          rw [← hst t ht.1 (by linarith)]
          exact htz
        refine ⟨z, ⟨-t, ⟨?_, neg_nonpos.2 ht.1⟩, by simpa using hzt⟩, rfl⟩
        have : ‖z‖ = t := by rw [← hzt]; simp [abs_of_nonneg ht.1]
        linarith
      · exfalso
        exact Set.disjoint_left.1 hdisj (mem_image_of_mem e.symm (mem_closedBall_zero_iff.2
          (by linarith [hz'.le] : ‖z‖ ≤ δ))) (hρz ▸ hball_r (hcball ρ hρ))
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨Or.inl ⟨-x, ⟨neg_nonneg.2 hx.2, by linarith [hx.1]⟩, ?_⟩, (x : ℂ), ?_, rfl⟩
      · rw [hst (-x) (neg_nonneg.2 hx.2) (by linarith [hx.1])]
        simp
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  · set D := min (min d (min δ₁ ts / 2)) (r - ε / 2)
    have hDd : D ≤ d := (min_le_left _ _).trans (min_le_left _ _)
    have hDr : D ≤ r - ε / 2 := min_le_right _ _
    ext x
    constructor
    · rintro ⟨hx, z, hz, rfl⟩
      have hz' : ‖z‖ < D := mem_ball_zero_iff.1 hz
      rcases hx with hx | ⟨ρ, hρ, hρz⟩
      · exact absurd hx (hdq z (mem_ball_zero_iff.2 (hz'.trans_le hDd))).2
      · have hvz : v ρ = z := f.symm.injOn (hδf (hvm (hcI hρ)))
          (hdq z (mem_ball_zero_iff.2 (hz'.trans_le hDd))).1 hρz
        have hρD : ρ < D := by
          have := hvn ρ (by linarith [hρ.2])
          rw [hvz, abs_of_nonneg hρ.1] at this
          linarith
        rw [hvlin ρ (by linarith)] at hvz
        exact ⟨z, ⟨-ρ, ⟨by linarith, neg_nonpos.2 hρ.1⟩, by simpa using hvz⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨Or.inr ⟨-x, ⟨neg_nonneg.2 hx.2, by linarith [hx.1]⟩, ?_⟩, (x : ℂ), ?_, rfl⟩
      · simp only [c]
        rw [hvlin (-x) (by linarith [hx.1])]
        simp
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩

end Skein
