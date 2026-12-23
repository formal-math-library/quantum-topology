/-
Composition of two families of maps that converge with all derivatives.
-/
import Canon.Lemmas.Gauge.Patching.ManifoldConvergence

/-!
# Compositions of converging families

If `f i → g` near `x` and `Φ i → Ψ` near `g x`, both with all derivatives, then so do the
compositions `Φ i ∘ f i → Ψ ∘ g`.  In the gluing step of Cheeger-Gromov compactness this changes
the chart in which an approximate map is read.

## Main results

* `SmoothConvergence.DerivsTendsto.comp_family`: the estimate on a compact neighbourhood.
* `SmoothConvergence.TendstoNear.comp_family`: compositions converge near a point.
* `SmoothConvergence.TendstoNearM.comp_family`: the same from a manifold.
-/

open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Composition of converging families preserves convergence of the derivatives. -/
theorem DerivsTendsto.comp_family (k : ℕ) : ∀ {F G : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {V U K : Set E} {W : Set F} {f : ι → E → F} {g : E → F}
    {Φ : ι → F → G} {Ψ : F → G},
    IsOpen V → IsCompact K → V ⊆ K → IsOpen U → K ⊆ U → ContDiffOn ℝ ∞ g U → IsOpen W →
    (∀ᶠ i in l, ContDiffOn ℝ ∞ (Φ i) W) → ContDiffOn ℝ ∞ Ψ W → DerivsTendsto l k Φ Ψ W →
    MapsTo g K W → (∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) V) → DerivsTendsto l k f g V →
    (∀ᶠ i in l, ContDiffOn ℝ ∞ (Φ i ∘ f i) V) ∧
      DerivsTendsto l k (fun i => Φ i ∘ f i) (Ψ ∘ g) V := by
  induction k with
  | zero =>
    intro F G _ _ _ _ _ _ V U K W f g Φ Ψ hV hK hVK hU hKU hg hW hΦs hΨ hΦ hgW hf h
    have : ProperSpace F := FiniteDimensional.proper_real F
    obtain ⟨δ, hδ, hsub⟩ := (hK.image_of_continuousOn
      (hg.continuousOn.mono hKU)).exists_cthickening_subset_open hW (image_subset_iff.2 hgW)
    have hmem : ∀ᶠ i in l, ∀ x ∈ V, f i x ∈ W := by
      filter_upwards [h.eventually_norm_sub_lt hδ] with i hi x hx
      exact hsub (mem_cthickening_of_dist_le _ (g x) δ _ (mem_image_of_mem g (hVK hx))
        (by rw [dist_eq_norm]; exact (hi x hx).le))
    refine ⟨?_, derivsTendsto_zero_iff.2 fun ε hε => ?_⟩
    · filter_upwards [hmem, hf, hΦs] with i hi hfi hΦi
      exact hΦi.comp hfi hi
    · obtain ⟨-, hfix⟩ := DerivsTendsto.comp 0 hV hK hVK hU hKU hg hW hΨ hgW hf h
      filter_upwards [hmem, hfix.eventually_norm_sub_lt (half_pos hε),
        hΦ.eventually_norm_sub_lt (half_pos hε)] with i hi h1 h2 x hx
      simp only [Function.comp_apply] at h1 ⊢
      linarith [norm_sub_le_norm_sub_add_norm_sub (Φ i (f i x)) (Ψ (f i x)) (Ψ (g x)), h1 x hx,
        h2 _ (hi x hx)]
  | succ k ih =>
    intro F G _ _ _ _ _ _ V U K W f g Φ Ψ hV hK hVK hU hKU hg hW hΦs hΨ hΦ hgW hf h
    obtain ⟨hcomp, hk⟩ := ih hV hK hVK hU hKU hg hW hΦs hΨ (hΦ.of_le k.le_succ) hgW hf
      (h.of_le k.le_succ)
    have hU' : IsOpen (U ∩ g ⁻¹' W) := hg.continuousOn.isOpen_inter_preimage hU hW
    have hKU' : K ⊆ U ∩ g ⁻¹' W := fun x hx => ⟨hKU hx, hgW hx⟩
    have hgV : ContDiffOn ℝ ∞ g V := hg.mono (hVK.trans hKU)
    have hgc : ContDiffOn ℝ ∞ (Ψ ∘ g) V := hΨ.comp hgV fun x hx => hgW (hVK hx)
    refine ⟨hcomp, (derivsTendsto_succ_iff hV hcomp hgc).2 ⟨hk.of_le k.zero_le, ?_⟩⟩
    obtain ⟨-, hd⟩ := (derivsTendsto_succ_iff hV hf hgV).1 h
    obtain ⟨-, hdΦ⟩ := (derivsTendsto_succ_iff hW hΦs hΨ).1 hΦ
    have hfd : ∀ᶠ i in l, ContDiffOn ℝ ∞ (fderiv ℝ (f i)) V :=
      hf.mono fun i hi => hi.fderiv_of_isOpen hV (by simp)
    have hgd : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
    have hΨd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hW (by simp)
    obtain ⟨houts, houter⟩ := ih (G := F →L[ℝ] G) hV hK hVK hU hKU hg hW
      (hΦs.mono fun i hi => hi.fderiv_of_isOpen hW (by simp)) hΨd hdΦ hgW hf
      (h.of_le k.le_succ)
    have houtg : ContDiffOn ℝ ∞ (fderiv ℝ Ψ ∘ g) (U ∩ g ⁻¹' W) :=
      hΨd.comp (hg.mono inter_subset_left) fun x hx => hx.2
    have hpair := houter.prodMk hd hV houts (houtg.mono (hVK.trans hKU')) hfd
      (hgd.mono (hVK.trans hKU))
    obtain ⟨-, hres⟩ := DerivsTendsto.comp k (F := (F →L[ℝ] G) × (E →L[ℝ] F)) (G := E →L[ℝ] G)
      (Φ := fun p => p.1.comp p.2) hV hK hVK hU' hKU'
      (houtg.prodMk (hgd.mono inter_subset_left)) isOpen_univ
      (contDiffOn_fst.clm_comp contDiffOn_snd) (mapsTo_univ _ _)
      (by filter_upwards [houts, hfd] with i hi hi'; exact hi.prodMk hi') hpair
    refine hres.congr hV ?_ ?_
    · obtain ⟨δ, hδ, hsub⟩ := (hK.image_of_continuousOn
        (hg.continuousOn.mono hKU)).exists_cthickening_subset_open hW (image_subset_iff.2 hgW)
      filter_upwards [hf, h.eventually_norm_sub_lt hδ, hΦs] with i hi hi' hΦi x hx
      have hfx : f i x ∈ W := hsub (mem_cthickening_of_dist_le _ (g x) δ _
        (mem_image_of_mem g (hVK hx)) (by rw [dist_eq_norm]; exact (hi' x hx).le))
      exact fderiv_comp x ((hΦi.contDiffAt (hW.mem_nhds hfx)).differentiableAt (by simp))
        ((hi.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp))
    · intro x hx
      exact fderiv_comp x
        ((hΨ.contDiffAt (hW.mem_nhds (hgW (hVK hx)))).differentiableAt (by simp))
        ((hgV.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Compositions of converging families converge.** -/
theorem TendstoNear.comp_family {f : ι → E → F} {g : E → F} {x : E} (h : TendstoNear l f g x)
    {Φ : ι → F → G} {Ψ : F → G} (hΦ : TendstoNear l Φ Ψ (g x)) :
    TendstoNear l (fun i => Φ i ∘ f i) (Ψ ∘ g) x := by
  obtain ⟨V, hV, hxV, hfV, hgV, hd⟩ := h
  obtain ⟨W, hW, hxW, hΦW, hΨW, hdΦ⟩ := hΦ
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hgV.continuousOn.isOpen_inter_preimage hV hW).mem_nhds ⟨hxV, hxW⟩)
  have hBV : ball x r ⊆ V := fun y hy => (hsub (ball_subset_closedBall hy)).1
  have key := fun k => DerivsTendsto.comp_family (l := l) k isOpen_ball (isCompact_closedBall x r)
    ball_subset_closedBall hV (fun y hy => (hsub hy).1) hgV hW hΦW hΨW (hdΦ k)
    (fun y hy => (hsub hy).2) (hfV.mono fun i hi => hi.mono hBV) ((hd k).mono hBV)
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, (key 0).1,
    hΨW.comp (hgV.mono hBV) fun y hy => (hsub (ball_subset_closedBall hy)).2,
    fun k => (key k).2⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : ι → M → F} {g : M → F} {x : M}

/-- Compositions of converging families converge, for maps from a manifold. -/
theorem TendstoNearM.comp_family (h : TendstoNearM I l f g x) {Φ : ι → F → G} {Ψ : F → G}
    (hΦ : TendstoNear l Φ Ψ (g x)) :
    TendstoNearM I l (fun i => Φ i ∘ f i) (Ψ ∘ g) x :=
  TendstoNear.comp_family h
    (show TendstoNear l Φ Ψ ((g ∘ (extChartAt I x).symm) (extChartAt I x x)) by
      rwa [Function.comp_apply, extChartAt_to_inv x])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Near the point the values eventually lie in a given neighbourhood of the limit value. -/
theorem TendstoNearM.eventually_mem_prod [IsManifold I ∞ M] (h : TendstoNearM I l f g x)
    {W : Set F} (hW : W ∈ 𝓝 (g x)) : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 ∈ W := by
  obtain ⟨O, hO, hf⟩ := h.exists_nhds_norm_sub_lt
  obtain ⟨O', hO', hxO', -, hg⟩ := h.exists_contMDiffOn
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  have hgc := (hg.continuousOn.continuousAt (hO'.mem_nhds hxO')).preimage_mem_nhds
    (ball_mem_nhds (g x) (half_pos hr))
  filter_upwards [prod_mem_prod (hf (r / 2) (half_pos hr)) (inter_mem hO hgc)] with p hp
  refine hrW (mem_ball.2 ?_)
  have h1 := hp.1 _ hp.2.1
  have h2 := mem_ball.1 hp.2.2
  rw [← dist_eq_norm] at h1
  linarith [dist_triangle (f p.1 p.2) (g p.2) (g x)]

end SmoothConvergence
