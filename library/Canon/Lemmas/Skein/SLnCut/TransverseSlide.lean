import Canon.Lemmas.Skein.Wall.WallPosition
import Canon.Lemmas.Skein.Wall.WallSlide

/-!
# Curves made transverse to a wall by slides

Finitely many curves in a thickened surface, smooth at the interior points of their sets of times,
are made transverse to a wall by one smooth family of diffeomorphisms which fixes the points over
the boundary: afterwards no end of a curve lies over the wall and every curve crosses the wall
with nonzero velocity across it.  Unlike for germs of tangles, the ends of the curves may lie in
the interior and may coincide, as at the vertices of webs.  The family also fixes the points over
a given closed set off the wall, so that it keeps a picture there.

## Main definitions

* `Skein.SLnCut.IsTransverseOver o W γ D R`: over the part `R` of the surface the curves `γ k` on
  the times `D k` have no end over the wall and cross it transversally.

## Main results

* `Skein.SLnCut.exists_diffeomorph_family_isTransverseOver`: the family of diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace Skein.SLnCut

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- Over the part `R` of the surface the curves `γ k`, on the times `D k`, are transverse to the
wall `W`: their ends do not lie over it, and at each crossing the first coordinate of some wall
chart has nonzero derivative along the curve. -/
def IsTransverseOver (o : Manifold.Orientation I S) (W : Set S) {κ : Type*} (γ : κ → ℝ → S × ℝ)
    (D : κ → Set ℝ) (R : Set S) : Prop :=
  ∀ k, ∀ s ∈ D k, (γ k s).1 ∈ W → (γ k s).1 ∈ R →
    s ∈ interior (D k) ∧ ∃ e ψ, IsWallChart o W e ψ ∧ (γ k s).1 ∈ e.source ∧
      deriv (fun t => e (γ k t).1 0) s ≠ 0

variable {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {f : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}

/-- A curve read in the base chart of a wall chart is differentiable where it is smooth. -/
theorem differentiableAt_chart (hψ : IsWallChart o W e ψ) {γ : ℝ → S × ℝ} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ s) (hsrc : (γ s).1 ∈ e.source) :
    DifferentiableAt ℝ (fun t => e (γ t).1) s := by
  have hr : γ s ∈ range ψ := hψ.mem_range_iff.2 hsrc
  obtain ⟨h2, -⟩ := hψ.isFibreChart.deriv_chart_shadow hγ hr
  have h3 : (fun t => e (γ t).1) =ᶠ[𝓝 s]
      fun t => Reidemeister.shadowL (Fibred.fibreInv ψ (γ t)) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      (hψ.isFibreChart.isOpen_range.mem_nhds hr)] with t ht
    exact hψ.isFibreChart.chart_proj_fibreInv ht
  exact (Reidemeister.shadowL.differentiableAt.comp s
    (h2.differentiableAt (by simp))).congr_of_eventuallyEq h3

/-- A slide does not change the velocity across the wall of a curve at a point where its damping
function, which is not negative, vanishes. -/
theorem deriv_chart_wallSlide [T2Space S] (hψ : IsWallChart o W e ψ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) (w : ℝ)
    {e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ' : IsWallChart o W e' ψ') {γ : ℝ → S × ℝ}
    {s : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ s)
    (hsrc : (γ s).1 ∈ e'.source) (hnot : (γ s).1 ∉ e.symm '' {y | f y ≠ 0}) :
    deriv (fun t => e' (wallSlide ψ f μ w (γ t)).1 0) s = deriv (fun t => e' (γ t).1 0) s := by
  have hF := hψ.isFibreChart
  by_cases hB : γ s ∈ ψ '' Fibred.slideCyl f μ
  · obtain ⟨q₀, -, hq₀⟩ := hB
    have hr : γ s ∈ range ψ := ⟨q₀, hq₀⟩
    obtain ⟨hΓ, -⟩ := hF.deriv_chart_shadow hγ hr
    set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Fibred.fibreInv ψ (γ t) with hΓdef
    have hΓs : Γ s = q₀ := by rw [hΓdef]; simp only; rw [← hq₀, hF.fibreInv_apply]
    have hfq : f (Reidemeister.shadowL q₀) = 0 := by
      by_contra hne
      exact hnot (hq₀ ▸ (hψ.fst_mem_symm_image_iff q₀).2 hne)
    -- the slide is tangent to the identity at the point
    set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
      q + (f (Reidemeister.shadowL q) * μ (q 2)) •
        Reidemeister.Smooth.horizLift (EuclideanSpace.single (0 : Fin 2) w) with hT
    have hd : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => f (Reidemeister.shadowL q)) q₀ :=
      ((hf.comp Reidemeister.shadowL.contDiff).differentiable (by simp)).differentiableAt
    have hmin : IsLocalMin
        (fun q : EuclideanSpace ℝ (Fin 3) => f (Reidemeister.shadowL q)) q₀ :=
      Eventually.of_forall fun q => by simp only [hfq]; exact hf0 _
    have hd2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => μ (q 2)) q₀ :=
      ((hμ.comp (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3)))).differentiable
        (by simp)).differentiableAt
    have hd3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
        f (Reidemeister.shadowL q) * μ (q 2)) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ :=
      (hd.hasFDerivAt.mul hd2.hasFDerivAt).congr_fderiv
        (by rw [hmin.fderiv_eq_zero, hfq, zero_smul, smul_zero, add_zero])
    have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) q₀ := by
      exact ((hasFDerivAt_id q₀).add (hd3.smul_const
        (Reidemeister.Smooth.horizLift (EuclideanSpace.single (0 : Fin 2) w)))).congr_fderiv
          (by ext; simp)
    have hTq : T q₀ = q₀ := by simp [hT, hfq]
    have hG : DifferentiableAt ℝ (fun q => e' (ψ q).1 0) q₀ :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp q₀
        ((hψ'.isFibreChart.contDiffAt_chart_comp (S := ψ) hF.contMDiff (hF.isInteriorPoint q₀)
          (by rw [hq₀]; exact hsrc)).differentiableAt (by simp))
    have hev : ∀ᶠ t in 𝓝 s, γ t = ψ (Γ t) := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (hF.isOpen_range.mem_nhds hr)] with t ht
      exact (hF.apply_fibreInv ht).symm
    have hΓd := (hΓ.differentiableAt (by simp)).hasDerivAt
    set G' := fderiv ℝ (fun q => e' (ψ q).1 0) q₀ with hG'
    have e1 : HasDerivAt (fun t => e' (ψ (T (Γ t))).1 0) (G' (deriv Γ s)) s :=
      hG.hasFDerivAt.comp_hasDerivAt_of_eq s (f := fun t => T (Γ t))
        (hTd.comp_hasDerivAt_of_eq s hΓd hΓs.symm) (by simp [hΓs, hTq])
    have e2 : HasDerivAt (fun t => e' (ψ (Γ t)).1 0) (G' (deriv Γ s)) s :=
      hG.hasFDerivAt.comp_hasDerivAt_of_eq s hΓd hΓs.symm
    have hL : (fun t => e' (wallSlide ψ f μ w (γ t)).1 0) =ᶠ[𝓝 s]
        fun t => e' (ψ (T (Γ t))).1 0 := by
      filter_upwards [hev] with t ht
      rw [ht, hψ.wallSlide_apply]
    have hR : (fun t => e' (γ t).1 0) =ᶠ[𝓝 s] fun t => e' (ψ (Γ t)).1 0 := by
      filter_upwards [hev] with t ht
      rw [ht]
    rw [hL.deriv_eq, hR.deriv_eq, e2.deriv]
    exact e1.deriv
  · refine EventuallyEq.deriv_eq ?_
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      ((hψ.isCompact_image_slideCyl hfc hμc).isClosed.isOpen_compl.mem_nhds hB)] with t ht
    rw [hψ.wallSlide_of_notMem_image w ht]

/-- A bound for the heights of finitely many compact curves gives a height bump which is `1` on
all of them. -/
theorem exists_heightBump_image {κ : Type*} [Finite κ] {γ : κ → ℝ → S × ℝ} {D : κ → Set ℝ}
    (hK : ∀ k, IsCompact (γ k '' D k)) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ HasCompactSupport μ ∧ ∀ k, ∀ s ∈ D k, μ (γ k s).2 = 1 := by
  obtain ⟨M, hM⟩ := ((isCompact_iUnion hK).image continuous_snd).isBounded.exists_norm_le
  let β : ContDiffBump (0 : ℝ) := ⟨|M| + 1, |M| + 2, by positivity, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, fun k s hs => β.one_of_mem_closedBall ?_⟩
  have h := hM _ ⟨γ k s, mem_iUnion.2 ⟨k, s, hs, rfl⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [le_abs_self M]

/-- For almost every parameter the slid curves are transverse to the wall, in the chart of the
slide, at the times at which they start where the damping function does not vanish, and their
ends do not go to the wall. -/
theorem ae_forall_wallSlide (hψ : IsWallChart o W e ψ) (hf : ContDiff ℝ ∞ f) {κ : Type*}
    [Finite κ] {γ : κ → ℝ → S × ℝ} {D : κ → Set ℝ}
    (hsm : ∀ k, ∀ s ∈ interior (D k), ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (γ k) s)
    (hfin : ∀ k, (D k \ interior (D k)).Finite)
    (hμ1 : ∀ k, ∀ s ∈ D k, μ (γ k s).2 = 1) :
    ∀ᵐ w ∂(volume : Measure ℝ), ∀ k, ∀ s ∈ D k, (γ k s).1 ∈ e.symm '' {y | f y ≠ 0} →
      e (wallSlide ψ f μ w (γ k s)).1 0 = 0 →
      s ∈ interior (D k) ∧ deriv (fun t => e (wallSlide ψ f μ w (γ k t)).1 0) s ≠ 0 := by
  refine ae_all_iff.2 fun k => ?_
  have hmem : ∀ s, (γ k s).1 ∈ e.symm '' {y | f y ≠ 0} →
      (γ k s).1 ∈ e.source ∧ f (e (γ k s).1) ≠ 0 := fun s h =>
    hψ.isFibreChart.mem_symm_image_iff.1 h
  have hsard := ae_forall_deriv_add_mul_ne_zero (x := fun t => e (γ k t).1 0)
    (f := fun t => f (e (γ k t).1))
    (O := {s | s ∈ interior (D k) ∧ (γ k s).1 ∈ e.symm '' {y | f y ≠ 0}})
    (fun s hs => (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp s
        (differentiableAt_chart hψ (hsm k s hs.1) (hmem s hs.2).1))
    (fun s hs => (hf.differentiable (by simp)).differentiableAt.comp s
      (differentiableAt_chart hψ (hsm k s hs.1) (hmem s hs.2).1))
    (fun s hs => (hmem s hs.2).2)
  have hval : ∀ w t, t ∈ D k → (γ k t).1 ∈ e.source → e (wallSlide ψ f μ w (γ k t)).1 0 =
      e (γ k t).1 0 + w * f (e (γ k t).1) := fun w t ht hsrc => by
    rw [hψ.chart_fst_wallSlide w hsrc, hμ1 k t ht]
    simp [mul_comm]
  have hends : ∀ᵐ w ∂(volume : Measure ℝ),
      w ∉ (fun s => -(e (γ k s).1 0) / f (e (γ k s).1)) '' (D k \ interior (D k)) :=
    measure_eq_zero_iff_ae_notMem.1 (((hfin k).image _).measure_zero volume)
  filter_upwards [hsard, hends] with w hw hwe s hs hO h0
  obtain ⟨hsrc, hne⟩ := hmem s hO
  rw [hval w s hs hsrc] at h0
  have hint : s ∈ interior (D k) := by
    by_contra hcon
    exact hwe ⟨s, ⟨hs, hcon⟩, by field_simp; linarith⟩
  refine ⟨hint, ?_⟩
  have hev : (fun t => e (wallSlide ψ f μ w (γ k t)).1 0) =ᶠ[𝓝 s]
      fun t => e (γ k t).1 0 + w * f (e (γ k t).1) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hint,
      (continuous_fst.continuousAt.comp (hsm k s hint).continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds hsrc)] with t ht ht'
    exact hval w t ht ht'
  rw [hev.deriv_eq]
  exact hw s ⟨hint, hO⟩ h0

/-- **Transversality over one more disc.**  A family of diffeomorphisms moving only points over
the open unit disc of a wall chart makes curves transverse over `R` transverse over `R` and that
disc. -/
theorem exists_diffeomorph_family_union [T2Space S] (hψ : IsWallChart o W e ψ) {Q : Set S}
    (hQ : IsClosed Q) (hQW : Disjoint Q W) {κ : Type*} [Finite κ] {γ : κ → ℝ → S × ℝ} {D : κ → Set ℝ}
    (hsm : ∀ k, ∀ s ∈ interior (D k), ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (γ k) s)
    (hfin : ∀ k, (D k \ interior (D k)).Finite) (hK : ∀ k, IsCompact (γ k '' D k)) {R : Set S}
    (hR : IsTransverseOver o W γ D R) :
    ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧ (∀ x, φ 0 x = x) ∧
      (∀ v x, x.1 ∉ e.symm '' Metric.ball 0 1 \ Q → φ v x = x) ∧
      IsTransverseOver o W (fun k t => φ 1 (γ k t)) D (R ∪ e.symm '' Metric.ball 0 1) := by
  obtain ⟨f, hf, hf0, hfc, -, hOeq⟩ := hψ.exists_damping hQ
  obtain ⟨μ, hμ, hμc, hμ1⟩ := exists_heightBump_image hK
  obtain ⟨ε₀, hε₀, hfam⟩ := hψ.exists_pos_forall_diffeomorph_wallSlide hf hfc hμ hμc
  obtain ⟨w, hw0, hw⟩ := Reidemeister.Smooth.exists_and_of_eventually_of_ae volume (0 : ℝ)
    (Metric.ball_mem_nhds (0 : ℝ) hε₀) (ae_forall_wallSlide hψ hf hsm hfin hμ1)
  obtain ⟨φ, hφsm, hφ⟩ := hfam w (by simpa [Real.dist_eq] using hw0)
  have hφ1 : ∀ x, φ 1 x = wallSlide ψ f μ w x := fun x => by
    rw [hφ, Real.smoothTransition.one, one_mul]
  have hfix : ∀ v x, x.1 ∉ e.symm '' {y | f y ≠ 0} → φ v x = x := fun v x hx => by
    rw [hφ]
    exact hψ.wallSlide_of_fst_notMem _ hx
  refine ⟨φ, hφsm, fun x => ?_, fun v x hx => hfix v x (hOeq ▸ hx), fun k s hs hW' hR' => ?_⟩
  · rw [hφ, Real.smoothTransition.zero, zero_mul]
    exact hψ.wallSlide_zero f μ x
  beta_reduce at hW' hR' ⊢
  simp only [hφ1] at hW' hR' ⊢
  by_cases hx : (γ k s).1 ∈ e.symm '' {y | f y ≠ 0}
  · have hsrc : (γ k s).1 ∈ e.source := (hψ.isFibreChart.mem_symm_image_iff.1 hx).1
    have hsrc' := (hψ.fst_wallSlide_mem_source_iff (f := f) (μ := μ) w).2 hsrc
    obtain ⟨h1, h2⟩ := hw k s hs hx ((hψ.mem_wall_iff _ hsrc').1 hW')
    exact ⟨h1, e, ψ, hψ, hsrc', h2⟩
  · have hfixs : wallSlide ψ f μ w (γ k s) = γ k s := hψ.wallSlide_of_fst_notMem w hx
    rw [hfixs] at hW' hR' ⊢
    obtain ⟨h1, e', ψ', hψ', hsrc, hd⟩ :=
      hR k s hs hW' (hR'.resolve_right fun h => hx
        (hOeq ▸ ⟨h, fun hQ' => Set.disjoint_left.1 hQW hQ' hW'⟩))
    exact ⟨h1, e', ψ', hψ', hsrc,
      (deriv_chart_wallSlide hψ hf hf0 hfc hμ hμc w hψ' (hsm k s h1) hsrc hx).symm ▸ hd⟩

/-- **Finitely many curves are made transverse to a wall.**  Let finitely many curves be smooth
at the interior points of their sets of times, with finitely many other times and compact
images.  A smooth family of diffeomorphisms of the thickened surface, starting at the identity
and fixing the points over the boundary and over a given closed set off the wall, carries them to
curves transverse to the wall. -/
theorem exists_diffeomorph_family_isTransverseOver [T2Space S] (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {κ : Type*} [Finite κ]
    {γ : κ → ℝ → S × ℝ} {D : κ → Set ℝ}
    (hsm : ∀ k, ∀ s ∈ interior (D k), ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (γ k) s)
    (hfin : ∀ k, (D k \ interior (D k)).Finite) (hK : ∀ k, IsCompact (γ k '' D k)) {Q : Set S}
    (hQ : IsClosed Q) (hQW : Disjoint Q W) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, x.1 ∈ I.boundary S → Ψ v x = x) ∧ (∀ v x, x.1 ∈ Q → Ψ v x = x) ∧
      IsTransverseOver o W (fun k t => Ψ 1 (γ k t)) D univ := by
  classical
  -- finitely many discs cover the wall points of the curves
  set L : Set S := (Prod.fst '' ⋃ k, γ k '' D k) ∩ W with hL
  have hLc : IsCompact L := ((isCompact_iUnion hK).image continuous_fst).inter_right hW
  choose p hp hpx using fun x : L => exists_centred_isWallChart hchart x.2.2
  obtain ⟨t, ht⟩ := hLc.elim_finite_subcover (fun x : L => (p x).1.symm '' Metric.ball 0 1)
    (fun x => (hp x).isOpen_symm_image_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hpx ⟨x, hx⟩⟩
  set U : Set S := ⋃ x ∈ t, (p x).1.symm '' Metric.ball 0 1
  suffices h : ∀ s ⊆ t, ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, x.1 ∉ U \ Q → Ψ v x = x) ∧
      IsTransverseOver o W (fun k t => Ψ 1 (γ k t)) D
        (⋃ x ∈ s, (p x).1.symm '' Metric.ball 0 1) by
    obtain ⟨Ψ, hΨ, hΨ0, hfix, htr⟩ := h t Finset.Subset.rfl
    refine ⟨Ψ, hΨ, hΨ0, fun v x hx => hfix v x fun hxU => ?_,
      fun v x hx => hfix v x fun hxU => hxU.2 hx, fun k s hs hsW _ => htr k s hs hsW ?_⟩
    · obtain ⟨y, -, hy⟩ := mem_iUnion₂.1 hxU.1
      exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx
        ((hp y).isInteriorPoint ((hp y).mem_source_of_mem_symm_image hy))
    · by_contra hcon
      have hsame : Ψ 1 (γ k s) = γ k s := by
        by_contra hne
        have : Ψ 1 (Ψ 1 (γ k s)) = Ψ 1 (γ k s) := hfix 1 _ fun h => hcon h.1
        exact hne ((Ψ 1).injective this)
      beta_reduce at hsW hcon
      rw [hsame] at hsW hcon
      exact hcon (ht ⟨⟨γ k s, mem_iUnion.2 ⟨k, s, hs, rfl⟩, rfl⟩, hsW⟩)
  intro s hst
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Diffeomorph.refl (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) ∞, contMDiff_snd, fun x => rfl,
      fun v x _ => rfl, fun k s _ _ h => ?_⟩
    simp at h
  | insert x s hxs ih =>
    obtain ⟨Ψ, hΨ, hΨ0, hfix, htr⟩ := ih ((Finset.subset_insert x s).trans hst)
    obtain ⟨φ, hφ, hφ0, hφfix, hφtr⟩ := exists_diffeomorph_family_union (hp x) hQ hQW
      (γ := fun k t => Ψ 1 (γ k t))
      (fun k s hs => (Ψ 1).contMDiff.contMDiffAt.comp s (hsm k s hs)) hfin
      (fun k => by simpa only [image_image] using (hK k).image (Ψ 1).continuous) htr
    obtain ⟨Ξ, hΞ, hΞ0, hΞ1, hΞv⟩ := exists_diffeomorph_family_trans_forall hΨ hφ hΨ0 hφ0
    have hxU : (p x).1.symm '' Metric.ball 0 1 ⊆ U :=
      subset_biUnion_of_mem (u := fun x : L => (p x).1.symm '' Metric.ball 0 1)
        (hst (Finset.mem_insert_self x s))
    refine ⟨Ξ, hΞ, hΞ0, fun v z hz => ?_, ?_⟩
    · rcases hΞv v with ⟨v', -, h⟩ | ⟨v', -, h⟩
      · rw [h, hfix v' z hz]
      · rw [h, hfix 1 z hz, hφfix v' z fun h' => hz ⟨hxU h'.1, h'.2⟩]
    · rw [Finset.set_biUnion_insert, union_comm]
      simpa only [hΞ1] using hφtr

end Skein.SLnCut
