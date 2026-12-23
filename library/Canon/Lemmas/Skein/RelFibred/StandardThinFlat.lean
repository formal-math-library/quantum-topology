/-
Thin germs of relative links which are flat over a square of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.RelFibred.ThinClean

/-!
# Thin germs which are flat over a square

A band germ which, near the parameters of its centre lines whose points lie over a subset `Q`
of the domain of a fibre chart, lies in the horizontal plane of height `0` of the chart, is
regular over `Q`: its shadows are immersed and embedded, and it is nowhere vertical.  This is
applied to the thin germ of a parametrised relative link whose bands are flat in a fibre chart
over a square: for all small widths the thin germ is regular over a smaller square.

## Main results

* `Skein.Fibred.IsFibreChart.isRegularGermOver_of_flat`: a band germ which is flat in a fibre
  chart over `Q` is regular over `Q`.
* `Skein.RelFibred.isRegularGermOver_thinGerm_of_flat`: the thin germs of a relative link whose
  bands are flat over the open square of half side `27/10` of a fibre chart are regular over
  the open square of half side `53/20`, for all small widths.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A smooth map of the plane of parameters which is immersed at a point and, near it, takes
its values in the horizontal plane of height `0` of a fibre chart: read in the chart, the
horizontal part of its derivative at the point is injective. -/
theorem IsFibreChart.shadowL_fderiv_ne_zero_of_flat (h : IsFibreChart o p e ψ) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {x : ℝ × ℝ} (hx : g x ∈ range ψ)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g x))
    (hflat : ∀ᶠ r in 𝓝 x, ∃ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 ∧ g r = ψ q)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    Reidemeister.shadowL (fderiv ℝ (fun y => fibreInv ψ (g y)) x v) ≠ 0 := by
  intro h0
  have hD : HasFDerivAt (fun y => fibreInv ψ (g y)) (fderiv ℝ (fun y => fibreInv ψ (g y)) x) x :=
    ((h.contDiffAt_fibreInv_comp hg hx).differentiableAt (by simp)).hasFDerivAt
  have hDinj : Function.Injective (fderiv ℝ (fun y => fibreInv ψ (g y)) x) :=
    (h.injective_mfderiv_iff hg.contMDiffAt hx).1 hinj
  have hH : HasFDerivAt (fun y => Reidemeister.heightL (fibreInv ψ (g y)))
      (Reidemeister.heightL.comp (fderiv ℝ (fun y => fibreInv ψ (g y)) x)) x :=
    Reidemeister.heightL.hasFDerivAt.comp x hD
  have hev : (fun y => Reidemeister.heightL (fibreInv ψ (g y))) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hflat] with r hr
    obtain ⟨q, hq, hgr⟩ := hr
    rw [hgr, h.fibreInv_apply, Reidemeister.heightL_apply, hq]
  have hz : Reidemeister.heightL.comp (fderiv ℝ (fun y => fibreInv ψ (g y)) x) = 0 :=
    hH.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev)
  have h2 : Reidemeister.heightL (fderiv ℝ (fun y => fibreInv ψ (g y)) x v) = 0 := by
    have := DFunLike.congr_fun hz v
    simpa using this
  have h3 : fderiv ℝ (fun y => fibreInv ψ (g y)) x v = 0 :=
    Reidemeister.eq_of_shadowL_eq_of_heightL_eq (by rw [h0, map_zero]) (by rw [h2, map_zero])
  exact hv (hDinj (h3.trans (map_zero _).symm))

/-- **Band germs which are flat in a fibre chart are regular.**  Let `g` be a band germ and `Q`
a subset of the domain of the chart of the base of a fibre chart `ψ`.  Suppose that near every
parameter of a centre line whose point lies over `Q` the germ takes its values in the
horizontal plane of height `0` of the chart.  Then `g` is regular over `Q`: the shadows of the
centre lines are immersed and have no double point over `Q`, and `g` is not vertical there. -/
theorem IsFibreChart.isRegularGermOver_of_flat (h : IsFibreChart o p e ψ) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {Q : Set F} (hQ : Q ⊆ e.source)
    (hflat : ∀ i s, p (g i (s, 0)) ∈ Q → ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ),
      ∃ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 ∧ g i r = ψ q) :
    IsRegularGermOver o p g Q := by
  have hrange : ∀ i s, p (g i (s, 0)) ∈ Q → g i (s, 0) ∈ range ψ := fun i s hs =>
    h.mem_range _ (hg.2.2.2.2 i s) (hQ hs)
  have hne : ∀ i s, p (g i (s, 0)) ∈ Q → ∀ v : ℝ × ℝ, v ≠ 0 →
      Reidemeister.shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) v) ≠ 0 :=
    fun i s hs v hv => h.shadowL_fderiv_ne_zero_of_flat (hg.1 i) (hrange i s hs) (hg.2.2.1 i s)
      (hflat i s hs) hv
  have hdouble : ∀ i j s s', p (g i (s, 0)) ∈ Q → p (g i (s, 0)) = p (g j (s', 0)) →
      i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' hs hij
    obtain ⟨q₁, hq₁, h1⟩ := (hflat i s hs).self_of_nhds
    obtain ⟨q₂, hq₂, h2⟩ := (hflat j s' (hij ▸ hs)).self_of_nhds
    have h3 : Reidemeister.shadowL q₁ = Reidemeister.shadowL q₂ := by
      rw [← h.chart_proj, ← h.chart_proj, ← h1, ← h2, hij]
    have h4 : q₁ = q₂ := Reidemeister.eq_of_shadowL_eq_of_heightL_eq h3
      (by rw [Reidemeister.heightL_apply, Reidemeister.heightL_apply, hq₁, hq₂])
    exact hg.2.2.2.1 i j s s' (by rw [h1, h2, h4])
  have hγ : ∀ s : ℝ, HasDerivAt (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
    fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  refine ⟨isRegularOver_of_exists_isFibreChart hg.isCoreSystem (fun i s hs => ?_)
    (fun i j s s' hs hij hnot => absurd (hdouble i j s s' hs hij) hnot)
    (fun i j k s s' s'' hs hij _ => Or.inl (hdouble i j s s' hs hij)),
    fun e' ψ' h' i s hs hs' h0 => ?_⟩
  · refine ⟨e, ψ, h, hQ hs, ?_⟩
    rw [(h.deriv_comp_curve (hg.1 i) (hγ s) (hrange i s hs)).1]
    exact hne i s hs _ (by simp)
  · refine h.deriv_twistDet_ne_zero_of_isFibreChart h' hg.1 i (hrange i s hs)
      (h'.mem_range _ (hg.2.2.2.2 i s) hs') (fun hz => absurd hz ?_) h0
    rw [h.twistDet_eq hg.1 i (hrange i s hs)]
    refine Diagram.planeDet_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2 ?_)
    intro c d hcd
    by_contra hne0
    have hv : ((c, d) : ℝ × ℝ) ≠ 0 := by
      intro h0'
      exact hne0 ⟨congrArg Prod.fst h0', congrArg Prod.snd h0'⟩
    refine hne i s hs (c, d) hv ?_
    have h5 : ((c, d) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [h5, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    exact hcd

end Skein.Fibred

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

/-- **Thin germs which are flat over a square are regular over it.**  Let `b`, `a` parametrise
a relative framed link with collared rectangles, and let `ψ` be a fibre chart over the chart
`e` of the surface.  Suppose that near every parameter of a centre line whose point lies over
the open square of half side `27/10` of the chart the bands lie in the horizontal plane of
height `0` of the chart.  Then for every size `δ` of the collars there is a width `w₀` such
that for all widths `w ≤ w₀`, `w ≤ δ / 4`, the thin germ of size `δ` and width `w` is regular
over the open square of half side `53/20`: the way back of each loop runs beside the centre
line of its rectangle inside the same plane, so the shadows are immersed and embedded there
and the germ is not vertical. -/
theorem isRegularGermOver_thinGerm_of_flat [T2Space W] [T2Space F]
    (hps : IsSectioned I (𝓡∂ 2) p s) (hψ : IsFibreChart o p e ψ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ₀ : ℝ}
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (hflat : ∀ x, ∀ σ ∈ window (relPer n m) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
      |q 1| < 27 / 10 → relGerm b a x (σ, 0) = ψ q →
      ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), ∃ q' : EuclideanSpace ℝ (Fin 3), q' 2 = 0 ∧
        relGerm b a x r = ψ q')
    {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w ∈ Ioc 0 w₀, w ≤ δ / 4 →
      IsRegularGermOver o p (thinGerm δ w b a)
        (e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20}) := by
  have hδ' : δ < 1 / 2 := lt_of_le_of_lt hδ₀ hcol.2.1
  have hsm := h.2.2.1
  have hbd := h.2.2.2.2.2.2.1
  have hT : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ e.target := fun v => by
    rw [hψ.target_eq]
    exact mem_univ v
  have hc01 : ∀ i : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) => |v i| := fun i =>
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hsqc : ∀ ρ : ℝ, IsCompact {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} := by
    intro ρ
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (hc01 0) continuous_const).inter (isClosed_le (hc01 1) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := ρ + ρ)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : ‖v 0‖ ≤ ρ := by simpa using hv.1
    have h1 : ‖v 1‖ ≤ ρ := by simpa using hv.2
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans h0
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)]
  have hosq : ∀ ρ : ℝ, IsOpen {v : EuclideanSpace ℝ (Fin 2) | |v 0| < ρ ∧ |v 1| < ρ} := fun ρ =>
    (isOpen_lt (hc01 0) continuous_const).inter (isOpen_lt (hc01 1) continuous_const)
  set Kc : Set F := e.symm '' {v | |v 0| ≤ 107 / 40 ∧ |v 1| ≤ 107 / 40} with hKc
  set Qc : Set F := e.symm '' {v | |v 0| ≤ 53 / 20 ∧ |v 1| ≤ 53 / 20} with hQc
  set U : Set F := e.symm '' {v | |v 0| < 107 / 40 ∧ |v 1| < 107 / 40} with hU
  have hKcc : IsClosed Kc := (hψ.isCompact_symm_image (hsqc _)).isClosed
  have hQcc : IsClosed Qc := (hψ.isCompact_symm_image (hsqc _)).isClosed
  have hUo : IsOpen U := e.isOpen_image_symm_of_subset_target (hosq _) fun v _ => hT v
  have hQU : Qc ⊆ U := image_mono fun v hv =>
    ⟨lt_of_le_of_lt hv.1 (by norm_num), lt_of_le_of_lt hv.2 (by norm_num)⟩
  have hUK : U ⊆ Kc := image_mono fun v hv => ⟨hv.1.le, hv.2.le⟩
  have hQQ : e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20} ⊆ Qc :=
    image_mono fun v hv => ⟨hv.1.le, hv.2.le⟩
  set R : Set (ℝ × ℝ) := Icc (δ / 4) (1 - δ / 4) ×ˢ Icc (-1 : ℝ) 1 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRsub : R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl
  have hcont : ∀ j, ContinuousOn (fun q => p (a j q)) R := fun j =>
    hps.contMDiff_proj.continuous.comp_continuousOn ((hsm j).continuousOn.mono hRsub)
  have hint : ∀ j, ∀ q ∈ R, I.IsInteriorPoint (a j q) := by
    intro j q hq
    have h1 := hbd j q (hRsub hq)
    have hnb : a j q ∉ regionBoundary I univ := fun hmem =>
      (h1.2.1 hmem).elim (fun e0 => by have := hq.1.1; linarith)
        (fun e1 => by have := hq.1.2; linarith)
    exact (mem_diff_regionBoundary_iff.1 ⟨h1.1, hnb⟩).2
  have haxis : IsClosed {q : ℝ × ℝ | q.2 = 0} := isClosed_eq continuous_snd continuous_const
  -- uniform flatness around the centre lines over the closed square of half side `107/40`
  have hflat1 : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ R, q.2 = 0 → p (a j q) ∈ Kc →
      ∀ r : ℝ × ℝ, dist r q < ε →
        ∀ᶠ r' in 𝓝 r, ∃ q' : EuclideanSpace ℝ (Fin 3), q' 2 = 0 ∧ a j r' = ψ q' := by
    intro j
    have hSc : IsCompact ((R ∩ (fun q => p (a j q)) ⁻¹' Kc) ∩ {q | q.2 = 0}) :=
      hRc.of_isClosed_subset
        (((hcont j).preimage_isClosed_of_isClosed hRc.isClosed hKcc).inter haxis)
        fun q hq => hq.1.1
    have hSV : (R ∩ (fun q => p (a j q)) ⁻¹' Kc) ∩ {q | q.2 = 0} ⊆
        interior {r | ∃ q' : EuclideanSpace ℝ (Fin 3), q' 2 = 0 ∧ a j r = ψ q'} := by
      rintro ⟨lam, t⟩ ⟨⟨hqR, hqK⟩, hq0⟩
      have ht : t = 0 := hq0
      subst ht
      have hqK' : p (a j (lam, 0)) ∈ Kc := hqK
      obtain ⟨q, hq⟩ := hψ.mem_range _ (hint j _ hqR) (hψ.mem_symm_image_iff.1 hqK').1
      have hqq := (hψ.mem_symm_image_iff.1 hqK').2
      rw [← hq, hψ.chart_proj] at hqq
      have h0 : |q 0| < 27 / 10 := lt_of_le_of_lt (by simpa using hqq.1) (by norm_num)
      have h1 : |q 1| < 27 / 10 := lt_of_le_of_lt (by simpa using hqq.2) (by norm_num)
      have hw : lam ∈ window (relPer n m) (Fin.natAdd n j) :=
        Icc_subset_window _ _ (hRsub hqR).1
      have h2 := hflat (Fin.natAdd n j) lam hw q h0 h1 (by rw [relGerm_natAdd]; exact hq.symm)
      rw [relGerm_natAdd] at h2
      exact mem_interior_iff_mem_nhds.2 h2
    obtain ⟨ε, hε, hεV⟩ := hSc.exists_thickening_subset_open isOpen_interior hSV
    refine ⟨ε, hε, fun q hqR hq0 hqK r hr => ?_⟩
    exact mem_interior_iff_mem_nhds.1
      (hεV (Metric.mem_thickening_iff.2 ⟨q, ⟨⟨hqR, hqK⟩, hq0⟩, hr⟩))
  -- a point of a thin rectangle over the square `53/20` has its centre point over `107/40`
  have htube : ∀ j, ∃ η : ℝ, 0 < η ∧ ∀ q ∈ R, q.2 = 0 → ∀ r ∈ R, dist r q < η →
      p (a j r) ∈ Qc → p (a j q) ∈ Kc := by
    intro j
    have hTc : IsCompact ((R ∩ (fun q => p (a j q)) ⁻¹' Uᶜ) ∩ {q | q.2 = 0}) :=
      hRc.of_isClosed_subset
        (((hcont j).preimage_isClosed_of_isClosed hRc.isClosed hUo.isClosed_compl).inter haxis)
        fun q hq => hq.1.1
    have hOo : IsOpen (R ∩ (fun q => p (a j q)) ⁻¹' Qc)ᶜ :=
      ((hcont j).preimage_isClosed_of_isClosed hRc.isClosed hQcc).isOpen_compl
    have hTO : (R ∩ (fun q => p (a j q)) ⁻¹' Uᶜ) ∩ {q | q.2 = 0} ⊆
        (R ∩ (fun q => p (a j q)) ⁻¹' Qc)ᶜ := fun q hq hq' => hq.1.2 (hQU hq'.2)
    obtain ⟨η, hη, hηO⟩ := hTc.exists_thickening_subset_open hOo hTO
    refine ⟨η, hη, fun q hqR hq0 r hrR hr hrQ => ?_⟩
    by_contra hqK
    exact hηO (Metric.mem_thickening_iff.2 ⟨q, ⟨⟨hqR, fun hqU => hqK (hUK hqU)⟩, hq0⟩, hr⟩)
      ⟨hrR, hrQ⟩
  choose ε hε hflat2 using hflat1
  choose η hη htube2 using htube
  obtain ⟨c, hc, hcε, hcη⟩ : ∃ c : ℝ, 0 < c ∧ (∀ j, c ≤ ε j) ∧ ∀ j, c ≤ η j := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun j => (hm.false j).elim, fun j => (hm.false j).elim⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => min (ε j) (η j)
      exact ⟨min (ε j₀) (η j₀), lt_min (hε j₀) (hη j₀), fun j => (hj₀ j).trans (min_le_left _ _),
        fun j => (hj₀ j).trans (min_le_right _ _)⟩
  refine ⟨c / 4, by positivity, fun w hw hwδ => ?_⟩
  have hg := isBandGerm_thinGerm h hδ hδ' hw.1 hwδ
  refine hψ.isRegularGermOver_of_flat hg ?_ ?_
  · rintro y ⟨v, -, rfl⟩
    exact e.map_target (hT v)
  · intro x
    induction x using Fin.addCases with
    | left i =>
      intro σ hQ
      have hi := hg.2.2.2.2 (Fin.castAdd m i) σ
      simp only [thinGerm_castAdd] at hQ hi ⊢
      obtain ⟨q, hq⟩ := hψ.mem_range _ hi (hψ.mem_symm_image_iff.1 hQ).1
      have hqq := (hψ.mem_symm_image_iff.1 hQ).2
      rw [← hq, hψ.chart_proj] at hqq
      have h0 : |q 0| < 27 / 10 := lt_trans (by simpa using hqq.1) (by norm_num)
      have h1 : |q 1| < 27 / 10 := lt_trans (by simpa using hqq.2) (by norm_num)
      have h2 := hflat (Fin.castAdd m i) σ
        (by rw [window_eq_univ (relPer_castAdd i)]; exact mem_univ σ) q h0 h1
        (by rw [relGerm_castAdd]; exact hq.symm)
      rw [relGerm_castAdd] at h2
      exact h2
    | right j =>
      intro σ hQ
      simp only [thinGerm_natAdd] at hQ ⊢
      obtain ⟨hst1, hst2⟩ := Real.stadium_mem hδ hδ' hw.1 hwδ (σ, 0)
      have hrR : Real.stadium δ w (σ, 0) ∈ R :=
        ⟨hst1, ⟨by linarith [hst2.1], by linarith [hst2.2]⟩⟩
      have hqR : ((Real.stadium δ w (σ, 0)).1, (0 : ℝ)) ∈ R := ⟨hst1, by simp⟩
      have hdist : dist (Real.stadium δ w (σ, 0)) ((Real.stadium δ w (σ, 0)).1, (0 : ℝ)) < c := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
        have habs : |(Real.stadium δ w (σ, 0)).2| ≤ 2 * w := abs_le.2 hst2
        have hw2 := hw.2
        exact max_lt hc (by linarith)
      have hK := htube2 j _ hqR rfl _ hrR (hdist.trans_le (hcη j)) (hQQ hQ)
      have hev := hflat2 j _ hqR rfl hK _ (hdist.trans_le (hcε j))
      exact (Real.contDiff_stadium hδ hδ' hw.1).continuous.continuousAt.eventually hev

end Skein.RelFibred
