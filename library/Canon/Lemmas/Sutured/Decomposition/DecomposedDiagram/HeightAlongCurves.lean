/-
The height along integral curves of a gradient-like field that may reach the boundary.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# The height along integral curves

An integral curve of a gradient-like field may begin or end on the boundary.  Off the zeros the
height increases strictly along it, for it can stay in no edge of an annulus, so it meets the
extreme levels at its ends only and does not leave the interior between them.  If it goes on for
all positive times it tends to a zero.

## Main results

* `Sutured.IsGradientLike.height_lt`: strict increase, also at the ends.
* `Sutured.IsGradientLike.mem_interior_iff_of_abs_lt`: no change between interior and boundary.
* `Sutured.IsGradientLike.exists_tendsto_atTop`, `exists_tendsto_atBot`: endless curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- An integral curve with a zero on it is constant. -/
theorem apply_eq_of_field_eq_zero {u : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hu : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    {c : ℝ → M} {s : Set ℝ} (hs : s.OrdConnected) (hc : IsMIntegralCurveOn c u s) {r r' : ℝ}
    (hr : r ∈ s) (hr' : r' ∈ s) (h0 : u (c r) = 0) : c r' = c r := by
  have h1 : IsMIntegralCurveOn (fun v => c (v + r)) u (uIcc 0 (r' - r)) :=
    (hc.comp_add r).mono fun v hv => show v + r ∈ s from hs.uIcc_subset hr hr' <| by
      rcases le_total r r' with h | h
      · rw [uIcc_of_le (by linarith)] at hv
        rw [uIcc_of_le h]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      · rw [uIcc_of_ge (by linarith)] at hv
        rw [uIcc_of_ge h]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  simpa using Manifold.eqOn_uIcc_of_isMIntegralCurveOn hu h1
    ((isMIntegralCurve_const h0).isMIntegralCurveOn _) (by simp) right_mem_uIcc

/-- An integral curve for all positive times of a field along whose curves off the zeros a
height increases strictly tends to a zero, if there are finitely many. -/
theorem exists_tendsto_zero_of_strict {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
    (hu : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (hg : Continuous g) (hfin : {q | u q = 0}.Finite)
    (hlt : ∀ (c : ℝ → M) (a b : ℝ), a < b → IsMIntegralCurveOn c u (Icc a b) → u (c a) ≠ 0 →
      g (c a) < g (c b))
    {c : ℝ → M} (hc : IsMIntegralCurveOn c u (Ici 0)) (h0 : u (c 0) ≠ 0) :
    ∃ p, u p = 0 ∧ g (c 0) < g p ∧ Tendsto c atTop (𝓝 p) := by
  have hne : ∀ r, 0 ≤ r → u (c r) ≠ 0 := fun r hr hz => h0 <| by
    rwa [apply_eq_of_field_eq_zero hu ordConnected_Ici hc hr self_mem_Ici hz]
  have hmono : ∀ r r', 0 ≤ r → r < r' → g (c r) < g (c r') := fun r r' hr hrr' =>
    hlt c r r' hrr' (hc.mono fun s hs => hr.trans hs.1) (hne r hr)
  have hmono' : MonotoneOn (g ∘ c) (Ici 0) := fun r hr r' _ h => h.eq_or_lt.elim
    (fun e => le_of_eq (congrArg (g ∘ c) e)) fun h' => (hmono r r' hr h').le
  have hbdd : BddAbove ((g ∘ c) '' Ici 0) := (isCompact_range hg).bddAbove.mono (by
    rintro _ ⟨r, -, rfl⟩
    exact ⟨c r, rfl⟩)
  set L := sSup ((g ∘ c) '' Ici 0)
  have hle : ∀ r, 0 ≤ r → g (c r) ≤ L := fun r hr => le_csSup hbdd ⟨r, hr, rfl⟩
  have hL : Tendsto (g ∘ c) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, hlr⟩ := exists_lt_of_lt_csSup (nonempty_Ici.image _) hl
      filter_upwards [eventually_ge_atTop r] with r' hr'
      exact hlr.trans_le (hmono' hr (hr.trans hr') hr')
    · filter_upwards [eventually_ge_atTop 0] with r' hr'
      exact (hle r' hr').trans_lt hl
  have hstrict : g (c 0) < L := (hmono 0 1 le_rfl one_pos).trans_le (hle 1 zero_le_one)
  -- every point near which the curve returns is a zero
  have hclu : ∀ y, MapClusterPt y atTop c → u y = 0 ∧ g y = L := by
    intro y hy
    have hne' : (atTop ⊓ comap c (𝓝 y)).NeBot := by
      refine (Filter.map_neBot_iff c).1 ?_
      rw [Filter.push_pull, inf_comm]
      exact hy
    have hl : (atTop ⊓ comap c (𝓝 y) : Filter ℝ) ≤ atTop := inf_le_left
    have hi : ∀ᶠ i in atTop ⊓ comap c (𝓝 y),
        IsMIntegralCurveOn (fun r => c (r + i)) u (uIcc 0 1) := by
      filter_upwards [hl (eventually_ge_atTop 0)] with i hi
      refine (hc.comp_add i).mono fun r hr => ?_
      rw [uIcc_of_le zero_le_one] at hr
      exact (add_nonneg hr.1 hi : (0 : ℝ) ≤ r + i)
    have hy' : Tendsto (fun i => c (0 + i)) (atTop ⊓ comap c (𝓝 y)) (𝓝 y) := by
      simpa using tendsto_comap.mono_left inf_le_right
    obtain ⟨c', hc', hc'0, hlim⟩ :=
      Manifold.exists_tendsto_isMIntegralCurveOn hu hi hy' tendsto_const_nhds
    have hconst : ∀ σ ∈ uIcc (0 : ℝ) 1, g (c' σ) = L := fun σ hσ =>
      tendsto_nhds_unique ((hg.tendsto _).comp (hlim (fun _ => σ) σ (.of_forall fun _ => hσ)
        tendsto_const_nhds))
        ((hL.comp (tendsto_atTop_add_const_left atTop σ tendsto_id)).mono_left hl)
    rw [uIcc_of_le zero_le_one] at hc' hconst
    have hgy : g y = L := hc'0 ▸ hconst 0 (left_mem_Icc.2 zero_le_one)
    refine ⟨by_contra fun hy0 => ?_, hgy⟩
    exact (hlt c' 0 1 one_pos hc' (hc'0.symm ▸ hy0)).ne
      ((hconst 0 (left_mem_Icc.2 zero_le_one)).trans (hconst 1 (right_mem_Icc.2 zero_le_one)).symm)
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_mapClusterPt_of_frequently (l := atTop) (f := c)
    (Frequently.of_forall fun _ => mem_univ _)
  refine ⟨p, (hclu p hp).1, (hclu p hp).2.symm ▸ hstrict, ?_⟩
  -- there is one such point only
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have hev : ∀ᶠ r in atTop, c r ∈ ⋃ q ∈ {q | u q = 0}, U q := by
    by_contra hnot
    obtain ⟨y, hy, hyc⟩ := (isOpen_biUnion fun q _ => (hU q).2).isClosed_compl.isCompact
      |>.exists_mapClusterPt_of_frequently (l := atTop) (f := c) (not_eventually.1 hnot)
    exact hy (mem_iUnion₂.2 ⟨y, (hclu y hyc).1, (hU y).1⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 0))
  obtain ⟨q₀, hq₀, hTq₀⟩ := mem_iUnion₂.1 (hT T le_rfl).1
  have hcc : ContinuousOn c (Ici T) := hc.continuousOn.mono fun r hr => (hT r hr).2
  have hin : c '' Ici T ⊆ U q₀ := by
    refine (isPreconnected_Ici.image _ hcc).subset_left_of_subset_union
      (v := ⋃ q ∈ {q | u q = 0} \ {q₀}, U q) (hU q₀).2 (isOpen_biUnion fun q _ => (hU q).2) ?_ ?_
      ⟨c T, ⟨T, self_mem_Ici, rfl⟩, hTq₀⟩
    · exact disjoint_iUnion₂_right.2 fun q hq => hdisj hq₀ hq.1 (Ne.symm hq.2)
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨q, hq, hrq⟩ := mem_iUnion₂.1 (hT r hr).1
      rcases eq_or_ne q q₀ with rfl | hne
      · exact Or.inl hrq
      · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, hne⟩, hrq⟩)
  have key : ∀ y, MapClusterPt y atTop c → y = q₀ := fun y hy => by
    by_contra hne
    obtain ⟨r, hr, hr'⟩ := ((hy.frequently ((hU y).2.mem_nhds (hU y).1)).and_eventually
      (eventually_ge_atTop T)).exists
    exact disjoint_left.1 (hdisj (hclu y hy).1 hq₀ hne) hr (hin ⟨r, hr', rfl⟩)
  rw [key p hp]
  exact tendsto_nhds_of_unique_mapClusterPt key

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {d : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin d → M}

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- A gradient-like field leaves the edges of the annuli at once. -/
theorem IsGradientLike.not_eventually_mem_edges (hgl : IsGradientLike γ w f a b)
    (hT : γ.tori = ∅) {c : ℝ → M} {r : ℝ} (hc : IsMIntegralCurveAt c w r) :
    ¬ ∀ᶠ s in 𝓝 r, c s ∈ γ.edges := by
  intro hev
  obtain ⟨i, z, hiz⟩ := hev.self_of_nhds
  obtain ⟨t, ht, hy⟩ : ∃ t : ℝ, |t| = 1 ∧ γ.collar i (z, t) = c r := by
    rcases hiz with h | h
    exacts [⟨-1, by norm_num, h.symm⟩, ⟨1, by norm_num, h.symm⟩]
  obtain ⟨C, hCd, hC, hC0⟩ : ∃ C : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ C ∧ Topology.IsOpenEmbedding C ∧
        ∀ b, C (halfLineMk 0, b) = b := by
    obtain ⟨C, h₁, h₂, h₃, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
    exact ⟨C, h₁, h₂, h₃⟩
  have hd := hCd (halfLineMk 0, γ.collarToBoundary i (z, t))
  set φ : M → ℝ := fun q => γ.boundaryCoordinate (hd.localInverse q).2 with hφ
  have hsrc : c r ∈ hd.localInverse.source := by
    have h := hd.localInverse_mem_source
    rwa [hC0, show ((γ.collarToBoundary i (z, t) : (𝓡∂ 3).boundary M) : M) = c r from hy] at h
  have hφd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (c r) :=
    (((γ.contMDiff_boundaryCoordinate hT).comp contMDiff_snd).contMDiffAt.comp _
      (hd.localInverse.contMDiffOn_toFun.contMDiffAt
        (hd.localInverse.open_source.mem_nhds hsrc))).mdifferentiableAt (by simp)
  -- on the boundary the function is the coordinate
  have hb : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ hd.localInverse.source →
      φ y = γ.boundaryCoordinate y := fun y hys => by
    have h := hd.localInverse_right_inv hys
    conv_rhs at h => rw [← hC0 y]
    exact congrArg γ.boundaryCoordinate (congrArg Prod.snd (hC.injective h))
  have hbc : ∀ (j : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collar j p ∈ hd.localInverse.source →
      φ (γ.collar j p) = Profile.saturate p.2 := fun j p hp =>
    (hb (γ.collarToBoundary j p) hp).trans (γ.boundaryCoordinate_apply j p)
  have hcc : ContinuousAt c r := hc.continuousAt
  have hnear : ∀ᶠ s in 𝓝 r, c s ∈ hd.localInverse.source :=
    hcc.preimage_mem_nhds (hd.localInverse.open_source.mem_nhds hsrc)
  have hval : ∀ᶠ s in 𝓝 r, φ (c s) = 1 ∨ φ (c s) = -1 := by
    filter_upwards [hev, hnear] with s ⟨j, x, hs⟩ hsn
    rcases hs with hs | hs <;> rw [hs] at hsn ⊢ <;> rw [hbc j _ hsn]
    · exact Or.inr (Profile.saturate_of_abs_le (by norm_num))
    · exact Or.inl (Profile.saturate_of_abs_le (by norm_num))
  have hφr : φ (c r) = t := by
    rw [← hy, hbc i (z, t) (hy ▸ hsrc)]
    exact Profile.saturate_of_abs_le (by rw [ht]; norm_num)
  have hconst : (fun s => φ (c s)) =ᶠ[𝓝 r] fun _ => t := by
    have hn : ∀ᶠ s in 𝓝 r, |φ (c s) - t| < 1 := by
      refine ((hφd.continuousAt.comp hcc).sub continuousAt_const).abs.eventually_lt
        continuousAt_const ?_
      simp [hφr]
    filter_upwards [hn, hval] with s hs hs'
    rcases hs' with e | e <;> rw [e] at hs ⊢ <;>
      rcases (abs_eq zero_le_one).1 ht with rfl | rfl <;> first | rfl | norm_num at hs
  have h0 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (c r) (w (c r))) = 0 :=
    (Manifold.hasDerivAt_comp_of_hasMFDerivAt hφd hc.hasMFDerivAt).unique
      ((hasDerivAt_const r t).congr_of_eventuallyEq hconst)
  -- the vertical velocity has derivative one
  obtain ⟨κ, hκ, hκv⟩ := (hgl.2.2.2.2.2.2.2.2 (c r)).2.2 i z t (abs_le.1 ht.le) hy
  set γv : ℝ → M := fun s => γ.collar i (z, s) with hγv
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γv t :=
    (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
      (by simp)
  have h1 : HasDerivAt (fun s => φ (γv s)) 1 t := by
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    have hm : ∀ᶠ s in 𝓝 t, γv s ∈ hd.localInverse.source :=
      hγd.continuousAt.preimage_mem_nhds (hd.localInverse.open_source.mem_nhds (by
        show γ.collar i (z, t) ∈ hd.localInverse.source
        rw [hy]; exact hsrc))
    have hl : ∀ᶠ s in 𝓝 t, |s| < 3 / 2 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by rw [ht]; norm_num)
    filter_upwards [hm, hl] with s hs hs'
    rw [hbc i (z, s) hs]
    exact Profile.saturate_of_abs_le hs'.le
  have h2 := (h1.hasFDerivAt.hasMFDerivAt).mfderiv
  have hφd' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (γv t) := by
    rw [show γv t = c r from hy]
    exact hφd
  rw [show (fun s => φ (γv s)) = φ ∘ γv from rfl, mfderiv_comp t hφd' hγd] at h2
  have h3 := DFunLike.congr_fun h2 (1 : ℝ)
  let L : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun q => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q
  let e₁ : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γv t (1 : ℝ)
  have h4 : L (c r) e₁ = 1 := by
    rw [← show γv t = c r from hy]
    exact h3.trans (one_smul ℝ _)
  have h5 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (c r) (w (c r))) = κ * 1 := by
    rw [← h4]
    exact (congrArg (L (c r)) hκv).trans ((L (c r)).map_smul κ e₁)
  rw [h0, mul_one] at h5
  exact hκ.ne h5

/-- Off the zeros the height increases strictly along an integral curve, also at its ends. -/
theorem IsGradientLike.height_lt (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅) {c : ℝ → M}
    {r r' : ℝ} (h : r < r') (hc : IsMIntegralCurveOn c w (Icc r r')) (h0 : w (c r) ≠ 0) :
    f (c r) < f (c r') := by
  have hat : ∀ s ∈ Ioo r r', IsMIntegralCurveAt c w s := fun s hs =>
    hc.isMIntegralCurveAt (Icc_mem_nhds hs.1 hs.2)
  have hd : ∀ s ∈ Ioo r r', HasDerivAt (fun u => f (c u))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c s) (w (c s))) s := fun s hs =>
    Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hgl.2.1 (c s)).mdifferentiableAt (by simp))
      (hat s hs).hasMFDerivAt
  have hcont : ContinuousOn (fun u => f (c u)) (Icc r r') :=
    hgl.2.1.continuous.comp_continuousOn hc.continuousOn
  have hmono : MonotoneOn (fun u => f (c u)) (Icc r r') := monotoneOn_of_deriv_nonneg
    (convex_Icc _ _) hcont
    (fun s hs =>
      (hd s (interior_Icc (a := r) (b := r') ▸ hs)).differentiableAt.differentiableWithinAt)
    fun s hs => by
      rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      exact hgl.mfderiv_nonneg_of_curve (hat s hs)
  refine (hmono (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h.le).lt_of_ne fun he => ?_
  obtain ⟨s₀, hs₀⟩ : (Ioo r r').Nonempty := nonempty_Ioo.2 h
  refine hgl.not_eventually_mem_edges hT (hat s₀ hs₀) ?_
  filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
  by_contra hedge
  have hw : w (c s) ≠ 0 := fun hz => h0 <| by
    rwa [apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc hc (Ioo_subset_Icc_self hs)
      (left_mem_Icc.2 h.le) hz]
  refine (hgl.2.2.2.2.2.2.2.1 _ hedge hw).ne' ?_
  refine (hd s hs).unique ((hasDerivAt_const s (f (c r))).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  exact le_antisymm ((hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 h.le) hu.2.le).trans he.ge)
    (hmono (left_mem_Icc.2 h.le) (Ioo_subset_Icc_self hu) hu.1.le)

/-- The same for the opposite field and height. -/
theorem IsGradientLike.height_lt_neg (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {c : ℝ → M} {r r' : ℝ} (h : r < r')
    (hc : IsMIntegralCurveOn c (fun q => -w q) (Icc r r')) (h0 : -w (c r) ≠ 0) :
    -f (c r) < -f (c r') := by
  have h1 : IsMIntegralCurveOn (c ∘ fun u => u * (-1)) w (Icc (-r') (-r)) := by
    refine (show IsMIntegralCurveOn (c ∘ fun u => u * (-1)) w {t | t * (-1) ∈ Icc r r'} by
      simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)).mono fun u hu => ?_
    show u * (-1) ∈ Icc r r'
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hne : w (c r') ≠ 0 := fun hz => h0 <| by
    have h2 := apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc h1 (r := -r') (r' := -r)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by
        rw [show (c ∘ fun u => u * (-1)) (-r') = c r' by simp]; exact hz)
    simp only [Function.comp_apply, mul_neg, mul_one, neg_neg] at h2
    rw [h2, hz, neg_zero]
  have h4 := hgl.height_lt hT (neg_lt_neg h) h1 (by
    rw [show (c ∘ fun u => u * (-1)) (-r') = c r' by simp]; exact hne)
  simp only [Function.comp_apply, mul_neg, mul_one, neg_neg] at h4
  linarith

/-- A gradient-like field has finitely many zeros. -/
theorem IsGradientLike.finite_zeros (hgl : IsGradientLike γ w f a b) : {q | w q = 0}.Finite :=
  ((finite_range a).union (finite_range b)).subset fun q hq => (hgl.2.2.2.1 q).1 hq

/-- An integral curve for all positive times tends to a zero higher up. -/
theorem IsGradientLike.exists_tendsto_atTop (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {c : ℝ → M} (hc : IsMIntegralCurveOn c w (Ici 0)) (h0 : w (c 0) ≠ 0) :
    ∃ p, w p = 0 ∧ f (c 0) < f p ∧ Tendsto c atTop (𝓝 p) :=
  exists_tendsto_zero_of_strict hgl.1 hgl.2.1.continuous hgl.finite_zeros
    (fun _ _ _ => hgl.height_lt hT) hc h0

/-- An integral curve for all negative times comes from a zero lower down. -/
theorem IsGradientLike.exists_tendsto_atBot (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {c : ℝ → M} (hc : IsMIntegralCurveOn c w (Iic 0)) (h0 : w (c 0) ≠ 0) :
    ∃ p, w p = 0 ∧ f p < f (c 0) ∧ Tendsto c atBot (𝓝 p) := by
  have h1 : IsMIntegralCurveOn (c ∘ fun u => u * (-1)) (fun q => -w q) (Ici 0) := by
    refine (show IsMIntegralCurveOn (c ∘ fun u => u * (-1)) (fun q => -w q)
        {t | t * (-1) ∈ Iic (0 : ℝ)} by
      simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)).mono fun u (hu : 0 ≤ u) => ?_
    show u * (-1) ≤ 0
    linarith
  have hneg : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, -w q⟩ : TangentBundle (𝓡∂ 3) M) := by
    simpa using hgl.1.const_smul_section (a := (-1 : ℝ))
  obtain ⟨p, hp, hlt, hlim⟩ := exists_tendsto_zero_of_strict hneg hgl.2.1.continuous.neg
    (by simpa using hgl.finite_zeros) (fun _ _ _ => hgl.height_lt_neg hT) h1
    (by
      rw [show (c ∘ fun u => u * (-1)) 0 = c 0 by simp]
      simpa using h0)
  refine ⟨p, neg_eq_zero.1 hp, by simpa using hlt, ?_⟩
  simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop

/-- Between two heights that are not extreme an integral curve does not pass from the interior
to the boundary or back. -/
theorem IsGradientLike.mem_interior_iff_of_abs_lt (hgl : IsGradientLike γ w f a b)
    (hT : γ.tori = ∅) {c : ℝ → M} {r r' : ℝ} (h : r ≤ r')
    (hc : IsMIntegralCurveOn c w (Icc r r')) (hr : |f (c r)| < 1) (hr' : |f (c r')| < 1) :
    c r ∈ (𝓡∂ 3).interior M ↔ c r' ∈ (𝓡∂ 3).interior M := by
  rcases h.eq_or_lt with rfl | hlt
  · rfl
  by_cases h0 : w (c r) = 0
  · rw [apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc hc (left_mem_Icc.2 h)
      (right_mem_Icc.2 h) h0]
  have hmem : ∀ u ∈ Icc r r', |f (c u)| ≤ max |f (c r)| |f (c r')| := fun u hu => by
    have hl : f (c r) ≤ f (c u) := hu.1.eq_or_lt.elim (fun e => e ▸ le_rfl)
      fun h' => (hgl.height_lt hT h' (hc.mono (Icc_subset_Icc_right hu.2)) h0).le
    have hu' : f (c u) ≤ f (c r') := hu.2.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h' => by
      refine (hgl.height_lt hT h' (hc.mono (Icc_subset_Icc_left hu.1)) fun hz => h0 ?_).le
      rwa [apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc hc hu (left_mem_Icc.2 h) hz]
    exact abs_le_max_abs_abs hl hu'
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow hT
    ((abs_nonneg _).trans (le_max_left |f (c r)| |f (c r')|)) (max_lt hr hr')
    fun q => hgl.abs_lt_one_of_zero
  have hcv : IsMIntegralCurveOn c v (Icc r r') := fun u hu => by
    rw [hvw _ (hmem u hu)]
    exact hc u hu
  rw [hΘ.eq_flow_of_Icc hcv (right_mem_Icc.2 h)]
  exact (hΘ.mem_interior_iff _ _).symm

end Sutured
