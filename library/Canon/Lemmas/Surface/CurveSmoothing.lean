/-
A simple closed curve in minimal position to smooth curves can be taken smooth.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.TubeIsotopy
import Canon.Lemmas.Checks.ImmersedDiagram.LinkDiagram
import Canon.Lemmas.Checks.SurfaceCurves.TransverseMinimum
import Canon.Lemmas.Jordan.AroundHole
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Surface.CompactCurves
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.SignedFunction

/-!
# Smooth curves in minimal position

On a closed oriented surface let `α` be a compact set of smooth curves and `c` a simple closed curve
which need not be smooth.  After an isotopy `c` is smooth and has no more points on `α` than the
geometric intersection number `i(α, c)`.

First `c` is made transverse to `α` with `i(α, c)` common points.  A collar of `c` gives a
continuous function with the zero set `c`.  A smooth function on the surface has its sign on `α` and
on the two ends of the collar, and equals the parameter of `α` near the common points.  A small
regular value of this function is taken in the collar on finitely many disjoint smooth simple closed
curves, with at most one point on `α` for every common point.  One of these curves goes around the
collar, and it is isotopic to `c`.

## Main results

* `Surface.isotopicWithCompactSupport_unitCircle`: curves about the origin of the punctured plane.
* `Surface.exists_isSmoothSimpleClosedCurve_of_transverse`: a smooth curve near a transverse one.
* `Surface.exists_isSmoothSimpleClosedCurve_encard_le`: a smooth curve in minimal position.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Jordan Skein Skein.SurfaceDiagram

noncomputable section

namespace Surface

section PuncturedPlane

open Topology

/-- An isotopy of the plane away from the origin is an isotopy of the punctured plane. -/
theorem isotopicWithCompactSupport_of_isotopicIn {S T : Set {z : ℂ // z ≠ 0}}
    (h : IsotopicIn {0}ᶜ (Subtype.val '' S) (Subtype.val '' T)) :
    IsotopicWithCompactSupport S T := by
  obtain ⟨K, hK, h0, h1, A, hA, hAE, hfix⟩ := h
  have hA0 : (0 : ℂ) ∉ A := fun h => hAE h rfl
  have hKne : ∀ t z, z ≠ 0 ↔ K t z ≠ 0 := fun t z => by
    rw [ne_eq, ne_eq, ← (K t).injective.eq_iff, hfix t 0 hA0]
  refine ⟨fun t => (K t).subtype (hKne t), ?_, ?_, ⟨Subtype.val ⁻¹' A, ?_, fun t z hz =>
    Subtype.ext (hfix t z hz)⟩, ?_⟩
  · exact (hK.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · ext z
    show K 0 z = z
    rw [h0]
    rfl
  · rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hA
    · exact fun z hz => ⟨⟨z, hAE hz⟩, rfl⟩
  · refine Subtype.val_injective.image_injective ?_
    rw [← h1, image_image, image_image]
    rfl

/-- A Jordan curve about the origin is isotopic to the unit circle in the punctured plane. -/
theorem isotopicWithCompactSupport_unitCircle {J : Set {z : ℂ // z ≠ 0}}
    (hJ : IsJordanCurve (Subtype.val '' J)) (h0 : (0 : ℂ) ∈ inside (Subtype.val '' J)) :
    IsotopicWithCompactSupport J {z | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨R, hR, hJR⟩ : ∃ R : ℝ, 1 < R ∧ Subtype.val '' J ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hJ.isCompact.isBounded.subset_ball (0 : ℂ)
    exact ⟨max R 2, by simp, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hR0 : 0 < R := one_pos.trans hR
  have key : ∀ K : Set ℂ, IsJordanCurve K → (0 : ℂ) ∈ inside K → K ⊆ ball 0 R →
      IsotopicIn {0}ᶜ (sphere 0 R) K := fun K hK hK0 hKR =>
    isotopicIn_of_subset_inside hK (isJordanCurve_sphere hR0) (by rwa [inside_sphere hR0])
      isOpen_compl_singleton fun z hz hz0 => hz.2 (mem_singleton_iff.1 hz0 ▸ hK0)
  have h1 : Subtype.val '' {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} = sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_sphere_zero_iff_norm.2 hw
    · intro hz
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      exact ⟨⟨z, norm_pos_iff.1 (hz1 ▸ one_pos)⟩, hz1, rfl⟩
  refine isotopicWithCompactSupport_of_isotopicIn ?_
  rw [h1]
  exact BordismPresentation.Handle.isotopicIn_trans
    (BordismPresentation.Handle.isotopicIn_symm (key _ hJ h0 hJR))
    (key _ (isJordanCurve_sphere one_pos)
      (by rw [inside_sphere one_pos]; exact mem_ball_self one_pos) fun z hz => by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz]
        exact hR)

end PuncturedPlane

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Smoothing a transverse curve.**  Let the smooth curves `α` of a closed oriented surface be
transverse to the simple closed curve `c`, in charts of the surface.  A smooth simple closed curve
isotopic to `c` has no more common points with `α`. -/
theorem exists_isSmoothSimpleClosedCurve_of_transverse [CompactSpace F]
    [BoundarylessManifold (𝓡∂ 2) F] (o : Manifold.Orientation (𝓡∂ 2) F) {α c : Set F}
    (hα : IsCompact α) (hαs : ∀ p ∈ α, IsArcAt α p) (hc : IsSimpleClosedCurve c)
    (hfin : (α ∩ c).Finite)
    (htr : ∀ p ∈ α ∩ c, ∃ e : OpenPartialHomeomorph F ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (c ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (α ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    ∃ c', IsSmoothSimpleClosedCurve c' ∧ IsotopicWithCompactSupport c c' ∧
      (α ∩ c').encard ≤ (α ∩ c).encard := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar o (γ₀ := ⟨γ, hγ.continuous⟩) hγ
  change ∀ z, b (z, 0) = γ z at hb0
  -- the height in the collar
  let σ : F → ℝ := extend b Prod.snd 0
  have hσb : ∀ q, σ (b q) = q.2 := fun q => hb.injective.extend_apply _ _ q
  have hσc : ∀ q, ContinuousAt σ (b q) := fun q => by
    rw [← hb.continuousAt_iff, show σ ∘ b = Prod.snd from funext hσb]
    exact continuous_snd.continuousAt
  have hσ0 : ∀ q, b q ∈ range γ ↔ σ (b q) = 0 := fun q => by
    rw [hσb]
    constructor
    · rintro ⟨z, hz⟩
      rw [← hb0] at hz
      rw [← hb.injective hz]
    · intro h
      exact ⟨q.1, by rw [← hb0, ← h]⟩
  -- the closed collar and its two ends
  have hK₁ : IsCompact (b '' (univ ×ˢ Icc (-1) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image hb.continuous
  have hS : IsCompact (b '' (univ ×ˢ {-1, 1})) :=
    (isCompact_univ.prod (toFinite {(-1 : ℝ), 1}).isCompact).image hb.continuous
  have hK₀ : IsOpen (b '' (univ ×ˢ Ioo (-1) 1)) := hb.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  set K₁ := b '' (univ ×ˢ Icc (-1) 1) with hK₁def
  set K₀ := b '' (univ ×ˢ Ioo (-1) 1) with hK₀def
  set S := b '' (univ ×ˢ {-1, 1}) with hSdef
  have hS0 : Disjoint S K₀ := disjoint_left.2 <| by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨q', ⟨-, hq'⟩, h⟩
    rw [hb.injective h] at hq'
    rcases hq with hq | hq <;> linarith [hq'.1, hq'.2, mem_singleton_iff.1 hq]
  set P := α ∩ range γ with hP
  set Z := α ∩ K₁ ∪ S with hZdef
  have hZ : IsCompact Z := (hα.inter hK₁).union hS
  have hZσ : ∀ x ∈ Z, x ∉ P → ∃ q, b q = x ∧ q.2 ≠ 0 := by
    rintro x (⟨hxα, q, -, rfl⟩ | ⟨q, ⟨-, hq⟩, rfl⟩) hxP
    · exact ⟨q, rfl, fun h => hxP ⟨hxα, (hσ0 q).2 ((hσb q).trans h)⟩⟩
    · refine ⟨q, rfl, ?_⟩
      rcases hq with hq | hq <;> rw [mem_singleton_iff.1 hq] <;> norm_num
  have hZσ' : ∀ x ∈ Z, x ∉ P → ∀ᶠ y in 𝓝 x, 0 < σ x * σ y := fun x hx hxP => by
    obtain ⟨q, rfl, hq⟩ := hZσ x hx hxP
    have h1 : ContinuousAt (fun y => σ (b q) * σ y) (b q) := continuousAt_const.mul (hσc q)
    exact h1.eventually_const_lt (by simpa only [hσb] using mul_self_pos.2 hq)
  -- a function along the curves near each crossing
  have hloc : ∀ p ∈ P, ∃ f : F → ℝ, ∃ U ∈ 𝓝 p, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ f U ∧
      InjOn f (α ∩ U) ∧ ∀ x ∈ α ∩ U, x ≠ p → 0 < f x * σ x := by
    rintro p hp
    obtain ⟨z, hz⟩ := hp.2
    rw [← hb0] at hz
    have ht : Tendsto (fun t : ℝ => b (z, t)) (𝓝 0) (𝓝 p) := hz ▸
      (hb.continuous.comp (by fun_prop : Continuous fun t : ℝ => (z, t))).tendsto 0
    refine exists_contMDiffOn_mul_pos_of_isArcAt (hαs p hp.1) (K := range γ) ?_ ?_ ?_ (htr p hp)
    · filter_upwards [hb.isOpen_range.mem_nhds (hz ▸ mem_range_self _)] with y hy
      obtain ⟨q, rfl⟩ := hy
      exact ⟨hσc q, hσ0 q⟩
    · exact ht.frequently ((frequently_gt_nhds 0).mono fun t ht => by rwa [hσb])
    · exact ht.frequently ((frequently_lt_nhds 0).mono fun t ht => by rwa [hσb])
  choose! f U hU hfU hfi hfσ using hloc
  have hPK : ∀ p ∈ P, K₀ ∈ 𝓝 p := fun p hp => by
    obtain ⟨z, hz⟩ := hp.2
    exact hK₀.mem_nhds ⟨(z, 0), ⟨mem_univ _, by norm_num⟩, (hb0 z).trans hz⟩
  obtain ⟨g, hg, hgf, hgσ⟩ := exists_contMDiff_mul_pos (I := 𝓡∂ 2) hZ.isClosed hfin hZσ' (f := f)
    fun p hp => ⟨U p ∩ K₀, inter_mem (hU p hp) (hPK p hp), (hfU p hp).mono inter_subset_left,
      fun x hx hxP => hx.1.elim
        (fun h => hfσ p hp x ⟨h.1, hx.2.1⟩ fun hxp => hxP (hxp ▸ hp))
        fun h => (disjoint_left.1 hS0 h hx.2.2).elim⟩
  -- a small regular value
  let O : F → Set F := fun p => interior {x | x ∈ U p ∩ K₀ ∧ g x = f p x}
  have hPO : ∀ p ∈ P, p ∈ O p := fun p hp => mem_interior_iff_mem_nhds.2 <|
    inter_mem (inter_mem (hU p hp) (hPK p hp)) (hgf p hp)
  have hQ : IsCompact (Z \ ⋃ p ∈ P, O p) := hZ.diff (isOpen_biUnion fun p _ => isOpen_interior)
  have hne : ∀ x ∈ Z, x ∉ P → g x ≠ 0 := fun x hx hxP h0 => by
    have := hgσ x hx hxP
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1
    (hQ.image hg.continuous).isClosed.isOpen_compl 0 fun ⟨x, hx, hx0⟩ =>
      hne x hx.1 (fun hxP => hx.2 (mem_biUnion hxP (hPO x hxP))) hx0
  have hεQ' : ∀ x ∈ Z, (∀ p ∈ P, x ∉ O p) → ε ≤ |g x| := fun x hx hxO => by
    by_contra hlt
    exact hεQ (show g x ∈ Metric.ball (0 : ℝ) ε by simpa using hlt)
      ⟨x, ⟨hx, by simpa using hxO⟩, rfl⟩
  obtain ⟨r, hr, hreg⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 2)) hg hε
  -- the level
  have hOK : ∀ p, O p ⊆ K₀ := fun p x hx => (interior_subset hx).1.2
  have hSr : ∀ x ∈ S, ε ≤ |g x| := fun x hx => hεQ' x (.inr hx) fun p _ hxO =>
    disjoint_left.1 hS0 hx (hOK p hxO)
  set L := K₁ ∩ g ⁻¹' {r} with hL
  have hLc : IsCompact L := hK₁.inter_right (isClosed_singleton.preimage hg.continuous)
  have hLK : L ⊆ K₀ := by
    rintro _ ⟨⟨q, ⟨-, hq⟩, rfl⟩, hqr⟩
    refine ⟨q, ⟨mem_univ _, hq.1.lt_of_ne fun h => ?_, hq.2.lt_of_ne fun h => ?_⟩, rfl⟩
    all_goals
      have h1 := hSr (b q) ⟨q, ⟨mem_univ _, by simp [h]⟩, rfl⟩
      rw [mem_singleton_iff.1 hqr, abs_of_pos hr.1] at h1
      exact hr.2.not_ge h1
  have harc : ∀ x ∈ L, IsArcAt L x := fun x hx => by
    refine isArcAt_of_level hg (BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 2)) (hreg x hx.2) ?_
    filter_upwards [hK₀.mem_nhds (hLK hx)] with y hy
    rw [show g x = r from hx.2]
    exact ⟨fun h => h.2, fun h => ⟨image_mono (prod_mono_right Ioo_subset_Icc_self) hy, h⟩⟩
  obtain ⟨n, k, hk, hkd, hkL⟩ := exists_eq_iUnion_of_isArcAt hLc harc
  -- common points of the level and the smooth curves
  have hcount : (α ∩ L).encard ≤ P.encard := by
    have h1 : ∀ x ∈ α ∩ L, ∃ p ∈ P, x ∈ O p := fun x hx => by
      by_contra hcon
      push Not at hcon
      have h2 := hεQ' x (.inl ⟨hx.1, hx.2.1⟩) hcon
      rw [mem_singleton_iff.1 hx.2.2, abs_of_pos hr.1] at h2
      exact hr.2.not_ge h2
    choose! π hπ hπO using h1
    refine encard_le_encard_of_injOn hπ fun x hx y hy hxy => ?_
    have hx' := interior_subset (hπO x hx)
    have hy' := interior_subset (hπO y hy)
    rw [← hxy] at hy'
    exact hfi (π x) (hπ x hx) ⟨hx.1, hx'.1.1⟩ ⟨hy.1, hy'.1.1⟩
      (hx'.2.symm.trans ((mem_singleton_iff.1 hx.2.2).trans
        ((mem_singleton_iff.1 hy.2.2).symm.trans hy'.2)))
  -- a component around the collar
  let pol := BordismPresentation.Handle.polarHomeomorph
  let j : {z : ℂ // z ≠ 0} → F := b ∘ pol.symm
  have hj : Topology.IsOpenEmbedding j := hb.comp pol.symm.isOpenEmbedding
  have hval : Topology.IsOpenEmbedding (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) :=
    isOpen_ne.isOpenEmbedding_subtypeVal
  have hjlog : ∀ z, j z = b ((pol.symm z).1, Real.log ‖(z : ℂ)‖) := fun z => rfl
  have hkj : ∀ i, k i ⊆ range j := fun i x hx => by
    obtain ⟨q, -, rfl⟩ := hLK (hkL.superset (mem_iUnion.2 ⟨i, hx⟩))
    exact ⟨pol q, congrArg b (pol.symm_apply_apply q)⟩
  let v : ℂ → ℝ := extend Subtype.val (fun z => g (j z) - r) 0
  have hv : ∀ z : {z : ℂ // z ≠ 0}, v z = g (j z) - r := fun z =>
    Subtype.val_injective.extend_apply _ _ z
  have hvc : ContinuousOn v {0}ᶜ := fun z hz => by
    refine ContinuousAt.continuousWithinAt ?_
    rw [show z = ((⟨z, hz⟩ : {z : ℂ // z ≠ 0}) : ℂ) from rfl, ← hval.continuousAt_iff,
      show v ∘ Subtype.val = fun z => g (j z) - r from funext hv]
    exact ((hg.continuous.comp hj.continuous).sub continuous_const).continuousAt
  have he : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  have hkc : ∀ i, IsCompact (j ⁻¹' k i) := fun i =>
    (hj.isInducing.isCompact_preimage_iff (hkj i)).2 (hk i).isSimpleClosedCurve.isCompact
  have hc1 : ∀ i, IsCompact ((Subtype.val : {z : ℂ // z ≠ 0} → ℂ) '' (j ⁻¹' k i)) := fun i =>
    (hkc i).image continuous_subtype_val
  have hc2 : Pairwise (Disjoint on fun i =>
      (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) '' (j ⁻¹' k i)) := fun i i' hii =>
    (disjoint_image_iff Subtype.val_injective).2 ((hkd hii).preimage j)
  have hend : ∀ z : {z : ℂ // z ≠ 0}, ∀ t ∈ ({-1, 1} : Set ℝ), ‖(z : ℂ)‖ = Real.exp t →
      0 < g (j z) * t ∧ ε ≤ |g (j z)| := fun z t ht hz => by
    have h1 : j z = b ((pol.symm z).1, t) := by rw [hjlog, hz, Real.log_exp]
    have h2 : j z ∈ S := h1 ▸ ⟨_, ⟨mem_univ _, ht⟩, rfl⟩
    have h3 := hgσ _ (.inr h2) fun hP => disjoint_left.1 hS0 h2 (mem_of_mem_nhds (hPK _ hP))
    rw [h1, hσb, ← h1] at h3
    exact ⟨h3, hSr _ h2⟩
  have hc3 : ∀ z : ℂ, ‖z‖ = Real.exp (-1) → v z < 0 := fun z hz => by
    have h1 := (hend ⟨z, norm_pos_iff.1 (hz ▸ Real.exp_pos _)⟩ (-1) (by simp) hz).1
    rw [show v z = _ from hv ⟨z, norm_pos_iff.1 (hz ▸ Real.exp_pos _)⟩]
    linarith [hr.1]
  have hc4 : ∀ z : ℂ, ‖z‖ = Real.exp 1 → 0 < v z := fun z hz => by
    have h1 := hend ⟨z, norm_pos_iff.1 (hz ▸ Real.exp_pos _)⟩ 1 (by simp) hz
    rw [mul_one] at h1
    rw [abs_of_pos h1.1] at h1
    rw [show v z = _ from hv ⟨z, norm_pos_iff.1 (hz ▸ Real.exp_pos _)⟩]
    linarith [hr.2, h1.2]
  have hc5 : ∀ z : ℂ, z ∈ ⋃ i, (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) '' (j ⁻¹' k i) ↔
      ‖z‖ ∈ Icc (Real.exp (-1)) (Real.exp 1) ∧ v z = 0 := fun z => by
    rw [← image_iUnion, ← preimage_iUnion, ← hkL]
    have h1 : ∀ z : {z : ℂ // z ≠ 0}, j z ∈ L ↔
        ‖(z : ℂ)‖ ∈ Icc (Real.exp (-1)) (Real.exp 1) ∧ v z = 0 := fun z => by
      have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2
      rw [hv, sub_eq_zero, mem_Icc, ← Real.le_log_iff_exp_le hz, ← Real.log_le_iff_le_exp hz]
      refine and_congr ?_ Iff.rfl
      rw [hjlog, hb.injective.mem_set_image]
      exact (and_iff_right (mem_univ _))
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (h1 z).1 hz
    · intro hz
      exact ⟨⟨z, norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.1.1)⟩, (h1 _).2 hz, rfl⟩
  obtain ⟨i, hi⟩ := Jordan.exists_zero_mem_inside hc1 hc2 hvc (Real.exp_pos (-1)) he hc3 hc4 hc5
  refine ⟨k i, hk i, ?_, (encard_le_encard (inter_subset_inter_right α
    ((subset_iUnion k i).trans hkL.superset))).trans hcount⟩
  have hJ : IsSimpleClosedCurve (j ⁻¹' k i) := by
    obtain ⟨δ, hδ, hδr⟩ := (hk i).isSimpleClosedCurve
    choose l hl using fun z => hkj i (hδr.subset (mem_range_self z))
    have hl' : j ∘ l = δ := funext hl
    refine ⟨l, .of_comp (hj.isInducing.continuous_iff.2 (hl' ▸ hδ.continuous)) hj.continuous
      (hl' ▸ hδ), ?_⟩
    rw [← hδr, ← hl', range_comp, hj.injective.preimage_image]
  have h1 := (isotopicWithCompactSupport_unitCircle (isJordanCurve_image_val hJ) hi).symm
    |>.image_of_isOpenEmbedding hj
  rw [image_preimage_eq_of_subset (hkj i)] at h1
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨pol (z, 0), ?_, ?_⟩
    · exact (BordismPresentation.Handle.norm_polarHomeomorph _).trans Real.exp_zero
    · exact (congrArg b (pol.symm_apply_apply _)).trans (hb0 z)
  · rintro ⟨z, hz, rfl⟩
    rw [hjlog, hz, Real.log_one, hb0]
    exact mem_range_self _

/-- **Smooth minimal position.**  A simple closed curve `c` of a closed oriented surface is
isotopic to a smooth one which has at most `i(α, c)` common points with given smooth curves `α`. -/
theorem exists_isSmoothSimpleClosedCurve_encard_le [CompactSpace F]
    [BoundarylessManifold (𝓡∂ 2) F] (o : Manifold.Orientation (𝓡∂ 2) F) {α c : Set F}
    (hα : IsCompact α) (hαs : ∀ p ∈ α, IsArcAt α p) (hc : IsSimpleClosedCurve c) :
    ∃ c', IsSmoothSimpleClosedCurve c' ∧ IsotopicWithCompactSupport c c' ∧
      (α ∩ c').encard ≤ geometricIntersection α c ∧ (α ∩ c').Finite := by
  have hX : ∀ x : F, ∃ e : OpenPartialHomeomorph F ℂ, x ∈ e.source := fun x =>
    ⟨Manifold.planarChart (𝓡∂ 2) x, Manifold.mem_planarChart_source.2
      ⟨mem_chart_source _ x, BoundarylessManifold.isInteriorPoint⟩⟩
  have hαf := fun p hp => Checks.ImmersedDiagram.planarAt_of_isArcAt (hαs p hp)
  have hcf := fun p hp => hc.planarAt hX (p := p) hp
  have hne := geometricIntersection_ne_top hα hαf hc.isCompact hcf
  obtain ⟨c₁, hc₁, hcard, htr⟩ :=
    Checks.exists_isotopic_transverse_encard_eq hα hαf hc.isCompact hcf
  obtain ⟨φ, rfl⟩ := hc₁.exists_homeomorph
  obtain ⟨c', hs, hi, hle⟩ := exists_isSmoothSimpleClosedCurve_of_transverse o hα hαs
    (hc.image φ.isEmbedding) (encard_ne_top_iff.1 (hcard ▸ hne)) fun p hp => by
      obtain ⟨e, hpe, hp0, heα, hec⟩ := htr p hp
      rw [image_inter_source_eq_iff] at heα hec
      refine ⟨e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero), hpe, ?_, ?_, ?_⟩
      · show Complex.I * e p = 0
        rw [hp0, mul_zero]
      · refine (image_inter_source_eq_iff _ _ _).2 fun x hx => (hec x hx).trans ?_
        show (e x).re = 0 ↔ (Complex.I * e x).im = 0
        simp
      · refine (image_inter_source_eq_iff _ _ _).2 fun x hx => (heα x hx).trans ?_
        show (e x).im = 0 ↔ (Complex.I * e x).re = 0
        simp
  have hle' := hle.trans_eq hcard
  exact ⟨c', hs, hc₁.trans hi, hle', encard_ne_top_iff.1 (ne_top_of_le_ne_top hne hle')⟩

end Surface
