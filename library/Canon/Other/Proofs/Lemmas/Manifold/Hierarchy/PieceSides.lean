import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageMesh
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Data.ZMod.Basic

/-!
# The sides of a piece in a tetrahedron

Near each of its zeros in a tetrahedron a function transverse to the mesh increases along a
direction in which the tetrahedron goes on both ways, so the pieces of its zero set are open in it.
A piece then parts the tetrahedron in two: the map to the circle that is `exp (πi f / ε)` near the
piece and `-1` elsewhere has a real lift, and the parity of its floor jumps by one across the piece.

## Main results

* `Canon.Chartwise.IsTransverseTo.eventually_mem_connectedComponentIn`
* `Canon.Chartwise.IsTransverseTo.exists_sides`
-/

noncomputable section

open Set Metric Filter Topology Geometry
open scoped ContDiff

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → ℝ} {T : Finset E}

/-- The zeros of a transverse function near one of its zeros in a tetrahedron are in the component
of this zero. -/
theorem IsTransverseTo.eventually_mem_connectedComponentIn (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f) (hT : T ∈ K.faces) {y : E}
    (hy : y ∈ {z | f z = 0} ∩ convexHull ℝ (T : Set E)) :
    ∀ᶠ z in 𝓝 y, z ∈ {z | f z = 0} ∩ convexHull ℝ (T : Set E) →
      z ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) y := by
  classical
  obtain ⟨s₀, hTs, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top
    (s := (T : Set E)) (by simpa using K.indep hT)
  have := finite_of_fin_dim_affineIndependent ℝ hind
  have : Fintype s₀ := Fintype.ofFinite _
  let b : AffineBasis s₀ ℝ E := ⟨Subtype.val, hind, by rwa [Subtype.range_coe]⟩
  have hbr : range b = s₀ := Subtype.range_coe
  have hnn : convexHull ℝ (T : Set E) =
      {z | (∀ i, 0 ≤ b.coord i z) ∧ ∀ i : s₀, (i : E) ∉ T → b.coord i z = 0} := by
    refine Subset.antisymm (fun z hz => ⟨?_, fun i hi => ?_⟩) fun z hz => ?_
    · have := convexHull_mono hTs hz
      rwa [← hbr, b.convexHull_eq_nonneg_coord] at this
    · refine convexHull_min (t := b.coord i ⁻¹' {0}) (fun w hw => ?_)
        ((convex_singleton 0).affine_preimage _) hz
      exact b.coord_apply_ne (i := i) (j := ⟨w, hTs hw⟩) fun e => hi (e ▸ hw)
    · rw [← b.linear_combination_coord_eq_self z,
        ← Finset.sum_filter_of_ne (p := fun i : s₀ => (i : E) ∈ T) fun i _ hne => by
          by_contra hi
          exact hne (by rw [hz.2 i hi, zero_smul])]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hz.1 i) ?_ fun i hi =>
        subset_convexHull ℝ _ (Finset.mem_filter.1 hi).2
      rw [Finset.sum_filter_of_ne fun i _ hne => by_contra fun hi => hne (hz.2 i hi)]
      exact b.sum_coord_apply_eq_one z
  have hy'' := hy.2
  rw [hnn] at hy''
  have hy' := hy''.1
  have hposT : ∀ i : s₀, 0 < b.coord i y → (i : E) ∈ T := fun i hi =>
    by_contra fun h => hi.ne' (hy''.2 i h)
  -- the least face at `y` has an edge along which `f` increases
  set S : Finset E := (Finset.univ.filter fun i : s₀ => 0 < b.coord i y).image Subtype.val
  have hyS : y ∈ convexHull ℝ (S : Set E) := by
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : s₀ => 0 < b.coord i y), b.coord i y = 1 := by
      rw [Finset.sum_filter_of_ne fun i _ hne => (hy' i).lt_of_ne' hne]
      exact b.sum_coord_apply_eq_one y
    have hcomb : ∑ i ∈ Finset.univ.filter (fun i : s₀ => 0 < b.coord i y),
        b.coord i y • (i : E) = y := by
      refine Eq.trans ?_ (b.linear_combination_coord_eq_self y)
      exact Finset.sum_filter_of_ne fun i _ hne => (hy' i).lt_of_ne' fun h0 =>
        hne (by rw [h0, zero_smul])
    rw [← hcomb]
    exact (convex_convexHull ℝ (S : Set E)).sum_mem (fun i _ => hy' i) hsum fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hne : S.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨y, hyS⟩
  have hS : S ∈ K.faces := K.down_closed hT (fun v hv => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact hposT i (Finset.mem_filter.1 hi).2) hne
  obtain ⟨w, hw, hfw⟩ := hf S hS y hyS hy.1
  obtain ⟨i, k, hi, hk, hik⟩ : ∃ i k : s₀, 0 < b.coord i y ∧ 0 < b.coord k y ∧
      0 < fderiv ℝ f y ((i : E) - k) := by
    by_contra! hle
    refine hfw (LinearMap.mem_ker.1 ((show vectorSpan ℝ (S : Set E) ≤
      LinearMap.ker (fderiv ℝ f y).toLinearMap from ?_) hw))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    have h1 := hle i k (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hk).2
    have h2 := hle k i (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hi).2
    rw [← neg_sub, map_neg] at h2
    show fderiv ℝ f y ((i : E) - k) = 0
    linarith
  set v : E := (i : E) - k with hv
  have hik' : i ≠ k := fun e => hik.ne' (by simp [hv, e])
  have hcoord : ∀ (a : s₀) (z : E) (t : ℝ), b.coord a (z + t • v) =
      b.coord a z + t * (b.coord a (b i) - b.coord a (b k)) := fun a z t => by
    have h := (b.coord a).map_vadd z (t • v)
    rw [vadd_eq_add, vadd_eq_add, add_comm] at h
    rw [h, map_smul, smul_eq_mul, show v = (b i : E) -ᵥ b k from rfl,
      AffineMap.linearMap_vsub, vsub_eq_sub, add_comm]
  have hcc : ∀ a : s₀, Continuous (b.coord a) := fun a =>
    (b.coord a).continuous_of_finiteDimensional
  obtain ⟨U, hUo, hKU, hdU⟩ := hd
  have hdf := hdU.continuousOn_fderiv_of_isOpen hUo (by simp)
  have hyU : y ∈ U := hKU (K.convexHull_subset_space hT hy.2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 <|
    ((isOpen_lt continuous_const (hcc i)).inter ((isOpen_lt continuous_const (hcc k)).inter
      ((hdf.clm_apply continuousOn_const).isOpen_inter_preimage hUo (isOpen_Ioi (a := (0 : ℝ)))))
      ).mem_nhds
      (show y ∈ {z | b.coord i y / 2 < b.coord i z} ∩ ({z | b.coord k y / 2 < b.coord k z} ∩
        (U ∩ {z | 0 < fderiv ℝ f z v})) from ⟨half_lt_self hi, half_lt_self hk, hyU, hik⟩)
  have hdat : ∀ z ∈ ball y r, ContDiffAt ℝ ∞ f z := fun z hz =>
    hdU.contDiffAt (hUo.mem_nhds (hball hz).2.2.1)
  obtain ⟨τ, hτ, hτi, hτk, hτv⟩ : ∃ τ > (0 : ℝ), τ ≤ b.coord i y / 2 ∧ τ ≤ b.coord k y / 2 ∧
      τ * ‖v‖ < r / 2 := by
    refine ⟨min (min (b.coord i y / 2) (b.coord k y / 2)) (r / 2 / (‖v‖ + 1)),
      lt_min (lt_min (half_pos hi) (half_pos hk)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    calc min (min (b.coord i y / 2) (b.coord k y / 2)) (r / 2 / (‖v‖ + 1)) * ‖v‖
        ≤ r / 2 / (‖v‖ + 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < r / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hin : ∀ z ∈ ball y (r / 2), ∀ t ∈ Icc (-τ) τ, z + t • v ∈ ball y r := fun z hz t ht => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z + t • v - y‖ = ‖(z - y) + t • v‖ := by rw [add_sub_right_comm]
      _ ≤ ‖z - y‖ + |t| * ‖v‖ := by rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
      _ < r := by
          have := mul_le_mul_of_nonneg_right (abs_le.2 ⟨ht.1, ht.2⟩) (norm_nonneg v)
          linarith
  have hct : ∀ z ∈ ball y (r / 2), ∀ t ∈ Icc (-τ) τ,
      ContinuousAt (fun z : E => f (z + t • v)) z := fun z hz t ht =>
    (hdat _ (hin z hz t ht)).continuousAt.comp (f := fun z : E => z + t • v) (by fun_prop)
  have hmono : ∀ z ∈ ball y (r / 2), StrictMonoOn (fun t : ℝ => f (z + t • v)) (Icc (-τ) τ) :=
    fun z hz => by
      have hder : ∀ t ∈ Icc (-τ) τ,
          HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f (z + t • v) v) t := fun t ht =>
        ((hdat _ (hin z hz t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
          (by simpa using ((hasDerivAt_id t).smul_const v).const_add z)
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
      exact (hball (hin z hz t (interior_subset ht))).2.2.2
  have hy2 : y ∈ ball y (r / 2) := mem_ball_self (half_pos hr)
  have h0 : f y = 0 := hy.1
  have hsign : ∀ᶠ z in 𝓝 y, f (z + (-τ) • v) < 0 ∧ 0 < f (z + τ • v) := by
    refine ((hct y hy2 (-τ) ⟨le_rfl, by linarith⟩).eventually_lt_const ?_).and
      ((hct y hy2 τ ⟨by linarith, le_rfl⟩).eventually_const_lt ?_)
    · have := hmono y hy2 ⟨le_rfl, by linarith⟩ ⟨by linarith, hτ.le⟩ (neg_lt_zero.2 hτ)
      simpa [h0] using this
    · have := hmono y hy2 ⟨by linarith, hτ.le⟩ ⟨by linarith, le_rfl⟩ hτ
      simpa [h0] using this
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.1 hsign
  set N : Set E := ball y (min ρ (r / 2)) ∩ convexHull ℝ (T : Set E)
  have hN : ∀ z ∈ N, z ∈ ball y (r / 2) := fun z hz =>
    ball_subset_ball (min_le_right _ _) hz.1
  have hroot : ∀ z ∈ N, ∃ t ∈ Icc (-τ) τ, f (z + t • v) = 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := hρb (ball_subset_ball (min_le_left _ _) hz.1)
    exact intermediate_value_Icc (by linarith)
      (fun t ht => ((hdat _ (hin z (hN z hz) t ht)).continuousAt.comp
        (f := fun t : ℝ => z + t • v) (by fun_prop)).continuousWithinAt)
      ⟨h1.le, h2.le⟩
  choose! t ht ht0 using hroot
  have hc : ContinuousOn t N := fun z hz => by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    have hz0 := ht z hz
    have hup : ∀ᶠ z' in 𝓝[N] z, t z' < t z + e := by
      rcases lt_or_ge τ (t z + e / 2) with hlt | hge
      · exact eventually_nhdsWithin_of_forall fun z' hz' => by linarith [(ht z' hz').2]
      · have hpos : 0 < f (z + (t z + e / 2) • v) := by
          rw [← ht0 z hz]
          exact hmono z (hN z hz) hz0 ⟨by linarith [hz0.1], hge⟩ (by linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hct z (hN z hz) _ ⟨by linarith [hz0.1], hge⟩).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds hpos))] with z' hz' hz''
        by_contra! hle
        have := (hmono z' (hN z' hz')).monotoneOn ⟨by linarith [hz0.1], hge⟩ (ht z' hz')
          (show t z + e / 2 ≤ t z' by linarith)
        simp only [ht0 z' hz'] at this
        exact absurd this (not_le.2 hz'')
    have hdown : ∀ᶠ z' in 𝓝[N] z, t z - e < t z' := by
      rcases lt_or_ge (t z - e / 2) (-τ) with hlt | hge
      · exact eventually_nhdsWithin_of_forall fun z' hz' => by linarith [(ht z' hz').1]
      · have hneg : f (z + (t z - e / 2) • v) < 0 := by
          rw [← ht0 z hz]
          exact hmono z (hN z hz) ⟨hge, by linarith [hz0.2]⟩ hz0 (by linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hct z (hN z hz) _ ⟨hge, by linarith [hz0.2]⟩).preimage_mem_nhds
            (isOpen_Iio.mem_nhds hneg))] with z' hz' hz''
        by_contra! hle
        have := (hmono z' (hN z' hz')).monotoneOn (ht z' hz') ⟨hge, by linarith [hz0.2]⟩
          (show t z' ≤ t z - e / 2 by linarith)
        simp only [ht0 z' hz'] at this
        exact absurd this (not_le.2 hz'')
    filter_upwards [hup, hdown] with z' h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have himg : (fun z => z + t z • v) '' N ⊆ {z | f z = 0} ∩ convexHull ℝ (T : Set E) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨ht0 z hz, ?_⟩
    have hz2 := hz.2
    rw [hnn] at hz2 ⊢
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    swap
    · rw [hcoord, hz2.2 a ha,
        b.coord_apply_ne fun e : a = i => ha (e ▸ hposT i hi),
        b.coord_apply_ne fun e : a = k => ha (e ▸ hposT k hk)]
      simp
    rw [hcoord]
    obtain ⟨hbi, hbk, -, -⟩ := hball (ball_subset_ball (half_le_self hr.le) (hN z hz))
    have hbi' : b.coord i y / 2 < b.coord i z := hbi
    have hbk' : b.coord k y / 2 < b.coord k z := hbk
    rcases eq_or_ne a i with rfl | hai
    · rw [b.coord_apply_eq, b.coord_apply_ne hik']
      linarith [(ht z hz).1]
    · rcases eq_or_ne a k with rfl | hak
      · rw [b.coord_apply_eq, b.coord_apply_ne hai]
        linarith [(ht z hz).2]
      · rw [b.coord_apply_ne hai, b.coord_apply_ne hak, sub_zero, mul_zero, add_zero]
        exact hz2.1 a
  have hfix : ∀ z ∈ N, f z = 0 → z + t z • v = z := fun z hz hz0 => by
    have : t z = 0 := (hmono z (hN z hz)).injOn (ht z hz) ⟨by linarith, hτ.le⟩
      (by simp only [ht0 z hz, zero_smul, add_zero, hz0])
    rw [this, zero_smul, add_zero]
  have hyN : y ∈ N := ⟨mem_ball_self (lt_min hρ (half_pos hr)), hy.2⟩
  have hsub := ((((convex_ball y _).inter (convex_convexHull ℝ _)).isPreconnected).image _
    (continuousOn_id.add (hc.smul continuousOn_const))).subset_connectedComponentIn
    ⟨y, hyN, hfix y hyN h0⟩ himg
  filter_upwards [ball_mem_nhds y (lt_min hρ (half_pos hr))] with z hz hzZ
  exact hfix z ⟨hz, hzZ.2⟩ hzZ.1 ▸ hsub (mem_image_of_mem _ ⟨hz, hzZ.2⟩)

/-- A piece of the zeros of a transverse function in a tetrahedron parts it in two sides, which
change exactly across the piece, as the sign of the function does. -/
theorem IsTransverseTo.exists_sides (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hT : T ∈ K.faces) {x : E}
    (hx : x ∈ {z | f z = 0} ∩ convexHull ℝ (T : Set E)) :
    ∃ s : E → ZMod 2,
      (∀ C ⊆ convexHull ℝ (T : Set E) \
          connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) x,
        IsPreconnected C → ∀ a ∈ C, ∀ a' ∈ C, s a = s a') ∧
      ∀ y ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) x,
        ∃ U ∈ 𝓝 y, ∃ c : ZMod 2, ∀ z ∈ U ∩ (convexHull ℝ (T : Set E) \
            connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) x),
          s z = c + if 0 < f z then 1 else 0 := by
  classical
  set D := convexHull ℝ (T : Set E)
  set Z := {z | f z = 0} ∩ D
  set P := connectedComponentIn Z x
  have hDc : IsCompact D := T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨F, hF, hFf⟩ := hd.exists_contDiff_of_isCompact hDc (K.convexHull_subset_space hT)
  have hFD : ∀ z ∈ D, F z = f z := fun z hz => hFf.self_of_nhdsSet hz
  have hZc : IsCompact Z := by
    rw [show Z = {z | F z = 0} ∩ D from
      Set.ext fun z => and_congr_left fun hz => by simp [hFD z hz]]
    exact hDc.inter_left (isClosed_eq hF.continuous continuous_const)
  have hPZ : P ⊆ Z := connectedComponentIn_subset _ _
  have hloc : ∀ y ∈ Z, ∀ᶠ z in 𝓝 y, z ∈ Z → z ∈ connectedComponentIn Z y := fun y hy =>
    hf.eventually_mem_connectedComponentIn hd hT hy
  -- an open set about the piece, off the other pieces
  obtain ⟨W, hW, hPW, hWP⟩ : ∃ W : Set E, IsOpen W ∧ P ⊆ W ∧ Disjoint W (Z \ P) := by
    refine ⟨(closure (Z \ P))ᶜ, isClosed_closure.isOpen_compl, fun y hy hyc => ?_,
      disjoint_compl_left_iff_subset.2 subset_closure⟩
    obtain ⟨z, hz, hzZ, hzP⟩ := mem_closure_iff_nhds.1 hyc _ (hloc y (hPZ hy))
    exact hzP (show z ∈ connectedComponentIn Z x by
      rw [connectedComponentIn_eq hy]; exact hz hzZ)
  have hPcl : closure P ⊆ P := fun y hy => by
    have hyZ : y ∈ Z := closure_minimal hPZ hZc.isClosed hy
    obtain ⟨z, hz, hzP⟩ := mem_closure_iff_nhds.1 hy _ (hloc y hyZ)
    show y ∈ connectedComponentIn Z x
    rw [connectedComponentIn_eq hzP, ← connectedComponentIn_eq (hz (hPZ hzP))]
    exact mem_connectedComponentIn hyZ
  have hPc : IsCompact P := hZc.of_isClosed_subset (closure_subset_iff_isClosed.1 hPcl) hPZ
  obtain ⟨W₀, hW₀, hPW₀, hW₀W, hW₀c⟩ :=
    exists_open_between_and_isCompact_closure hPc hW hPW
  obtain ⟨ε, hε, hfar⟩ : ∃ ε > (0 : ℝ), ∀ z ∈ (closure W₀ \ W₀) ∩ D, ε ≤ |F z| := by
    rcases ((closure W₀ \ W₀) ∩ D).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => absurd (he ▸ hz) (notMem_empty z)⟩
    obtain ⟨m, hm, hle⟩ := ((hW₀c.diff hW₀).inter_right hDc.isClosed).exists_isMinOn hne
      hF.continuous.abs.continuousOn
    refine ⟨|F m|, abs_pos.2 fun h0 => ?_, fun z hz => hle hz⟩
    exact disjoint_left.1 hWP (hW₀W hm.1.1)
      ⟨⟨(hFD m hm.2).symm.trans h0, hm.2⟩, fun hP => hm.1.2 (hPW₀ hP)⟩
  let φ : E → ℝ := fun z => max (-1) (min 1 (F z / ε))
  have hφ : Continuous φ := continuous_const.max (continuous_const.min (hF.continuous.div_const ε))
  let g : D → Circle := fun z =>
    if (z : E) ∈ closure W₀ then Circle.exp (Real.pi * φ z) else Circle.exp Real.pi
  have hg : Continuous g := by
    refine continuous_if ?_ ((Circle.exp.continuous.comp
      (continuous_const.mul (hφ.comp continuous_subtype_val))).continuousOn)
      continuous_const.continuousOn
    intro z hz
    have hzc : (z : E) ∈ closure W₀ ∧ (z : E) ∉ W₀ := by
      refine ⟨(isClosed_closure.preimage continuous_subtype_val).frontier_subset hz, fun hzW => ?_⟩
      exact hz.2 (mem_interior.2 ⟨Subtype.val ⁻¹' W₀, fun a ha => subset_closure ha,
        hW₀.preimage continuous_subtype_val, hzW⟩)
    rcases le_abs.1 (hfar z ⟨hzc, z.2⟩) with h | h
    · rw [show φ z = 1 by
        show max (-1) (min 1 (F z / ε)) = 1
        rw [min_eq_left ((one_le_div₀ hε).2 h), max_eq_right (by norm_num)], mul_one]
    · rw [show φ z = -1 by
        have : F z / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith
        show max (-1) (min 1 (F z / ε)) = -1
        rw [min_eq_right (this.trans (by norm_num)), max_eq_left this], mul_neg, mul_one,
        Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩
  have : ContractibleSpace D := (convex_convexHull ℝ _).contractibleSpace ⟨x, hx.2⟩
  have : LocallyPathConnectedSpace D := (convex_convexHull ℝ _).locallyPathConnectedSpace
  obtain ⟨L, hL, hLg⟩ := exists_circleExp_lift hg ⟨x, hx.2⟩
  have hπ := Real.pi_pos
  have hint : ∀ (z : D) (k : ℤ), L z = k → (z : E) ∈ P := fun z k hk => by
    have hz := hLg z
    rw [hk, show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
      (Circle.exp_eq_one (r := (k : ℝ) * (2 * Real.pi))).2 ⟨k, rfl⟩] at hz
    by_cases hzc : (z : E) ∈ closure W₀
    · simp only [g, hzc, if_true] at hz
      obtain ⟨l, hl⟩ := Circle.exp_eq_one.1 hz.symm
      have hl' : φ z = 2 * l := mul_left_cancel₀ hπ.ne' (by rw [hl]; ring)
      have h1 : -1 ≤ φ z := le_max_left _ _
      have h2 : φ z ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      have hl0 : l = 0 := by
        have h3 : -1 < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
        have h4 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
        omega
      have hφ0 : max (-1) (min 1 (F z / ε)) = (0 : ℝ) := by simpa [hl0] using hl'
      have hf0 : F z = 0 := by
        rcases le_total (F z / ε) (-1) with h | h
        · rw [max_eq_left ((min_le_right _ _).trans h)] at hφ0; norm_num at hφ0
        rcases le_total (F z / ε) 1 with h' | h'
        · rw [min_eq_right h', max_eq_right h] at hφ0
          exact (div_eq_zero_iff.1 hφ0).resolve_right hε.ne'
        · rw [min_eq_left h', max_eq_right (by norm_num)] at hφ0; norm_num at hφ0
      exact by_contra fun hP =>
        disjoint_left.1 hWP (hW₀W hzc) ⟨⟨(hFD z z.2).symm.trans hf0, z.2⟩, hP⟩
    · simp only [g, hzc, if_false] at hz
      obtain ⟨l, hl⟩ := Circle.exp_eq_one.1 hz.symm
      have : (1 : ℝ) = 2 * l := mul_left_cancel₀ hπ.ne' (by rw [mul_one, ← mul_assoc]; linarith)
      exact absurd (show (1 : ℤ) = 2 * l by exact_mod_cast this) (by omega)
  let s : E → ZMod 2 := fun z => if hz : z ∈ D then (⌊L ⟨z, hz⟩⌋ : ℤ) else 0
  refine ⟨s, fun C hC hCc a ha a' ha' => ?_, fun y hy => ?_⟩
  · suffices key : ∀ a ∈ C, ∀ a' ∈ C, ∀ (h₁ : a ∈ D) (h₂ : a' ∈ D),
        ⌊L ⟨a, h₁⟩⌋ ≤ ⌊L ⟨a', h₂⟩⌋ by
      simp only [s, dif_pos (hC ha).1, dif_pos (hC ha').1]
      exact congrArg _ (le_antisymm (key a ha a' ha' _ _) (key a' ha' a ha _ _))
    intro a ha a' ha' h₁ h₂
    by_contra! hlt
    have hpre : IsPreconnected ((Subtype.val : D → E) ⁻¹' C) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hC.trans sdiff_subset)]
      exact hCc
    obtain ⟨z, hz, hzL⟩ := hpre.intermediate_value (a := (⟨a', h₂⟩ : D)) (b := ⟨a, h₁⟩) ha' ha
      hL.continuousOn ⟨(Int.floor_lt.1 hlt).le, Int.floor_le _⟩
    exact (hC hz).2 (hint z _ hzL)
  · have hyD : y ∈ D := (hPZ hy).2
    have hy0 : F y = 0 := (hFD y hyD).trans (hPZ hy).1
    have hgy : g ⟨y, hyD⟩ = 1 := by simp [g, subset_closure (hPW₀ hy), φ, hy0]
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 ((hLg ⟨y, hyD⟩).trans hgy)
    have hLy : L ⟨y, hyD⟩ = k := mul_left_cancel₀ hπ.ne' (by linarith)
    have hnear : {z : D | (z : E) ∈ W₀ ∧ |F z| < ε ∧ |L z - k - F z / (2 * ε)| < 1} ∈
        𝓝 (⟨y, hyD⟩ : D) := by
      refine ((hW₀.preimage continuous_subtype_val).inter
        ((isOpen_lt (hF.continuous.comp continuous_subtype_val).abs continuous_const).inter
          (isOpen_lt (((hL.sub continuous_const).sub ((hF.continuous.comp
            continuous_subtype_val).div_const _))).abs continuous_const))).mem_nhds ?_
      exact ⟨hPW₀ hy, by simp [hy0, hε], by simp [hLy, hy0]⟩
    rw [nhds_subtype, mem_comap] at hnear
    obtain ⟨U, hU, hUsub⟩ := hnear
    refine ⟨U, hU, (k - 1 : ℤ), fun z hz => ?_⟩
    obtain ⟨hzW, hzε, hclose⟩ := hUsub (show (⟨z, hz.2.1⟩ : D) ∈ Subtype.val ⁻¹' U from hz.1)
    have hfz : F z ≠ 0 := fun h0 =>
      disjoint_left.1 hWP (hW₀W (subset_closure hzW))
        ⟨⟨(hFD z hz.2.1).symm.trans h0, hz.2.1⟩, hz.2.2⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hzε
    have hφz : φ z = F z / ε := by
      show max (-1) (min 1 (F z / ε)) = _
      rw [min_eq_right ((div_le_one hε).2 h2.le), max_eq_right ((le_div_iff₀ hε).2 (by linarith))]
    have hexp := hLg ⟨z, hz.2.1⟩
    simp only [g, subset_closure hzW, if_true, hφz, Circle.exp_eq_exp] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hLz : L ⟨z, hz.2.1⟩ = F z / (2 * ε) + m := mul_left_cancel₀ hπ.ne' (by
      rw [show Real.pi * (F z / (2 * ε) + m) = (Real.pi * (F z / ε) + m * (2 * Real.pi)) / 2 by
        field_simp, ← hm]
      ring)
    have hmk : m = k := by
      rw [hLz, show F z / (2 * ε) + m - k - F z / (2 * ε) = ((m - k : ℤ) : ℝ) by push_cast; ring,
        ← Int.cast_abs] at hclose
      have : |m - k| < 1 := by exact_mod_cast hclose
      rw [abs_lt] at this
      omega
    have hq : |F z / (2 * ε)| < 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε), div_lt_iff₀ (by linarith)]
      linarith
    obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
    simp only [s, dif_pos hz.2.1, ← hFD z hz.2.1]
    by_cases hpos : 0 < F z
    · have : ⌊L ⟨z, hz.2.1⟩⌋ = k := by
        rw [Int.floor_eq_iff, hLz, hmk]
        constructor <;> linarith [div_pos hpos (by linarith : (0 : ℝ) < 2 * ε)]
      rw [this, if_pos hpos]
      push_cast
      ring
    · have : ⌊L ⟨z, hz.2.1⟩⌋ = k - 1 := by
        rw [Int.floor_eq_iff, hLz, hmk]
        push_cast
        have := div_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 hpos) hfz)
          (by linarith : (0 : ℝ) < 2 * ε)
        constructor <;> linarith
      rw [this, if_neg hpos, add_zero]

end Canon.Chartwise
