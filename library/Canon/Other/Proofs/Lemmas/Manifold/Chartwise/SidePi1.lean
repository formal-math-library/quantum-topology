import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSurface
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic

/-!
# The two sides of an end surface

Let a height with values in the unit interval be strictly increasing along an open product onto
the points of height strictly between the two extreme values. An end surface of the product then
is the regular zero level of a smooth function on the whole manifold which is negative at height
zero and positive at height one. Its two sides are connected, and as the surface has the
fundamental group of the product, a loop of the lower side which is null-homotopic below height
one is null-homotopic in that side.

## Main definitions

* `Canon.IsLevelProduct`, `Canon.IsSideFunction`

## Main results

* `Canon.IsSideFunction.isRegularSide`
* `Canon.IsSideFunction.injective_nonpos`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The product is the set of points of height strictly between zero and one, the height depending
on the line coordinate alone and increasing with it. -/
structure IsLevelProduct {Sig N : Type*} [TopologicalSpace Sig] [TopologicalSpace N]
    (f : C(N, ℝ)) (e : Sig × ℝ → N) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  mem : ∀ x, f x ∈ Icc (0 : ℝ) 1
  range_eq : range e = f ⁻¹' Ioo 0 1
  exists_level : ∃ k : ℝ → ℝ, StrictMono k ∧ ∀ a t, f (e (a, t)) = k t

/-- A smooth function on the manifold which is the end level on the product and `-1` and `1` at
the two extreme heights. -/
structure IsSideFunction {Sig N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (f : C(N, ℝ)) (e : Sig × ℝ → N) (H g : N → ℝ) :
    Prop where
  smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  eqOn : EqOn g H (range e)
  neg_one : ∀ x, f x = 0 → g x = -1
  one : ∀ x, f x = 1 → g x = 1

variable {Sig : Type*} [TopologicalSpace Sig] [CompactSpace Sig] [ConnectedSpace Sig] {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] {f : C(N, ℝ)} {e : Sig × ℝ → N} {H g : N → ℝ}

omit [CompactSpace Sig] [ConnectedSpace Sig] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The product read from the other extreme height. -/
theorem IsLevelProduct.reverse (h : IsLevelProduct f e) :
    IsLevelProduct (1 - f) (endReverse e) := by
  obtain ⟨k, hk, hfk⟩ := h.exists_level
  refine ⟨isOpenEmbedding_endReverse h.isOpenEmbedding, fun x => ?_, ?_, fun t => 1 - k (-t),
    fun t t' htt' => sub_lt_sub_left (hk (neg_lt_neg htt')) 1, fun a t => ?_⟩
  · obtain ⟨h0, h1⟩ := h.mem x
    exact ⟨by simp [h1], by simp [h0]⟩
  · rw [range_endReverse, h.range_eq]
    ext x
    simp only [mem_preimage, mem_Ioo, ContinuousMap.sub_apply, ContinuousMap.one_apply]
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
  · simp [endReverse, hfk]

omit [CompactSpace Sig] [ConnectedSpace Sig] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- A point is at an extreme height or in the product. -/
theorem IsLevelProduct.cases (h : IsLevelProduct f e) (x : N) :
    f x = 0 ∨ f x = 1 ∨ x ∈ range e := by
  obtain ⟨h0, h1⟩ := h.mem x
  rcases h0.eq_or_lt with h0 | h0
  · exact .inl h0.symm
  rcases h1.eq_or_lt with h1 | h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (h.range_eq ▸ ⟨h0, h1⟩))

omit [CompactSpace Sig] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- An end surface has a side function. -/
theorem IsEndSurface.exists_isSideFunction (hl : IsLevelProduct f e) (h : IsEndSurface e H) :
    ∃ g, IsSideFunction f e H g := by
  classical
  obtain ⟨k, hk, hfk⟩ := hl.exists_level
  obtain ⟨R, hR⟩ := h.eq_sign
  obtain ⟨a₀⟩ := (inferInstance : Nonempty Sig)
  have hk01 : ∀ t, k t ∈ Ioo (0 : ℝ) 1 := fun t => by
    have : e (a₀, t) ∈ f ⁻¹' Ioo 0 1 := hl.range_eq ▸ mem_range_self _
    rwa [mem_preimage, hfk] at this
  let g : N → ℝ := fun x => if x ∈ range e then H x else if f x = 0 then -1 else 1
  have hout : ∀ x, f x = 0 ∨ f x = 1 → x ∉ range e := fun x hx hxe => by
    rw [hl.range_eq, mem_preimage, mem_Ioo] at hxe
    rcases hx with hx | hx <;> linarith
  refine ⟨g, fun x => ?_, fun x hx => if_pos hx, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hl.cases x with h0 | h1 | he
    · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (h0 ▸ (hk01 (-R)).1 : f x < k (-R)))] with y hy
      rcases hl.cases y with hy0 | hy1 | ⟨⟨a, t⟩, rfl⟩
      · simp only [g, if_neg (hout y (.inl hy0)), if_pos hy0]
      · have : f y < k (-R) := hy
        exact absurd hy1 (by linarith [(hk01 (-R)).2])
      · have : k t < k (-R) := hfk a t ▸ hy
        exact (if_pos (mem_range_self _)).trans ((hR a t).1 (hk.lt_iff_lt.1 this).le)
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (h1 ▸ (hk01 R).2 : k R < f x))] with y hy
      rcases hl.cases y with hy0 | hy1 | ⟨⟨a, t⟩, rfl⟩
      · have : k R < f y := hy
        exact absurd hy0 (by linarith [(hk01 R).1])
      · simp only [g, if_neg (hout y (.inr hy1)), if_neg (hy1 ▸ one_ne_zero : f y ≠ 0)]
      · have : k R < k t := hfk a t ▸ hy
        exact (if_pos (mem_range_self _)).trans ((hR a t).2 (hk.lt_iff_lt.1 this).le)
    · refine (h.smooth.contMDiffAt (hl.isOpenEmbedding.isOpen_range.mem_nhds he)
        ).congr_of_eventuallyEq ?_
      filter_upwards [hl.isOpenEmbedding.isOpen_range.mem_nhds he] with y hy
      exact if_pos hy
  · simp only [g, if_neg (hout x (.inl hx)), if_pos hx]
  · simp only [g, if_neg (hout x (.inr hx)), if_neg (hx ▸ one_ne_zero : f x ≠ 0)]

omit [TopologicalSpace Sig] [CompactSpace Sig] [ConnectedSpace Sig] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The negative of an end surface is one of the product the other way up. -/
theorem IsEndSurface.reverse (h : IsEndSurface e H) : IsEndSurface (endReverse e) (-H) := by
  obtain ⟨R, hR⟩ := h.eq_sign
  refine ⟨h.toIsEndLevel.reverse, ⟨R, fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩, ?_, ?_, ?_,
    fun s => ?_⟩
  · simp [endReverse, (hR a (-t)).2 (by linarith)]
  · simp [endReverse, (hR a (-t)).1 (by linarith)]
  · rw [endZeros_reverse]
    exact h.isConnected_zeros
  · simpa [range_endReverse] using h.isConnected_pos
  · simpa [range_endReverse] using h.isConnected_neg
  · let φ : endZeros (endReverse e) (-H) ≃ₜ endZeros e H :=
      Homeomorph.setCongr (endZeros_reverse e H)
    let ψ : range e ≃ₜ range (endReverse e) := Homeomorph.setCongr (range_endReverse e).symm
    have hb := ((fundamentalGroup_map_bijective_of_homeomorph ψ _).comp (h.bijective (φ s))).comp
      (fundamentalGroup_map_bijective_of_homeomorph φ s)
    refine (congrArg Function.Bijective (funext fun q => ?_)).mp hb
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    rfl

omit [TopologicalSpace Sig] [CompactSpace Sig] [ConnectedSpace Sig] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- A side function read from the other extreme height. -/
theorem IsSideFunction.reverse (hg : IsSideFunction f e H g) :
    IsSideFunction (1 - f) (endReverse e) (-H) (-g) where
  smooth := hg.smooth.neg
  eqOn := fun x hx => congrArg Neg.neg (hg.eqOn (range_endReverse e ▸ hx))
  neg_one := fun x hx => by
    rw [Pi.neg_apply, hg.one x (sub_eq_zero.1 hx).symm]
  one := fun x hx => by
    rw [Pi.neg_apply, hg.neg_one x (sub_eq_self.1 hx), neg_neg]

omit [CompactSpace Sig] [ConnectedSpace Sig] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- Where a side function is negative. -/
theorem IsSideFunction.neg_iff (hl : IsLevelProduct f e) (hg : IsSideFunction f e H g) {x : N} :
    g x < 0 ↔ f x = 0 ∨ x ∈ range e ∧ H x < 0 := by
  rcases hl.cases x with h0 | h1 | he
  · simp [hg.neg_one x h0, h0]
  · have : x ∉ range e := fun hxe => by
      have := (hl.range_eq ▸ hxe : x ∈ f ⁻¹' Ioo 0 1).2
      linarith
    simp [hg.one x h1, this, h1]
  · have h0 : f x ≠ 0 := fun h0 => (h0 ▸ (hl.range_eq ▸ he : x ∈ f ⁻¹' Ioo 0 1).1).false
    simp [hg.eqOn he, he, h0]

omit [CompactSpace Sig] [ConnectedSpace Sig] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- The zeros of a side function are the end surface. -/
theorem IsSideFunction.zeros_eq (hl : IsLevelProduct f e) (hg : IsSideFunction f e H g) :
    {x | g x = 0} = endZeros e H := by
  ext x
  refine ⟨fun hx => ?_, fun hx => (hg.eqOn hx.1).trans hx.2⟩
  rcases hl.cases x with h0 | h1 | he
  · exact absurd ((hg.neg_one x h0).symm.trans hx) (by norm_num)
  · exact absurd ((hg.one x h1).symm.trans hx) (by norm_num)
  · exact ⟨he, (hg.eqOn he).symm.trans hx⟩

omit [CompactSpace Sig] [ConnectedSpace Sig] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- The negative part of a side function is connected. -/
theorem IsSideFunction.isConnected_neg [PreconnectedSpace N] (hl : IsLevelProduct f e)
    (h : IsEndSurface e H) (hg : IsSideFunction f e H g) : IsConnected {x | g x < 0} := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨x₀, hx₀⟩ := h.isConnected_neg.nonempty
  set U := {x | g x < 0}
  have hU : IsOpen U := isOpen_lt hg.smooth.continuous continuous_const
  have hsub : {x ∈ range e | H x < 0} ⊆ U := fun x hx => (hg.neg_iff hl).2 (.inr hx)
  have hC : U ⊆ connectedComponentIn U x₀ := fun x hx => by
    by_contra hxC
    set P := connectedComponentIn U x
    have hP : P ⊆ f ⁻¹' {0} := fun y hy => by
      rcases (hg.neg_iff hl).1 (connectedComponentIn_subset U x hy) with h0 | hy'
      · exact h0
      · refine absurd ?_ hxC
        rw [connectedComponentIn_eq (h.isConnected_neg.isPreconnected.subset_connectedComponentIn
          hx₀ hsub hy'), ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn hx
    have hcl : IsClosed P := isClosed_of_closure_subset fun y hy => by
      have h0 : f y = 0 := (isClosed_singleton.preimage f.continuous).closure_subset
        (closure_mono hP hy)
      have hyU : y ∈ U := show g y < 0 by rw [hg.neg_one y h0]; norm_num
      obtain ⟨z, hz, hzP⟩ := mem_closure_iff_nhds.1 hy _
        (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyU))
      rw [show P = connectedComponentIn U z from connectedComponentIn_eq hzP,
        ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hyU
    have huniv := IsClopen.eq_univ ⟨hcl, hU.connectedComponentIn⟩
      ⟨x, mem_connectedComponentIn hx⟩
    have h0 : f x₀ = 0 := hP (huniv ▸ mem_univ x₀)
    exact (h0 ▸ (hl.range_eq ▸ hx₀.1 : x₀ ∈ f ⁻¹' Ioo 0 1).1).false
  rw [hC.antisymm (connectedComponentIn_subset _ _)]
  exact isConnected_connectedComponentIn_iff.2 (hsub hx₀)

omit [ConnectedSpace Sig] in
/-- The lower side of an end surface is a regular side of the negated side function. -/
theorem IsSideFunction.isRegularSide [PreconnectedSpace N] (hl : IsLevelProduct f e)
    (h : IsEndSurface e H) (hg : IsSideFunction f e H g) : Chartwise.IsRegularSide (-g) := by
  refine ⟨hg.smooth.neg, fun x hx => ?_, ?_, ?_, ?_⟩
  · have hxS : x ∈ endZeros e H := by
      rw [← hg.zeros_eq hl]
      exact neg_eq_zero.1 hx
    have hev : g =ᶠ[𝓝 x] H :=
      eventuallyEq_of_mem (hl.isOpenEmbedding.isOpen_range.mem_nhds hxS.1) hg.eqOn
    rw [mfderiv_neg, hev.mfderiv_eq]
    exact neg_ne_zero.2 (h.regular x hxS.1 hxS.2)
  · exact (isClosed_le continuous_const hg.smooth.continuous.neg).isCompact
  · have : {x | (-g) x = 0} = endZeros e H := by
      rw [← hg.zeros_eq hl]
      simp
    exact this ▸ h.isConnected_zeros
  · refine (hg.isConnected_neg hl h).subset_closure (fun x hx => ?_) fun x hx => ?_
    · exact neg_nonneg.2 (le_of_lt (show g x < 0 from hx))
    · rcases (neg_nonneg.1 (show 0 ≤ -(g x) from hx)).lt_or_eq with hlt | h0
      · exact subset_closure hlt
      have hxS : x ∈ endZeros e H := hg.zeros_eq hl ▸ h0
      obtain ⟨ε, c, hε, hc, hcW, hcH, hc0⟩ := h.toIsEndLevel.exists_slab hl.isOpenEmbedding
      rw [mem_closure_iff_nhds]
      intro O hO
      have hct : Tendsto (fun t : Ioo (-1 : ℝ) 1 => c (⟨x, hxS⟩, t)) (𝓝 ⟨0, by simp⟩) (𝓝 x) := by
        have : Continuous fun t : Ioo (-1 : ℝ) 1 => c (⟨x, hxS⟩, t) :=
          hc.continuous.comp (Continuous.prodMk continuous_const continuous_id)
        simpa [hc0] using this.tendsto ⟨0, by simp⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hct hO)
      have hmin : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      let τ : Ioo (-1 : ℝ) 1 := ⟨-min (δ / 2) (1 / 2), by
        constructor <;> linarith [min_le_right (δ / 2) (1 / 2)]⟩
      refine ⟨c (⟨x, hxS⟩, τ), hball ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_0_eq_abs, abs_neg, abs_of_pos hmin]
        linarith [min_le_left (δ / 2) (1 / 2)]
      · change g _ < 0
        rw [hg.eqOn (hcW (mem_range_self _)), hcH]
        exact mul_neg_of_pos_of_neg hε (neg_lt_zero.2 hmin)

omit [ConnectedSpace Sig] in
/-- A loop of the lower side of an end surface which is null-homotopic below height one is
null-homotopic in that side. -/
theorem IsSideFunction.injective_nonpos [PreconnectedSpace N] (hl : IsLevelProduct f e)
    (h : IsEndSurface e H) (hg : IsSideFunction f e H g)
    (hsub : {x | 0 ≤ -(g x)} ⊆ f ⁻¹' Iio 1) (x : {x | 0 ≤ -(g x)}) :
    Function.Injective (FundamentalGroup.map
      (⟨inclusion hsub, continuous_inclusion _⟩ : C({x | 0 ≤ -(g x)}, f ⁻¹' Iio 1)) x) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨ε, c, hε, hc, hcW, hcH, hc0⟩ := h.toIsEndLevel.exists_slab hl.isOpenEmbedding
  have := Subtype.connectedSpace h.isConnected_zeros
  have := Subtype.connectedSpace (isConnected_Ioo (show (-1 : ℝ) < 1 by norm_num))
  have hcc : IsConnected (range c) := isConnected_range hc.continuous
  let τ : endZeros e H × Ioo (-1 : ℝ) 1 ≃ₜ range c := hc.isEmbedding.toHomeomorph
  set Lo := {x ∈ range e | H x < 0} ∪ range c
  set Hi := {x ∈ range e | 0 < H x} ∪ range c
  set A := {x | g x < 0} ∪ range c
  have hHW : ∀ {U : Set ℝ}, IsOpen U → IsOpen {x ∈ range e | H x ∈ U} := fun hU =>
    h.smooth.continuousOn.isOpen_inter_preimage hl.isOpenEmbedding.isOpen_range hU
  have hLo : IsOpen Lo := (hHW isOpen_Iio).union hc.isOpen_range
  have hHi : IsOpen Hi := (hHW isOpen_Ioi).union hc.isOpen_range
  have hA : IsOpen A :=
    (isOpen_lt hg.smooth.continuous continuous_const).union hc.isOpen_range
  have hmid : A ∩ Hi ⊆ range c := fun y hy => hy.1.elim (fun hn => hy.2.elim (fun hp => by
    rcases (hg.neg_iff hl).1 hn with h0 | h0
    · exact absurd h0 (ne_of_gt (hl.range_eq ▸ hp.1 : y ∈ f ⁻¹' Ioo 0 1).1)
    · exact absurd h0.2 hp.2.le.not_gt) id) id
  have hmid' : Hi ∩ Lo ⊆ range c := fun y hy => hy.2.elim
    (fun hn => hy.1.elim (fun hp => absurd hn.2 hp.2.le.not_gt) id) id
  -- sets between the zeros and the slab have the fundamental group of the product
  have hslab : ∀ (D : Set N) (hD : D ⊆ range c) (hcD : range c ⊆ D),
      (∀ p : D, Function.Injective (FundamentalGroup.map
        (⟨inclusion (hD.trans hcW), continuous_inclusion _⟩ : C(D, range e)) p)) ∧
      ∀ s : endZeros e H, Function.Surjective (FundamentalGroup.map
        (⟨fun z => ⟨z, hcD ⟨(z, ⟨0, by norm_num⟩), hc0 z⟩⟩, by fun_prop⟩ :
          C(endZeros e H, D)) s) := by
    intro D hD hcD
    let i : C(endZeros e H, D) :=
      ⟨fun z => ⟨z, hcD ⟨(z, ⟨0, by norm_num⟩), hc0 z⟩⟩, by fun_prop⟩
    let r : C(D, endZeros e H) := ⟨fun y => (τ.symm ⟨y, hD y.2⟩).1, by fun_prop⟩
    let lev : D → Ioo (-1 : ℝ) 1 := fun y => (τ.symm ⟨y, hD y.2⟩).2
    have hlevc : Continuous lev := by fun_prop
    let sh : C(unitInterval × D, D) :=
      ⟨fun q => ⟨c (r q.2, ⟨q.1 * lev q.2, by
        have h1 := abs_lt.2 (lev q.2).2
        rw [mem_Ioo, ← abs_lt]
        rw [abs_mul, abs_of_nonneg q.1.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) q.1.2.2).trans_lt h1⟩),
        hcD (mem_range_self _)⟩,
        (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
    have hsh1 : ∀ y, sh (1, y) = y := fun y => Subtype.ext (by
      change c (r y, ⟨(1 : unitInterval) * lev y, _⟩) = y
      simp only [Icc.coe_one, one_mul, Subtype.coe_eta]
      exact congrArg Subtype.val (τ.apply_symm_apply ⟨y, hD y.2⟩))
    have hsh0 : ∀ y, sh (0, y) = i (r y) := fun y => Subtype.ext (by
      change c (r y, ⟨(0 : unitInterval) * lev y, _⟩) = (r y : N)
      simp [hc0])
    have hri : ∀ s, r (i s) = s := fun s => by
      have : (⟨(i s : N), hD (i s).2⟩ : range c) = τ (s, ⟨0, by norm_num⟩) :=
        Subtype.ext (hc0 s).symm
      change (τ.symm ⟨(i s : N), hD (i s).2⟩).1 = s
      rw [this, τ.symm_apply_apply]
    let F : ((i.comp r : C(D, D))).Homotopy (ContinuousMap.id D) :=
      { toContinuousMap := sh, map_zero_left := hsh0, map_one_left := hsh1 }
    refine ⟨fun p => ?_, fun s q => ?_⟩
    · have hirinj : Function.Injective (FundamentalGroup.map (i.comp r) p) :=
        fundamentalGroup_map_injective_of_homotopic ⟨F.symm⟩
          (fundamentalGroup_map_id_injective p)
      refine fundamentalGroup_map_injective_of_homotopic
        (f := ((⟨inclusion (hD.trans hcW), continuous_inclusion _⟩ : C(D, range e)).comp i).comp r)
        ⟨{ toFun := fun q => inclusion (hD.trans hcW) (sh q)
           continuous_toFun := (continuous_inclusion (hD.trans hcW)).comp sh.continuous
           map_zero_left := fun y => by rw [hsh0]; rfl
           map_one_left := fun y => by rw [hsh1]; rfl }⟩ fun u v huv => ?_
      refine fundamentalGroup_map_injective_of_comp (f := r) (g := i) hirinj
        ((h.bijective (r p)).1 ?_)
      induction u using Path.Homotopic.Quotient.ind with | mk γ =>
      induction v using Path.Homotopic.Quotient.ind with | mk δ =>
      exact huv
    · induction q using Path.Homotopic.Quotient.ind with | mk γ =>
      refine ⟨Path.Homotopic.Quotient.mk ((γ.map r.continuous).cast (hri s).symm (hri s).symm),
        Path.Homotopic.Quotient.eq.2 ⟨{ toFun := fun q => sh (q.1, γ q.2)
                                        continuous_toFun := by fun_prop
                                        map_zero_left := fun t => hsh0 _
                                        map_one_left := fun t => hsh1 _
                                        prop' := fun u t ht => ?_ }⟩⟩
      have hend : γ t = i s := by
        rcases ht with rfl | rfl
        exacts [γ.source, γ.target]
      change sh (u, γ t) = i (r (γ t))
      have hl0 : (lev (i s) : ℝ) = 0 := by
        have : (⟨(i s : N), hD (i s).2⟩ : range c) = τ (s, ⟨0, by norm_num⟩) :=
          Subtype.ext (hc0 s).symm
        change ((τ.symm ⟨(i s : N), hD (i s).2⟩).2 : ℝ) = 0
        rw [this, τ.symm_apply_apply]
      rw [hend]
      refine Subtype.ext ?_
      change c (r (i s), ⟨u * lev (i s), _⟩) = (r (i s) : N)
      simp [hl0, hc0]
  -- the upper slab has the fundamental group of its intersection with the lower one
  have hnice := fun (y : N) (_ : y ∈ range e) O hO => exists_simplyConnected_nhds y O hO
  obtain ⟨hinjHL, -⟩ := hslab (Hi ∩ Lo) hmid' fun y hy => ⟨.inr hy, .inr hy⟩
  have hHiW : Hi ⊆ range e := union_subset (fun _ hy => hy.1) hcW
  have hLoW : Lo ⊆ range e := union_subset (fun _ hy => hy.1) hcW
  have hHiinj := fundamentalGroup_map_injective_of_union_subset hHi hLo hHiW hLoW
    (fun y hy => by
      rcases lt_trichotomy (H y) 0 with h0 | h0 | h0
      · exact .inr (.inl ⟨hy, h0⟩)
      · exact .inl (.inr ⟨(⟨y, hy, h0⟩, ⟨0, by norm_num⟩), hc0 _⟩)
      · exact .inl (.inl ⟨hy, h0⟩)) hnice
    (fun p => fundamentalGroup_map_injective_of_comp
      (g := ⟨inclusion hHiW, continuous_inclusion _⟩) (hinjHL p))
    (fun p => fundamentalGroup_map_injective_of_comp
      (g := ⟨inclusion hLoW, continuous_inclusion _⟩) (hinjHL p))
  obtain ⟨hinj, hsurj⟩ := hslab (A ∩ Hi) hmid fun y hy => ⟨.inr hy, .inr hy⟩
  obtain ⟨s₀, hs₀⟩ := h.isConnected_zeros.nonempty
  set s : endZeros e H := ⟨s₀, hs₀⟩
  let p₀ : (A ∩ Hi : Set N) := ⟨s₀, .inr ⟨(s, ⟨0, by norm_num⟩), hc0 s⟩,
    .inr ⟨(s, ⟨0, by norm_num⟩), hc0 s⟩⟩
  have hbij : Function.Bijective (FundamentalGroup.map
      (⟨inclusion inter_subset_right, continuous_inclusion _⟩ : C((A ∩ Hi : Set N), Hi)) p₀) := by
    refine ⟨fundamentalGroup_map_injective_of_comp
      (g := ⟨inclusion hHiW, continuous_inclusion _⟩) (hinj p₀), fun q => ?_⟩
    obtain ⟨u, hu⟩ := (h.bijective s).2
      (FundamentalGroup.map (⟨inclusion hHiW, continuous_inclusion _⟩ : C(Hi, range e)) _ q)
    refine ⟨FundamentalGroup.map (⟨fun z => ⟨z, .inr ⟨(z, ⟨0, by norm_num⟩), hc0 z⟩,
        .inr ⟨(z, ⟨0, by norm_num⟩), hc0 z⟩⟩, by fun_prop⟩ :
          C(endZeros e H, (A ∩ Hi : Set N))) s u, hHiinj _ (Eq.trans ?_ hu)⟩
    induction u using Path.Homotopic.Quotient.ind with | mk γ =>
    rfl
  have hAc : IsPathConnected A := (hA.isConnected_iff_isPathConnected).1
    (IsConnected.union ⟨c (s, ⟨-(1 / 2), by norm_num⟩), by
      change g _ < 0
      rw [hg.eqOn (hcW (mem_range_self _)), hcH]
      exact mul_neg_of_pos_of_neg hε (by norm_num), mem_range_self _⟩
      (hg.isConnected_neg hl h) hcc)
  have hHic : IsPathConnected Hi := (hHi.isConnected_iff_isPathConnected).1
    (IsConnected.union ⟨c (s, ⟨1 / 2, by norm_num⟩), ⟨hcW (mem_range_self _), by
      rw [hcH]; exact mul_pos hε (by norm_num)⟩, mem_range_self _⟩ h.isConnected_pos hcc)
  have hIc : IsPathConnected (A ∩ Hi) := by
    rw [hmid.antisymm fun y hy => ⟨.inr hy, .inr hy⟩]
    exact (hc.isOpen_range.isConnected_iff_isPathConnected).1 hcc
  have hV : ∀ y ∈ range e, f y < 1 := fun y hy => (hl.range_eq ▸ hy : y ∈ f ⁻¹' Ioo 0 1).2
  have hAV : A ⊆ f ⁻¹' Iio 1 := union_subset (fun y hy => by
    rcases (hg.neg_iff hl).1 hy with h0 | h0
    · exact show f y < 1 by rw [h0]; norm_num
    · exact hV y h0.1) fun y hy => hV y (hcW hy)
  have hAinj := fundamentalGroup_map_injective_of_bijective_inter_subset hA hHi hAV
    (fun y hy => hV y (hHiW hy)) (fun y hy => by
      rcases hl.cases y with h0 | h1 | he
      · exact .inl (.inl ((hg.neg_iff hl).2 (.inl h0)))
      · exact absurd (show f y < 1 from hy) h1.not_lt
      · rcases lt_trichotomy (H y) 0 with h0 | h0 | h0
        · exact .inl (.inl ((hg.neg_iff hl).2 (.inr ⟨he, h0⟩)))
        · exact .inl (.inr ⟨(⟨y, he, h0⟩, ⟨0, by norm_num⟩), hc0 _⟩)
        · exact .inr (.inl ⟨he, h0⟩))
    (fun y _ O hO => exists_simplyConnected_nhds y O hO) hAc hHic hIc hbij
  -- the closed side is a retract of the open one
  have hKA : {x | 0 ≤ -(g x)} ⊆ A := fun y hy => by
    rcases (neg_nonneg.1 (show 0 ≤ -(g y) from hy)).lt_or_eq with hlt | h0
    · exact .inl hlt
    · exact .inr ⟨(⟨y, hg.zeros_eq hl ▸ h0⟩, ⟨0, by norm_num⟩), hc0 _⟩
  have hgc : ∀ z, g (c z) = ε * z.2 := fun z => (hg.eqOn (hcW (mem_range_self z))).trans (hcH _ _)
  let push : range c → {x | 0 ≤ -(g x)} := fun y =>
    ⟨c ((τ.symm y).1, ⟨min ((τ.symm y).2 : ℝ) 0,
      lt_min (τ.symm y).2.2.1 (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩), by
      change 0 ≤ -(g _)
      rw [hgc]
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hε.le (min_le_right _ _))⟩
  have hpushc : Continuous push := (hc.continuous.comp (by fun_prop)).subtype_mk _
  have hpush : ∀ y : range c, g y ≤ 0 → (push y : N) = y := fun y hy => by
    have hy' : c (τ.symm y) = y := congrArg Subtype.val (τ.apply_symm_apply y)
    rw [← hy', hgc] at hy
    have ht : ((τ.symm y).2 : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hy hε
    conv_rhs => rw [← hy']
    simp [push, min_eq_left ht]
  classical
  let r : A → {x | 0 ≤ -(g x)} := fun y =>
    if hy : g y ≤ 0 then ⟨y, neg_nonneg.2 hy⟩
    else push ⟨y, y.2.resolve_left fun hn => hy (le_of_lt hn)⟩
  have hr : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases y.2 with hy | hy
    · have hev : ∀ᶠ z : A in 𝓝 y, g (z : N) < 0 :=
        (hg.smooth.continuous.comp continuous_subtype_val).continuousAt.eventually
          (gt_mem_nhds hy)
      refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
      refine continuous_subtype_val.continuousAt.congr (hev.mono fun z hz => ?_)
      change (z : N) = (r z : N)
      simp only [r, dif_pos hz.le]
    · refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
      have hsub' : IsOpen {z : A | (z : N) ∈ range c} :=
        hc.isOpen_range.preimage continuous_subtype_val
      refine ContinuousOn.continuousAt ?_ (hsub'.mem_nhds hy)
      rw [continuousOn_iff_continuous_domRestrict]
      have hcv : Continuous fun z : {z : A | (z : N) ∈ range c} =>
          (push ⟨(z.1 : N), z.2⟩ : N) :=
        continuous_subtype_val.comp (hpushc.comp (by fun_prop))
      refine hcv.congr fun z => ?_
      change (push _ : N) = (r z.1 : N)
      by_cases hz : g z.1 ≤ 0
      · rw [hpush _ hz]
        simp only [r, dif_pos hz]
      · simp only [r, dif_neg hz]
  refine (fundamentalGroup_map_injective_iff _ x).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨K⟩ := Path.Homotopic.Quotient.exact hq
  let j : C({x | 0 ≤ -(g x)}, A) := ⟨inclusion hKA, continuous_inclusion _⟩
  have h1 := (fundamentalGroup_map_injective_iff _ _).1 (hAinj (j x))
    (Path.Homotopic.Quotient.mk (γ.map j.continuous)) (Path.Homotopic.Quotient.eq.2
      ⟨{ toFun := fun z => K z
         continuous_toFun := K.continuous
         map_zero_left := fun t => K.apply_zero t
         map_one_left := fun t => K.apply_one t
         prop' := fun t x hx => K.prop' t x hx }⟩)
  obtain ⟨L⟩ := Path.Homotopic.Quotient.exact h1
  have hrj : ∀ y, r (j y) = y := fun y =>
    dif_pos (neg_nonneg.1 y.2 : g y ≤ 0)
  exact Path.Homotopic.Quotient.eq.2
    ⟨{ toFun := fun z => r (L z)
       continuous_toFun := hr.comp L.continuous
       map_zero_left := fun t => by rw [L.apply_zero]; exact hrj _
       map_one_left := fun t => by rw [L.apply_one]; exact hrj _
       prop' := fun t x hx => (congrArg r (L.prop' t x hx)).trans (hrj _) }⟩

end Canon
