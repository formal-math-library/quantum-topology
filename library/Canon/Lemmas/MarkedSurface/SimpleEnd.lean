/-
A single strand end of a curve diagram at a boundary marked point.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.OpenArcCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A single strand end at a boundary marked point

A subset `K` of a space `S` has a *single strand end* at a point `p` when, in a half-planar
chart at `p`, it is one ray from the origin: `HalfPlanarAt K p (star {u})`.  This file shows how
that property behaves under the operations that occur in the relations of the skein algebra of
a marked surface.

* `MarkedSurface.not_halfPlanarAt_ray_of_union`: a union of two closed sets that both
  accumulate at `p` and meet near `p` only in `p` is not a single ray at `p`: a ray without its
  origin is connected near the origin.
* `MarkedSurface.IsResolution.halfPlanarAt_iff`: a resolution of a crossing has the same
  half-planar charts at the marked points as the diagram.
* `MarkedSurface.halfPlanarAt_union_iff`: adding a closed set that misses `p` does not change
  the half-planar charts at `p`.
* `MarkedSurface.IsDisk.not_halfPlanarAt_ray`: a set with a monogon at `p` is not a single ray
  at `p`.
* `MarkedSurface.Transverse.not_halfPlanarAt_ray`: the union of two transverse curve diagrams
  through a common marked point `p` is not a single ray at `p`.
-/

open Topology Filter

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The positive multiples `t * u` of a complex number `u` that lie in the closed upper
half-plane and have norm less than `r` are parametrised by an interval of the real line. -/
private theorem ordConnected_rayParameters (u : ℂ) (r : ℝ) :
    Set.OrdConnected {t : ℝ | 0 < t ∧ t * ‖u‖ < r ∧ 0 ≤ t * u.im} := by
  refine ⟨?_⟩
  rintro a ⟨ha, -, ha'⟩ b ⟨-, hb, -⟩ c ⟨hac, hcb⟩
  have hc : 0 < c := lt_of_lt_of_le ha hac
  refine ⟨hc, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcb (norm_nonneg u)) hb, ?_⟩
  have hu : 0 ≤ u.im := by
    by_contra hneg
    have : a * u.im < 0 := mul_neg_of_pos_of_neg ha (not_le.1 hneg)
    exact absurd ha' (not_le.2 this)
  exact mul_nonneg hc.le hu

/-- A union of two closed sets is not a single ray at a common limit point near which they
meet in that point only.  Let `X₁` and `X₂` be closed subsets of `S` that meet, in a
neighbourhood `U` of `p`, at most in `p`, and suppose that `p` is a limit of points of `X₁`
other than `p` and of points of `X₂` other than `p`.  Then in no half-planar chart at `p` is
`X₁ ∪ X₂` a single ray from the origin: the ray without its origin is connected near the
origin, while `X₁` and `X₂` would cut it into two disjoint closed parts. -/
theorem not_halfPlanarAt_ray_of_union {X₁ X₂ U : Set S} {p : S} (hU : U ∈ 𝓝 p)
    (h₁ : IsClosed X₁) (h₂ : IsClosed X₂) (h : X₁ ∩ X₂ ∩ U ⊆ {p})
    (hp₁ : p ∈ closure (X₁ \ {p})) (hp₂ : p ∈ closure (X₂ \ {p})) (u : ℂ) :
    ¬ HalfPlanarAt (X₁ ∪ X₂) p (star {u}) := by
  rintro ⟨e, hpe, hp0, himg⟩
  rw [image_inter_source_eq_iff] at himg
  -- a neighbourhood of `p` in the chart and in `U`, and a ball in its image
  set V : Set S := e.source ∩ interior U with hV
  have hVo : IsOpen V := e.open_source.inter isOpen_interior
  have hpV : p ∈ V := ⟨hpe, mem_interior_iff_mem_nhds.2 hU⟩
  have hVU : V ⊆ U := fun x hx => interior_subset hx.2
  have hVs : V ⊆ e.source := Set.inter_subset_left
  have himgo : IsOpen (e '' V) := e.isOpen_image_of_subset_source hVo hVs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 himgo (e p) (Set.mem_image_of_mem e hpV)
  -- the parameters of the ray and the part of the ray in the ball, without the origin
  set T : Set ℝ := {t : ℝ | 0 < t ∧ t * ‖u‖ < r ∧ 0 ≤ t * u.im} with hT
  have hTconn : IsPreconnected T := (ordConnected_rayParameters u r).isPreconnected
  have hTspace : PreconnectedSpace T := Subtype.preconnectedSpace hTconn
  have hmemHalf : ∀ t : T, ((t : ℝ) : ℂ) * u ∈ halfPlane := by
    rintro ⟨t, -, -, ht⟩
    show 0 ≤ ((t : ℂ) * u).im
    simpa using ht
  set φ : T → halfPlane := fun t => ⟨((t : ℝ) : ℂ) * u, hmemHalf t⟩ with hφ
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  set J : Set halfPlane := Set.range φ with hJ
  have hJconn : IsPreconnected J := isPreconnected_range hφc
  -- points of the ray in the ball are images of points of `V`
  have hJball : J ⊆ Metric.ball (e p) r := by
    rintro _ ⟨⟨t, ht0, htr, -⟩, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, hp0, dist_zero_right]
    show ‖((t : ℝ) : ℂ) * u‖ < r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact htr
  have hJtarget : J ⊆ e.target := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hball (hJball hz)
    exact e.map_source (hVs hx)
  have hJ'conn : IsPreconnected (e.symm '' J) :=
    hJconn.image _ (e.continuousOn_symm.mono hJtarget)
  -- the ray is nondegenerate
  have hu : u ≠ 0 := by
    rintro rfl
    have hmem : V ∩ (X₁ \ {p}) ≠ ∅ := by
      have := mem_closure_iff_nhds.1 hp₁ V (hVo.mem_nhds hpV)
      exact this.ne_empty
    obtain ⟨x, hxV, hxX, hxp⟩ := Set.nonempty_iff_ne_empty.2 hmem
    have hx0 : (e x : ℂ) ∈ star {(0 : ℂ)} := (himg x (hVs hxV)).1 (Or.inl hxX)
    have hx0' : (e x : ℂ) = 0 := by
      obtain ⟨v, hv, t, -, hvt⟩ := hx0
      rw [Finset.mem_singleton] at hv
      rw [hvt, hv, mul_zero]
    have : e x = e p := Subtype.ext (hx0'.trans hp0.symm)
    exact hxp (e.injOn (hVs hxV) hpe this)
  -- the inverse image of the ray lies in `X₁ ∪ X₂`, in `U`, and misses `p`
  have hJ'X : e.symm '' J ⊆ X₁ ∪ X₂ := by
    rintro _ ⟨z, hz, rfl⟩
    refine (himg _ (e.map_target (hJtarget hz))).2 ?_
    rw [e.right_inv (hJtarget hz)]
    obtain ⟨⟨t, ht0, -, -⟩, rfl⟩ := hz
    exact ⟨u, Finset.mem_singleton_self u, t, ht0.le, rfl⟩
  have hJ'U : e.symm '' J ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hball (hJball hz)
    rw [e.left_inv (hVs hx)]
    exact hVU hx
  have hJ'p : p ∉ e.symm '' J := by
    rintro ⟨z, hz, hzp⟩
    have hzep : (z : ℂ) = 0 := by rw [← hp0, ← hzp, e.right_inv (hJtarget hz)]
    obtain ⟨⟨t, ht0, ht1, ht2⟩, hzt⟩ := hz
    have h0 : ((t : ℝ) : ℂ) * u = 0 := by
      rw [← hzep, ← hzt]
    rcases mul_eq_zero.1 h0 with h | h
    · exact ht0.ne' (by exact_mod_cast h)
    · exact hu h
  -- every point of `X₁ ∪ X₂` near `p`, other than `p`, is on the inverse image of the ray
  have hnear : ∀ x ∈ V, e x ∈ Metric.ball (e p) r → x ∈ X₁ ∪ X₂ → x ≠ p → x ∈ e.symm '' J := by
    intro x hxV hxball hxX hxp
    have hxs := hVs hxV
    obtain ⟨v, hv, t, ht0, hvt'⟩ := (himg x hxs).1 hxX
    rw [Finset.mem_singleton] at hv
    subst hv
    have hvt : (e x : ℂ) = (t : ℂ) * v := hvt'
    have hne : (e x : ℂ) ≠ 0 := by
      intro h0
      exact hxp (e.injOn hxs hpe (Subtype.ext (h0.trans hp0.symm)))
    have ht : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [hvt, ← h]; simp) hne
    have htr : t * ‖v‖ < r := by
      have := hxball
      rw [Metric.mem_ball, Subtype.dist_eq, hp0, dist_zero_right, hvt] at this
      simpa [abs_of_pos ht] using this
    have him : 0 ≤ t * v.im := by
      have : 0 ≤ (e x : ℂ).im := (e x).2
      rw [hvt] at this
      simpa using this
    refine ⟨e x, ⟨⟨t, ht, htr, him⟩, Subtype.ext hvt.symm⟩, e.left_inv hxs⟩
  -- the inverse image of the ray lies in one of the two sets
  have hdisj : e.symm '' J ∩ (X₁ ∩ X₂) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxJ hx₁ hx₂
    have : x = p := h ⟨⟨hx₁, hx₂⟩, hJ'U hxJ⟩
    exact hJ'p (this ▸ hxJ)
  have hN : V ∩ e ⁻¹' Metric.ball (e p) r ∈ 𝓝 p :=
    inter_mem (hVo.mem_nhds hpV)
      ((e.continuousAt hpe).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hJ'conn) X₁ X₂ h₁ h₂ hJ'X hdisj with
    hsub | hsub
  · -- a point of `X₂` near `p` lies on the ray, hence in `X₁`
    obtain ⟨x, ⟨hxV, hxball⟩, hxX, hxp⟩ := mem_closure_iff_nhds.1 hp₂ _ hN
    have hx₁ : x ∈ X₁ := hsub (hnear x hxV hxball (Or.inr hxX) hxp)
    exact hxp (h ⟨⟨hx₁, hxX⟩, hVU hxV⟩)
  · obtain ⟨x, ⟨hxV, hxball⟩, hxX, hxp⟩ := mem_closure_iff_nhds.1 hp₁ _ hN
    have hx₂ : x ∈ X₂ := hsub (hnear x hxV hxball (Or.inl hxX) hxp)
    exact hxp (h ⟨⟨hxX, hx₂⟩, hVU hxV⟩)

/-- A resolution of a crossing has the same half-planar charts at the marked points as the
diagram.  If `K₁` and `K₂` are the two resolutions of `K` at a crossing `q` and `p` is a marked
point, then `K₁`, and likewise `K₂`, is the set `A` in a half-planar chart at `p` if and only
if `K` is: the three sets agree outside a compact square around `q` that contains no marked
point. -/
theorem IsResolution.halfPlanarAt_iff [T2Space S] {M K K₁ K₂ : Set S} {q : S}
    (h : IsResolution M K q K₁ K₂) {p : S} (hp : p ∈ M) (A : Set ℂ) :
    (HalfPlanarAt K₁ p A ↔ HalfPlanarAt K p A) ∧ (HalfPlanarAt K₂ p A ↔ HalfPlanarAt K p A) := by
  obtain ⟨e, -, -, hD, hM, hKe, hK₁e, hK₂e, hout₁, hout₂⟩ := h
  have hclosed : IsClosed (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    (isCompact_square.image_of_continuousOn (e.continuousOn_symm.mono hD)).isClosed
  have hpD : p ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    rintro ⟨z, hz, rfl⟩
    have hzs : e.symm z ∈ e.source := e.map_target (hD hz)
    have := hM _ ⟨hzs, hp⟩
    rw [e.right_inv (hD hz)] at this
    exact absurd hz (not_le.2 this)
  have key : ∀ (ε : ℝ) (K' : Set S), e '' (K' ∩ e.source) = smoothing ε ∩ e.target →
      K' \ e.source = K \ e.source → (HalfPlanarAt K' p A ↔ HalfPlanarAt K p A) := by
    intro ε K' hK' hout
    have heq : K' ∩ (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1})ᶜ =
        K ∩ (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1})ᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hxD⟩
        exact ⟨(mem_resolution_iff_of_notMem e hKe hK' hout hxD).1 hx, hxD⟩
      · rintro ⟨hx, hxD⟩
        exact ⟨(mem_resolution_iff_of_notMem e hKe hK' hout hxD).2 hx, hxD⟩
    exact ⟨fun hK' => hK'.of_inter_eq hclosed.isOpen_compl hpD heq,
      fun hK => hK.of_inter_eq hclosed.isOpen_compl hpD heq.symm⟩
  exact ⟨key 1 K₁ hK₁e hout₁, key (-1) K₂ hK₂e hout₂⟩

/-- Adding a closed set that misses `p` does not change the half-planar charts at `p`: for a
closed set `C` with `p ∉ C`, the set `K ∪ C` is the set `A` in a half-planar chart at `p` if and
only if `K` is. -/
theorem halfPlanarAt_union_iff {K C : Set S} {p : S} (hC : IsClosed C) (hp : p ∉ C)
    (A : Set ℂ) : HalfPlanarAt (K ∪ C) p A ↔ HalfPlanarAt K p A := by
  have heq : (K ∪ C) ∩ Cᶜ = K ∩ Cᶜ := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxC⟩
      · exact ⟨hx, hxC⟩
      · exact absurd hx hxC
    · rintro ⟨hx, hxC⟩
      exact ⟨Or.inl hx, hxC⟩
  exact ⟨fun h => h.of_inter_eq hC.isOpen_compl hp heq,
    fun h => h.of_inter_eq hC.isOpen_compl hp heq.symm⟩

/-- The point `w * exp (θ i)` of the closed unit disc, for `w` on the unit circle. -/
private noncomputable def circlePoint (w : Metric.closedBall (0 : ℂ) 1) (hw : ‖(w : ℂ)‖ = 1)
    (θ : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(w : ℂ) * Complex.exp (θ * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, hw, Complex.norm_exp_ofReal_mul_I, mul_one]⟩

/-- The point `w * exp (θ i)` of the closed unit disc depends continuously on `θ`. -/
private theorem continuous_circlePoint (w : Metric.closedBall (0 : ℂ) 1)
    (hw : ‖(w : ℂ)‖ = 1) : Continuous (circlePoint w hw) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- For `θ = 0` the point `w * exp (θ i)` is `w`. -/
private theorem circlePoint_zero (w : Metric.closedBall (0 : ℂ) 1) (hw : ‖(w : ℂ)‖ = 1) :
    circlePoint w hw 0 = w := by
  apply Subtype.ext
  simp [circlePoint]

/-- The imaginary part of `w * exp (θ i) * conj w`, for `w` on the unit circle, is `sin θ`. -/
private theorem circlePoint_mul_conj_im (w : Metric.closedBall (0 : ℂ) 1)
    (hw : ‖(w : ℂ)‖ = 1) (θ : ℝ) :
    ((circlePoint w hw θ : ℂ) * (starRingEnd ℂ) (w : ℂ)).im = Real.sin θ := by
  have h1 : (w : ℂ) * (starRingEnd ℂ) (w : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have h2 : (circlePoint w hw θ : ℂ) * (starRingEnd ℂ) (w : ℂ) =
      Complex.exp (θ * Complex.I) := by
    show (w : ℂ) * Complex.exp (θ * Complex.I) * (starRingEnd ℂ) (w : ℂ) = _
    rw [mul_right_comm, h1, one_mul]
  rw [h2, Complex.exp_ofReal_mul_I_im]

/-- A set with a monogon at `p` is not a single ray at `p`.  Let `B` be a closed disc with
boundary circle `C` through `p`, and `K'` a closed set that meets `B` at most in `p`.  Then in
no half-planar chart at `p` is `K' ∪ C` a single ray from the origin: the two halves of the
circle `C` at `p` are two closed sets that accumulate at `p` and meet near `p` only in `p`. -/
theorem IsDisk.not_halfPlanarAt_ray [T2Space S] {B C K' : Set S} {p : S} (hD : IsDisk B C)
    (hK' : IsClosed K') (hBK : B ∩ K' ⊆ {p}) (hp : p ∈ C) (u : ℂ) :
    ¬ HalfPlanarAt (K' ∪ C) p (star {u}) := by
  obtain ⟨f, hf, hfB, hfC⟩ := hD
  rw [← hfC] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hw : ‖(w : ℂ)‖ = 1 := hw
  -- the two half circles
  set A₁ : Set (Metric.closedBall (0 : ℂ) 1) :=
    {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ ((z : ℂ) * (starRingEnd ℂ) (w : ℂ)).im} with hA₁
  set A₂ : Set (Metric.closedBall (0 : ℂ) 1) :=
    {z | ‖(z : ℂ)‖ = 1 ∧ ((z : ℂ) * (starRingEnd ℂ) (w : ℂ)).im ≤ 0} with hA₂
  have hcompact : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcn : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖ :=
    continuous_norm.comp continuous_subtype_val
  have hci : Continuous fun z : Metric.closedBall (0 : ℂ) 1 =>
      ((z : ℂ) * (starRingEnd ℂ) (w : ℂ)).im :=
    Complex.continuous_im.comp (continuous_subtype_val.mul continuous_const)
  have hA₁c : IsClosed A₁ :=
    (isClosed_eq hcn continuous_const).inter (isClosed_le continuous_const hci)
  have hA₂c : IsClosed A₂ :=
    (isClosed_eq hcn continuous_const).inter (isClosed_le hci continuous_const)
  have hX₁c : IsClosed (f '' A₁) := (hA₁c.isCompact.image hf.continuous).isClosed
  have hX₂c : IsClosed (f '' A₂) := (hA₂c.isCompact.image hf.continuous).isClosed
  have hunion : K' ∪ C = (K' ∪ f '' A₁) ∪ f '' A₂ := by
    rw [Set.union_assoc, ← Set.image_union, ← hfC]
    congr 2
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, hA₁, hA₂]
    constructor
    · intro hz
      rcases le_total 0 (((z : ℂ) * (starRingEnd ℂ) (w : ℂ)).im) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨hz, -⟩ | ⟨hz, -⟩) <;> exact hz
  -- the antipode of `w`
  have hnegmem : -(w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg, hw]
  set w' : Metric.closedBall (0 : ℂ) 1 := ⟨-(w : ℂ), hnegmem⟩ with hw'
  have hww' : w ≠ w' := by
    intro hEq
    have h0 : (w : ℂ) = -(w : ℂ) := congrArg Subtype.val hEq
    have h1 : (w : ℂ) = 0 := by
      have : (2 : ℂ) * (w : ℂ) = 0 := by linear_combination h0
      simpa using this
    rw [h1, norm_zero] at hw
    exact zero_ne_one hw
  have hU : ({f w'}ᶜ : Set S) ∈ 𝓝 (f w) :=
    isOpen_compl_singleton.mem_nhds (fun hEq => hww' (hf.injective hEq))
  -- the two half circles meet in `w` and its antipode only
  have hmeet : ∀ z, z ∈ A₁ → z ∈ A₂ → z = w ∨ z = w' := by
    rintro z ⟨hz, h1⟩ ⟨-, h2⟩
    have him : ((z : ℂ) * (starRingEnd ℂ) (w : ℂ)).im = 0 := le_antisymm h2 h1
    have hnorm : ‖(z : ℂ) * (starRingEnd ℂ) (w : ℂ)‖ = 1 := by
      rw [norm_mul, hz, RCLike.norm_conj, hw, mul_one]
    have hww : (w : ℂ) * (starRingEnd ℂ) (w : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      simp
    have hzw : (z : ℂ) = (z : ℂ) * (starRingEnd ℂ) (w : ℂ) * (w : ℂ) := by
      rw [mul_assoc, mul_comm ((starRingEnd ℂ) (w : ℂ)), hww, mul_one]
    set c : ℂ := (z : ℂ) * (starRingEnd ℂ) (w : ℂ) with hc
    have hcre : c = (c.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    have hre : c.re = 1 ∨ c.re = -1 := by
      have habs : |c.re| = 1 := by
        rw [hcre, Complex.norm_real, Real.norm_eq_abs] at hnorm
        exact hnorm
      rcases abs_eq (zero_le_one' ℝ) |>.1 habs with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hre with h | h
    · left
      apply Subtype.ext
      rw [hzw, hcre, h]
      simp
    · right
      apply Subtype.ext
      rw [hzw, hcre, h]
      simp [hw']
  -- `f w` is a limit of other points of each half circle
  have hlim : Tendsto (fun θ : ℝ => f (circlePoint w hw θ)) (𝓝 0) (𝓝 (f w)) := by
    have h1 : Continuous fun θ : ℝ => f (circlePoint w hw θ) :=
      hf.continuous.comp (continuous_circlePoint w hw)
    have h2 := h1.tendsto 0
    rwa [circlePoint_zero] at h2
  have hne : ∀ θ : ℝ, Real.sin θ ≠ 0 → f (circlePoint w hw θ) ≠ f w := by
    intro θ hθ hEq
    have h1 : circlePoint w hw θ = w := hf.injective hEq
    have h2 := circlePoint_mul_conj_im w hw θ
    rw [h1, Complex.mul_conj] at h2
    simp only [Complex.ofReal_im] at h2
    exact hθ h2.symm
  have hp₁ : f w ∈ closure (f '' A₁ \ {f w}) := by
    refine mem_closure_of_tendsto
      (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    refine ⟨⟨circlePoint w hw θ, ⟨?_, ?_⟩, rfl⟩, hne θ hsin.ne'⟩
    · show ‖(w : ℂ) * Complex.exp (θ * Complex.I)‖ = 1
      rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [circlePoint_mul_conj_im]
      exact hsin.le
  have hp₂ : f w ∈ closure (f '' A₂ \ {f w}) := by
    refine mem_closure_of_tendsto
      (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 Real.pi_pos)] with θ hθ
    have hsin : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
    refine ⟨⟨circlePoint w hw θ, ⟨?_, ?_⟩, rfl⟩, hne θ hsin.ne⟩
    · show ‖(w : ℂ) * Complex.exp (θ * Complex.I)‖ = 1
      rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [circlePoint_mul_conj_im]
      exact hsin.le
  have hp₁' : f w ∈ closure ((K' ∪ f '' A₁) \ {f w}) :=
    closure_mono (Set.sdiff_subset_sdiff_left Set.subset_union_right) hp₁
  -- near `f w` the two closed sets meet in `f w` only
  have hinter : (K' ∪ f '' A₁) ∩ f '' A₂ ∩ {f w'}ᶜ ⊆ {f w} := by
    rintro x ⟨⟨hx₁ | hx₁, hx₂⟩, hxw'⟩
    · refine hBK ⟨?_, hx₁⟩
      rw [← hfB]
      obtain ⟨z, -, rfl⟩ := hx₂
      exact Set.mem_range_self z
    · obtain ⟨z₁, hz₁, rfl⟩ := hx₁
      obtain ⟨z₂, hz₂, hz⟩ := hx₂
      have hzz : z₂ = z₁ := hf.injective hz
      subst hzz
      rcases hmeet z₂ hz₁ hz₂ with h | h
      · rw [h]
        exact Set.mem_singleton _
      · rw [h] at hxw'
        exact absurd (Set.mem_singleton _) hxw'
  rw [hunion]
  exact not_halfPlanarAt_ray_of_union hU (hK'.union hX₁c) hX₂c hinter hp₁' hp₂ u

/-- The union of two transverse curve diagrams through a common marked point is not a single
ray there.  Let `K₁` and `K₂` be curve diagrams on the marked surface `(S, M)` that meet
transversally, and `p` a marked point on both.  Then in no half-planar chart at `p` is
`K₁ ∪ K₂` a single ray from the origin: at least one strand of each diagram ends at `p`. -/
theorem Transverse.not_halfPlanarAt_ray [T2Space S] {M K₁ K₂ : Set S}
    (h₁ : IsCurveDiagram M K₁) (h₂ : IsCurveDiagram M K₂) (h : Transverse M K₁ K₂) {p : S}
    (hp : p ∈ K₁ ∩ K₂) (hpM : p ∈ M) (u : ℂ) : ¬ HalfPlanarAt (K₁ ∪ K₂) p (star {u}) := by
  obtain ⟨U, hU, hUp⟩ := h.2 p hp hpM
  have hsub : ∀ K : Set S, K \ M ⊆ K \ {p} := fun K x hx =>
    ⟨hx.1, fun hxp => hx.2 (Set.mem_singleton_iff.1 hxp ▸ hpM)⟩
  exact not_halfPlanarAt_ray_of_union hU h₁.isCompact.isClosed h₂.isCompact.isClosed hUp.subset
    (closure_mono (hsub K₁) (h₁.mem_closure_diff ⟨hp.1, hpM⟩))
    (closure_mono (hsub K₂) (h₂.mem_closure_diff ⟨hp.2, hpM⟩)) u

end MarkedSurface
