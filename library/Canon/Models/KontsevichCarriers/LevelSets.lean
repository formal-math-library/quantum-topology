import Canon.Models.KontsevichCarriers.Claims
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section

namespace SliceCutting

open Set Filter Topology

/-- A point where the derivative does not vanish is isolated in its level set. -/
theorem eventually_ne_of_deriv_ne_zero {f : ℝ → ℝ} {t : ℝ} (h : deriv f t ≠ 0) :
    ∀ᶠ x in 𝓝[≠] t, f x ≠ f t :=
  (differentiableAt_of_deriv_ne_zero h).hasDerivAt.eventually_ne h

/-- A critical point with nonzero second derivative is isolated in its level set (Rolle). -/
theorem eventually_ne_of_deriv_deriv_ne_zero {f : ℝ → ℝ} {t : ℝ} (hc : Continuous f)
    (h1 : deriv f t = 0) (h2 : deriv (deriv f) t ≠ 0) : ∀ᶠ x in 𝓝[≠] t, f x ≠ f t := by
  have h := eventually_ne_of_deriv_ne_zero h2
  rw [h1, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun x hx hxt hfx => ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff] at hx
  rcases lt_or_gt_of_ne (show x ≠ t from hxt) with hlt | hgt
  · obtain ⟨c, hcm, hc0⟩ := exists_deriv_eq_zero hlt hc.continuousOn hfx
    refine hball (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hcm.1, hcm.2])
      (show c ≠ t from ne_of_lt hcm.2) hc0
  · obtain ⟨c, hcm, hc0⟩ := exists_deriv_eq_zero hgt hc.continuousOn hfx.symm
    refine hball (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hcm.1, hcm.2])
      (show c ≠ t from ne_of_gt hcm.1) hc0

/-- An admissible meeting point (crossing, or nonzero second derivative) is isolated. -/
theorem eventually_ne_of_admissible {f : ℝ → ℝ} {t : ℝ} (hc : Continuous f)
    (h : deriv f t ≠ 0 ∨ deriv (deriv f) t ≠ 0) : ∀ᶠ x in 𝓝[≠] t, f x ≠ f t := by
  by_cases h1 : deriv f t = 0
  · exact eventually_ne_of_deriv_deriv_ne_zero hc h1 (h.resolve_left (not_not.2 h1))
  · exact eventually_ne_of_deriv_ne_zero h1

/-- A level set in a compact set is finite when each of its points is isolated in it. -/
theorem finite_levelSet {f : ℝ → ℝ} {K : Set ℝ} {c : ℝ} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ t ∈ K, f t = c → ∀ᶠ x in 𝓝[≠] t, x ∈ K → f x ≠ c) :
    {t ∈ K | f t = c}.Finite := by
  have hcpt : IsCompact {t ∈ K | f t = c} := hK.inter_right (isClosed_eq hf continuous_const)
  refine hcpt.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  rw [inf_principal_eq_bot]
  filter_upwards [h t ht.1 ht.2] with x hx hmem
  exact hx hmem.1 hmem.2

/-- The admissibility of the header, read as: first or second derivative nonzero. -/
theorem admissible_or {f : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Set ℝ} {c : ℝ} {above : Bool}
    (h : KontsevichCarriers.LevelAdmissible f D c above) :
    ∀ t ∈ D, (f t) 2 = c → deriv (fun s => (f s) 2) t ≠ 0 ∨
      deriv (deriv fun s => (f s) 2) t ≠ 0 := by
  intro t ht hc
  rcases h t ht hc with h | h
  · exact Or.inl h
  · right
    cases above
    · exact ne_of_lt (by simpa using h)
    · exact ne_of_gt (by simpa using h)

/-- The height coordinate is continuous. -/
theorem continuous_height : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

variable {X₀ : TangleSkeleton}

/-- On every compact parameter interval, a circle of a tangle meets an admissible level finitely
often. -/
theorem circ_levelSet_finite (K : Tangle X₀) (i : Fin X₀.circles) (c : ℝ) (above : Bool)
    (h : KontsevichCarriers.LevelAdmissible (fun t => K.circ i (Circle.exp t)) univ c above)
    (u v : ℝ) : {t ∈ Icc u v | (K.circ i (Circle.exp t)) 2 = c}.Finite := by
  have hc : Continuous fun t => (K.circ i (Circle.exp t)) 2 :=
    continuous_height.comp (K.circ_contDiff i).continuous
  refine finite_levelSet isCompact_Icc hc fun t _ ht => ?_
  have := eventually_ne_of_admissible hc (admissible_or h t (mem_univ t) ht)
  filter_upwards [this] with x hx _
  rwa [← ht]

/-- The height of an arc end is `0` or the height of the box. -/
theorem arc_end_height (K : Tangle X₀) (j : Fin X₀.arcs) (b : Bool) :
    (K.arc j (if b then 1 else 0)) 2 = 0 ∨ (K.arc j (if b then 1 else 0)) 2 = K.height := by
  rw [K.arc_end j b]
  rcases X₀.ends (j, b) with k | k
  · right
    simp
  · left
    simp

/-- Inside the parameter interval an arc lies strictly between the two levels of the box. -/
theorem arc_height_mem (K : Tangle X₀) (j : Fin X₀.arcs) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (K.arc j s) 2 ∈ Ioo 0 K.height :=
  (K.arc_mem j s hs).2.2

/-- On `[0, 1]`, an arc of a tangle meets an admissible level finitely often. The ends are
isolated because the arc lies strictly inside the box between them. -/
theorem arc_levelSet_finite (K : Tangle X₀) (j : Fin X₀.arcs) (c : ℝ) (above : Bool)
    (h : KontsevichCarriers.LevelAdmissible (K.arc j) (Ioo 0 1) c above) :
    {t ∈ Icc (0 : ℝ) 1 | (K.arc j t) 2 = c}.Finite := by
  have hc : Continuous fun t => (K.arc j t) 2 :=
    continuous_height.comp (K.arc_contDiff j).continuous
  refine finite_levelSet isCompact_Icc hc fun t ht htc => ?_
  by_cases hint : t ∈ Ioo (0 : ℝ) 1
  · have := eventually_ne_of_admissible hc (admissible_or h t hint htc)
    filter_upwards [this] with x hx _
    rwa [← htc]
  · have ht01 : t = 0 ∨ t = 1 := by
      rcases ht with ⟨h0, h1⟩
      rcases eq_or_lt_of_le h0 with h0 | h0
      · exact Or.inl h0.symm
      rcases eq_or_lt_of_le h1 with h1 | h1
      · exact Or.inr h1
      exact absurd ⟨h0, h1⟩ hint
    have hlev : c = 0 ∨ c = K.height := by
      rcases ht01 with rfl | rfl
      · simpa [htc] using arc_end_height K j false
      · simpa [htc] using arc_end_height K j true
    have hball : Metric.ball t (1 / 2) ∈ 𝓝[≠] t :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t (by norm_num))
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hxt hxK
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
    have hxt' : x ≠ t := hxt
    have hxI : x ∈ Ioo (0 : ℝ) 1 := by
      rcases ht01 with rfl | rfl
      · exact ⟨lt_of_le_of_ne hxK.1 (Ne.symm hxt'), by linarith⟩
      · exact ⟨by linarith, lt_of_le_of_ne hxK.2 hxt'⟩
    have hm := arc_height_mem K j hxI
    rcases hlev with rfl | rfl
    · exact ne_of_gt hm.1
    · exact ne_of_lt hm.2

/-- Step (i) for both levels of an admissible cut: every arc meets `a` and `b` finitely often. -/
theorem arc_levelSets_finite (K : Tangle X₀) {a b : ℝ}
    (h : KontsevichCarriers.SliceLevelsAdmissible K a b) (j : Fin X₀.arcs) :
    {t ∈ Icc (0 : ℝ) 1 | (K.arc j t) 2 = a}.Finite ∧
      {t ∈ Icc (0 : ℝ) 1 | (K.arc j t) 2 = b}.Finite :=
  ⟨arc_levelSet_finite K j a true (h.2 j).1, arc_levelSet_finite K j b false (h.2 j).2⟩

/-- Step (i) for both levels of an admissible cut: on every compact parameter interval, every
circle meets `a` and `b` finitely often. -/
theorem circ_levelSets_finite (K : Tangle X₀) {a b : ℝ}
    (h : KontsevichCarriers.SliceLevelsAdmissible K a b) (i : Fin X₀.circles) (u v : ℝ) :
    {t ∈ Icc u v | (K.circ i (Circle.exp t)) 2 = a}.Finite ∧
      {t ∈ Icc u v | (K.circ i (Circle.exp t)) 2 = b}.Finite :=
  ⟨circ_levelSet_finite K i a true (h.1 i).1 u v, circ_levelSet_finite K i b false (h.1 i).2 u v⟩

end SliceCutting

end

noncomputable section

open Set
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

/-- The positive affine map `u ↦ s + (t - s) u`, which sends `[0, 1]` onto `[s, t]`. -/
def affineOnto (s t : ℝ) (u : ℝ) : ℝ := s + (t - s) * u

/-- The piece of `f` on `[s, t]`, reparametrized onto `[0, 1]` and lowered by `a`. -/
def cutPiece (f : ℝ → ℝ³) (a s t : ℝ) (u : ℝ) : ℝ³ :=
  f (affineOnto s t u) - !₂[0, 0, a]

/-- The affine map sends `[0, 1]` into `[s, t]`. -/
theorem affineOnto_mem_Icc {s t : ℝ} (hst : s ≤ t) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    affineOnto s t u ∈ Icc s t := by
  have h := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hst)
  have h' := mul_nonneg (sub_nonneg.2 hst) hu.1
  constructor <;> simp only [affineOnto] <;> nlinarith

/-- The affine map sends `[0, 1]` onto `[s, t]`. -/
theorem affineOnto_image_Icc {s t : ℝ} (hst : s < t) :
    affineOnto s t '' Icc 0 1 = Icc s t := by
  refine Subset.antisymm (image_subset_iff.2 fun u hu => affineOnto_mem_Icc hst.le hu) ?_
  intro y hy
  have hd : 0 < t - s := sub_pos.2 hst
  refine ⟨(y - s) / (t - s), ⟨div_nonneg (sub_nonneg.2 hy.1) hd.le, ?_⟩, ?_⟩
  · rw [div_le_one hd]
    linarith [hy.2]
  · simp only [affineOnto]
    field_simp
    ring

/-- The affine map is injective for `s < t`. -/
theorem affineOnto_injective {s t : ℝ} (hst : s < t) : Function.Injective (affineOnto s t) := by
  intro u v h
  simp only [affineOnto, add_right_inj] at h
  exact mul_left_cancel₀ (sub_pos.2 hst).ne' h

/-- The affine map has derivative `t - s`. -/
theorem hasDerivAt_affineOnto (s t u : ℝ) : HasDerivAt (affineOnto s t) (t - s) u := by
  have h := ((hasDerivAt_id u).const_mul (t - s)).const_add s
  rw [mul_one] at h
  exact h

/-- The coordinates of the lowered point: the first two unchanged, the height lowered by `a`. -/
theorem sub_lower_apply (p : ℝ³) (a : ℝ) :
    (p - !₂[0, 0, a]) 0 = p 0 ∧ (p - !₂[0, 0, a]) 1 = p 1 ∧ (p - !₂[0, 0, a]) 2 = p 2 - a := by
  simp

/-- The piece is smooth where `f` is. -/
theorem cutPiece_contDiff {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (a s t : ℝ) :
    ContDiff ℝ ∞ (cutPiece f a s t) :=
  (hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).sub contDiff_const

/-- The derivative of the piece is `(t - s)` times that of `f` at the corresponding point. -/
theorem hasDerivAt_cutPiece {f : ℝ → ℝ³} (hf : Differentiable ℝ f) (a s t u : ℝ) :
    HasDerivAt (cutPiece f a s t) ((t - s) • deriv f (affineOnto s t u)) u :=
  ((hf _).hasDerivAt.scomp u (hasDerivAt_affineOnto s t u)).sub_const _

/-- The derivative of the piece, as a value of `deriv`. -/
theorem deriv_cutPiece {f : ℝ → ℝ³} (hf : Differentiable ℝ f) (a s t u : ℝ) :
    deriv (cutPiece f a s t) u = (t - s) • deriv f (affineOnto s t u) :=
  (hasDerivAt_cutPiece hf a s t u).deriv

/-- The derivative of the piece does not vanish on `[0, 1]` where that of `f` does not vanish on
`[s, t]`. -/
theorem deriv_cutPiece_ne_zero {f : ℝ → ℝ³} (hf : Differentiable ℝ f) {a s t : ℝ} (hst : s < t)
    (hd : ∀ τ ∈ Icc s t, deriv f τ ≠ 0) : ∀ u ∈ Icc (0 : ℝ) 1, deriv (cutPiece f a s t) u ≠ 0 := by
  intro u hu
  rw [deriv_cutPiece hf]
  exact smul_ne_zero (sub_pos.2 hst).ne' (hd _ (affineOnto_mem_Icc hst.le hu))

/-- The piece is injective on `[0, 1]` where `f` is injective on `[s, t]`. -/
theorem cutPiece_injOn {f : ℝ → ℝ³} {a s t : ℝ} (hst : s < t) (hf : InjOn f (Icc s t)) :
    InjOn (cutPiece f a s t) (Icc 0 1) := by
  intro u hu v hv h
  simp only [cutPiece, sub_left_inj] at h
  exact affineOnto_injective hst
    (hf (affineOnto_mem_Icc hst.le hu) (affineOnto_mem_Icc hst.le hv) h)

/-- The piece, read on the unit interval, is injective where `f` is injective on `[s, t]`. -/
theorem cutPiece_injective_unitInterval {f : ℝ → ℝ³} {a s t : ℝ} (hst : s < t)
    (hf : InjOn f (Icc s t)) :
    Function.Injective fun u : unitInterval => cutPiece f a s t u :=
  fun u v h => Subtype.ext (cutPiece_injOn hst hf u.2 v.2 h)

/-- The points of the piece are those of `f` on `[s, t]`, lowered by `a`. -/
theorem cutPiece_image_Icc {f : ℝ → ℝ³} {a s t : ℝ} (hst : s < t) :
    cutPiece f a s t '' Icc 0 1 = (fun p => p - !₂[0, 0, a]) '' (f '' Icc s t) := by
  rw [image_image, ← affineOnto_image_Icc hst, image_image]
  rfl

/-- The piece lies in `sliceBox w (b - a)` on `[0, 1]` where `f` stays inside the sides of the
box and at heights `a ≤ z ≤ b` on `[s, t]`. -/
theorem cutPiece_mem_sliceBox {f : ℝ → ℝ³} {w a b s t : ℝ} (hst : s ≤ t)
    (h : ∀ τ ∈ Icc s t, (f τ) 0 ∈ Ioo 0 w ∧ (f τ) 1 ∈ Ioo (-1) 1 ∧ (f τ) 2 ∈ Icc a b) :
    ∀ u ∈ Icc (0 : ℝ) 1, cutPiece f a s t u ∈ sliceBox w (b - a) := by
  intro u hu
  obtain ⟨h0, h1, h2⟩ := h _ (affineOnto_mem_Icc hst hu)
  obtain ⟨e0, e1, e2⟩ := sub_lower_apply (f (affineOnto s t u)) a
  refine ⟨?_, ?_, ?_⟩
  · simpa only [cutPiece, e0] using h0
  · simpa only [cutPiece, e1] using h1
  · simp only [cutPiece, e2, mem_Icc]
    constructor <;> linarith [h2.1, h2.2]

/-- The height of the start of the piece is that of `f` at `s`, lowered by `a`. -/
theorem cutPiece_zero_height (f : ℝ → ℝ³) (a s t : ℝ) :
    (cutPiece f a s t 0) 2 = (f s) 2 - a := by
  simp [cutPiece, affineOnto]

/-- The height of the end of the piece is that of `f` at `t`, lowered by `a`. -/
theorem cutPiece_one_height (f : ℝ → ℝ³) (a s t : ℝ) :
    (cutPiece f a s t 1) 2 = (f t) 2 - a := by
  simp [cutPiece, affineOnto]

/-- An end of `f` on the level `a` is an end of the piece on the level `0`; an end on the level
`b` is an end of the piece on the level `b - a`. Stated for the end `u = 1` when `b` is true,
`u = 0` otherwise. -/
theorem cutPiece_end_on_levels (f : ℝ → ℝ³) (a b s t : ℝ) (e : Bool) :
    ((f (if e then t else s)) 2 = a → (cutPiece f a s t (if e then 1 else 0)) 2 = 0) ∧
      ((f (if e then t else s)) 2 = b → (cutPiece f a s t (if e then 1 else 0)) 2 = b - a) := by
  cases e
  · simp only [Bool.false_eq_true, if_false, cutPiece_zero_height]
    exact ⟨fun h => by rw [h, sub_self], fun h => by rw [h]⟩
  · simp only [if_true, cutPiece_one_height]
    exact ⟨fun h => by rw [h, sub_self], fun h => by rw [h]⟩

end KontsevichCarriers

end

noncomputable section

namespace SliceCutting

/-- The ends of the numbered arcs of `α`, sent to the numbered top ends (those on which `top`
holds) and the numbered bottom ends. -/
def skeletonEnds (α : Type) [Fintype α] (top : α × Bool → Prop) [DecidablePred top] :
    Fin (Fintype.card α) × Bool ≃
      Fin (Fintype.card {e // top e}) ⊕ Fin (Fintype.card {e // ¬ top e}) :=
  (Equiv.prodCongr (Fintype.equivFin α).symm (Equiv.refl Bool)).trans
    ((Equiv.sumCompl top).symm.trans
      (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)))

/-- The skeleton with `c` circles, the arcs `α` and the top ends those on which `top` holds. -/
def skeletonOf (α : Type) [Fintype α] (c : ℕ) (top : α × Bool → Prop) [DecidablePred top] :
    TangleSkeleton where
  circles := c
  arcs := Fintype.card α
  top := Fintype.card {e // top e}
  bottom := Fintype.card {e // ¬ top e}
  ends := skeletonEnds α top

variable {α : Type} [Fintype α] {c : ℕ} {top : α × Bool → Prop} [DecidablePred top]

/-- An end is sent to the top ends exactly when `top` holds on it. -/
theorem skeletonEnds_isLeft (j : Fin (Fintype.card α)) (b : Bool) :
    (skeletonEnds α top (j, b)).isLeft = decide (top ((Fintype.equivFin α).symm j, b)) := by
  simp only [skeletonEnds, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  by_cases h : top ((Fintype.equivFin α).symm j, b)
  · rw [Equiv.sumCompl_symm_apply_of_pos h]
    simp [h]
  · rw [Equiv.sumCompl_symm_apply_of_neg h]
    simp [h]

/-- The level of an end of the skeleton, as `SliceTangle.arc_end` reads it: the height `h` for
a top end, `0` for a bottom end. -/
theorem skeletonOf_ends_elim (h : ℝ) (j : Fin (skeletonOf α c top).arcs) (b : Bool) :
    Sum.elim (fun _ => h) (fun _ => 0) ((skeletonOf α c top).ends (j, b)) =
      if top ((Fintype.equivFin α).symm j, b) then h else 0 := by
  change Sum.elim (fun _ => h) (fun _ => 0) (skeletonEnds α top (j, b)) = _
  have := skeletonEnds_isLeft (top := top) j b
  rcases hE : skeletonEnds α top (j, b) with k | k
  · rw [hE] at this
    simp only [Sum.isLeft_inl, Bool.true_eq, decide_eq_true_eq] at this
    simp [this]
  · rw [hE] at this
    simp only [Sum.isLeft_inr, Bool.false_eq, decide_eq_false_iff_not] at this
    simp [this]

/-- The skeleton has `c` circles. -/
theorem skeletonOf_circles : (skeletonOf α c top).circles = c := rfl

/-- The skeleton has as many arcs as `α` has elements. -/
theorem skeletonOf_arcs : (skeletonOf α c top).arcs = Fintype.card α := rfl

end SliceCutting

end

