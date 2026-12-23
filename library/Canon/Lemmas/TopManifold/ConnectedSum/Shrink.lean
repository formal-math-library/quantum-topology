/-
Connected sums in smaller charts.
-/
import Canon.Lemmas.TopManifold.ConnectedSum.Pieces

/-!
# Shrinking and moving the charts of a connected sum

A connected sum does not change when the chart of one summand is squeezed into a ball and the other
summand is pushed off its centre accordingly.  With homotheties and with the homeomorphisms which
move the points of a connected manifold, the chart of a summand may be chosen in any nonempty open
part of its interior.

## Main results

* `TopManifold.IsSumBy.exists_squeeze`: the chart of the second summand squeezed into a ball.
* `TopManifold.IsSumBy.exists_range_subset`: the chart of the second summand placed in an open set.
-/

open FiniteTypeFoundations.LocalDegree Set Filter Topology Metric Function

noncomputable section

universe u

namespace TopManifold

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Space squeezed into the open ball of radius two, with the unit ball fixed. -/
def squeezeBall : OpenPartialHomeomorph E E where
  toFun x := ((2 - (max 1 ‖x‖)⁻¹) * (max 1 ‖x‖)⁻¹) • x
  invFun y := (max 1 ‖y‖ * (2 - max 1 ‖y‖))⁻¹ • y
  source := univ
  target := ball 0 2
  map_source' x _ := by
    rw [mem_ball_zero_iff, norm_smul]
    rcases le_total ‖x‖ 1 with h | h
    · rw [max_eq_left h]
      norm_num
      linarith
    · have h0 : 0 < ‖x‖ := one_pos.trans_le h
      have h1 : ‖x‖⁻¹ ≤ 1 := (inv_le_one₀ h0).2 h
      rw [max_eq_right h, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.2 h0.le)),
        mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
      linarith [inv_pos.2 h0]
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    rcases le_total ‖x‖ 1 with h | h
    · norm_num [max_eq_left h]
    · have h0 : 0 < ‖x‖ := one_pos.trans_le h
      have h1 : ‖x‖⁻¹ ≤ 1 := (inv_le_one₀ h0).2 h
      have hn : ‖((2 - (max 1 ‖x‖)⁻¹) * (max 1 ‖x‖)⁻¹) • x‖ = 2 - ‖x‖⁻¹ := by
        rw [norm_smul, max_eq_right h,
          Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.2 h0.le)), mul_assoc,
          inv_mul_cancel₀ h0.ne', mul_one]
      rw [hn, max_eq_right h, max_eq_right (by linarith : (1 : ℝ) ≤ 2 - ‖x‖⁻¹), sub_sub_cancel,
        smul_smul, inv_mul_cancel₀ (mul_ne_zero (by linarith) (inv_ne_zero h0.ne')), one_smul]
  right_inv' y hy := by
    rw [mem_ball_zero_iff] at hy
    rcases le_total ‖y‖ 1 with h | h
    · norm_num [max_eq_left h]
    · have h0 : 0 < ‖y‖ := one_pos.trans_le h
      have h2 : 0 < 2 - ‖y‖ := by linarith
      have hn : ‖(max 1 ‖y‖ * (2 - max 1 ‖y‖))⁻¹ • y‖ = (2 - ‖y‖)⁻¹ := by
        rw [norm_smul, max_eq_right h, Real.norm_of_nonneg (by positivity)]
        field_simp
      have h1 : 1 ≤ (2 - ‖y‖)⁻¹ := (one_le_inv₀ h2).2 (by linarith)
      rw [hn, max_eq_right h, max_eq_right h1, inv_inv, sub_sub_cancel, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul]
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := by
    have h : Continuous fun x : E => (max 1 ‖x‖)⁻¹ := (continuous_const.max continuous_norm).inv₀
      fun x => (one_pos.trans_le (le_max_left 1 ‖x‖)).ne'
    exact ((continuous_const.sub h).mul h |>.smul continuous_id).continuousOn
  continuousOn_invFun := by
    have h : Continuous fun y : E => max 1 ‖y‖ := continuous_const.max continuous_norm
    refine ((h.mul (continuous_const.sub h)).continuousOn.inv₀ fun y hy => ?_).smul continuousOn_id
    refine (mul_pos (one_pos.trans_le (le_max_left 1 ‖y‖)) (sub_pos.2 ?_)).ne'
    exact max_lt_iff.2 ⟨one_lt_two, mem_ball_zero_iff.1 hy⟩

/-- The squeeze is an open embedding. -/
theorem isOpenEmbedding_squeezeBall : IsOpenEmbedding (squeezeBall (E := E)) :=
  squeezeBall.isOpenEmbedding rfl

/-- The squeeze fixes the unit ball. -/
theorem squeezeBall_apply_of_norm_le {x : E} (hx : ‖x‖ ≤ 1) : squeezeBall x = x := by
  show ((2 - (max 1 ‖x‖)⁻¹) * (max 1 ‖x‖)⁻¹) • x = x
  norm_num [max_eq_left hx]

/-- The squeeze fixes the origin. -/
theorem squeezeBall_zero : squeezeBall (0 : E) = 0 :=
  squeezeBall_apply_of_norm_le (by simp)

/-- The squeeze keeps nonzero vectors nonzero. -/
theorem squeezeBall_ne_zero {x : E} (hx : x ≠ 0) : squeezeBall x ≠ 0 := fun h =>
  hx (isOpenEmbedding_squeezeBall.injective (h.trans squeezeBall_zero.symm))

/-- The squeeze takes its values in the ball of radius two. -/
theorem norm_squeezeBall_lt (x : E) : ‖squeezeBall x‖ < 2 :=
  mem_ball_zero_iff.1 (squeezeBall.map_source (mem_univ x))

end Radial

section Push

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The push of the punctured space off a ball, which corresponds to the squeeze under the
inversion. -/
def pushOut (x : E) : E :=
  EuclideanGeometry.inversion 0 1 (squeezeBall (EuclideanGeometry.inversion 0 1 x))

/-- The push keeps nonzero vectors nonzero. -/
theorem pushOut_ne_zero {x : E} (hx : x ≠ 0) : pushOut x ≠ 0 :=
  inversion_zero_one_ne_zero (squeezeBall_ne_zero (inversion_zero_one_ne_zero hx))

/-- The push fixes the points outside the open unit ball. -/
theorem pushOut_apply_of_one_le {x : E} (hx : 1 ≤ ‖x‖) : pushOut x = x := by
  unfold pushOut
  rw [squeezeBall_apply_of_norm_le, EuclideanGeometry.inversion_inversion _ one_ne_zero]
  rw [norm_inversion_zero_one]
  exact inv_le_one_of_one_le₀ hx

/-- The inversion carries the push to the squeeze. -/
theorem inversion_pushOut (x : E) :
    EuclideanGeometry.inversion 0 1 (pushOut x) =
      squeezeBall (EuclideanGeometry.inversion 0 1 x) :=
  EuclideanGeometry.inversion_inversion _ one_ne_zero _

/-- The push is an open embedding of the punctured space. -/
theorem isOpenEmbedding_pushOut : IsOpenEmbedding (({0}ᶜ : Set E).domRestrict pushOut) :=
  isOpenEmbedding_inversion_zero_one.comp (IsOpenEmbedding.of_comp
    (fun x : ({0}ᶜ : Set E) => (⟨squeezeBall (EuclideanGeometry.inversion 0 1 x.1),
      squeezeBall_ne_zero (inversion_zero_one_ne_zero x.2)⟩ : ({0}ᶜ : Set E)))
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    (isOpenEmbedding_squeezeBall.comp isOpenEmbedding_inversion_zero_one))

variable {X : Type u} [TopologicalSpace X] {i : E → X}

/-- The push off the centre of a chart; outside the chart nothing moves. -/
def pushChart (i : E → X) : X → X :=
  extend i (i ∘ pushOut) id

/-- The push in the chart. -/
theorem pushChart_apply (hi : IsOpenEmbedding i) (x : E) : pushChart i (i x) = i (pushOut x) :=
  hi.injective.extend_apply _ _ x

/-- Away from the open unit ball of the chart nothing moves. -/
theorem pushChart_eq_self (hi : IsOpenEmbedding i) {a : X} (ha : a ∉ i '' ball 0 1) :
    pushChart i a = a := by
  by_cases h : a ∈ range i
  · obtain ⟨x, rfl⟩ := h
    rw [pushChart_apply hi, pushOut_apply_of_one_le (not_lt.1 fun h => ha
      (mem_image_of_mem i (mem_ball_zero_iff.2 h)))]
  · exact extend_apply' _ _ _ h

/-- The push keeps the points off the centre. -/
theorem pushChart_ne_centre (hi : IsOpenEmbedding i) {a : X} (ha : a ≠ i 0) :
    pushChart i a ≠ i 0 := by
  by_cases h : a ∈ range i
  · obtain ⟨x, rfl⟩ := h
    rw [pushChart_apply hi]
    exact fun e => pushOut_ne_zero (fun h0 => ha (congrArg i h0)) (hi.injective e)
  · rwa [show pushChart i a = a from extend_apply' _ _ _ h]

/-- The push is an open embedding of the complement of the centre. -/
theorem isOpenEmbedding_pushChart [T2Space X] [ProperSpace E] (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (({i 0}ᶜ : Set X).domRestrict (pushChart i)) := by
  have hcl : IsOpen (i '' closedBall (0 : E) 1)ᶜ :=
    ((isCompact_closedBall (0 : E) 1).image hi.continuous).isClosed.isOpen_compl
  have hself : ∀ a ∈ (i '' closedBall (0 : E) 1)ᶜ, pushChart i a = a := fun a ha =>
    pushChart_eq_self hi fun h => ha (image_mono ball_subset_closedBall h)
  refine isOpenEmbedding_domRestrict_of_cover (u₁ := i) (u₂ := id) (U₁ := {0}ᶜ)
    (U₂ := (i '' closedBall (0 : E) 1)ᶜ) isOpen_compl_singleton
    (hi.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal) hcl.isOpenEmbedding_subtypeVal
    (fun a ha => ?_) ?_ ?_ fun a ha b hb h => ?_
  · by_cases h : a ∈ i '' closedBall (0 : E) 1
    · obtain ⟨x, -, rfl⟩ := h
      exact .inl ⟨x, fun h0 => ha (congrArg i h0), rfl⟩
    · exact .inr ⟨a, h, rfl⟩
  · convert hi.comp isOpenEmbedding_pushOut using 1
    exact funext fun x => pushChart_apply hi x.1
  · convert hcl.isOpenEmbedding_subtypeVal using 1
    exact funext fun x => hself x.1 x.2
  · by_cases hai : a ∈ range i <;> by_cases hbi : b ∈ range i
    · obtain ⟨x, rfl⟩ := hai
      obtain ⟨y, rfl⟩ := hbi
      rw [pushChart_apply hi, pushChart_apply hi] at h
      exact congrArg i (congrArg Subtype.val (isOpenEmbedding_pushOut.injective
        (a₁ := ⟨x, fun h0 => ha (congrArg i h0)⟩) (a₂ := ⟨y, fun h0 => hb (congrArg i h0)⟩)
        (hi.injective h)))
    · obtain ⟨x, rfl⟩ := hai
      rw [pushChart_apply hi, show pushChart i b = b from extend_apply' _ _ _ hbi] at h
      exact absurd ⟨_, h⟩ hbi
    · obtain ⟨y, rfl⟩ := hbi
      rw [pushChart_apply hi, show pushChart i a = a from extend_apply' _ _ _ hai] at h
      exact absurd ⟨_, h.symm⟩ hai
    · rwa [show pushChart i a = a from extend_apply' _ _ _ hai,
        show pushChart i b = b from extend_apply' _ _ _ hbi] at h

end Push

section Orientation

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
  {i : EuclideanSpace ℝ (Fin n) → X}

/-- The push off the centre of a chart keeps every orientation. -/
theorem carries_pushChart (hX : IsTopologicalManifold n X) (o : TopManifold.Orientation n X)
    (hi : IsOpenEmbedding i) {a : X} (ha : a ≠ i 0) :
    Carries (localClass o) (localClass o) (pushChart i) a := by
  have := hX.t2Space
  have := regularSpace_of_manifold hX
  have hcl : IsOpen (i '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ :=
    ((isCompact_closedBall _ _).image hi.continuous).isClosed.isOpen_compl
  have hout : ∀ b ∈ (i '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
      Carries (localClass o) (localClass o) (pushChart i) b := fun b hb =>
    (Carries.self _ b).congr (by
      filter_upwards [hcl.mem_nhds hb] with c hc
      exact (pushChart_eq_self hi fun h => hc (image_mono ball_subset_closedBall h)).symm)
  by_cases h : a ∈ i '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  · obtain ⟨x, -, rfl⟩ := h
    have hx : x ≠ 0 := fun h0 => ha (congrArg i h0)
    -- the half space about `x`, in which the push rests somewhere
    let H : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < inner ℝ x y}
    have hH : IsOpen H := isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hH0 : ∀ y ∈ H, y ≠ 0 := by
      rintro y hy rfl
      simp [H] at hy
    have hHc : IsPreconnected (i '' H) := ((convex_halfSpace_gt (innerSL ℝ x).isLinear 0)
      |>.isPreconnected).image _ hi.continuous.continuousOn
    have hU : IsOpen (i '' H) := hi.isOpenMap _ hH
    have hUs : i '' H ⊆ ({i 0}ᶜ : Set X) := by
      rintro _ ⟨y, hy, rfl⟩ e
      exact hH0 y hy (hi.injective e)
    have hUe := isOpenEmbedding_domRestrict_mono isOpen_compl_singleton
      (isOpenEmbedding_pushChart hi) hU hUs
    have hUI : i '' H ⊆ manifoldInterior n X :=
      image_subset_iff.2 fun y _ => mem_manifoldInterior_of_chart hi y
    have hfam := isFamilyOn_localClass o hX
    have hxx : 0 < inner ℝ x x := real_inner_self_pos.2 hx
    refine carries_of_carries (hfam.mono hU hUI) hfam hHc hUe
      (fun b hb => (mem_manifoldInterior_iff_of_embedding hU hUe hb).2 (hUI hb))
      (x₀ := i ((2 * ‖x‖⁻¹) • x)) ⟨_, ?_, rfl⟩ (hout _ ?_) ⟨x, hxx, rfl⟩
    · show 0 < inner ℝ x ((2 * ‖x‖⁻¹) • x)
      rw [inner_smul_right]
      have := norm_pos_iff.2 hx
      positivity
    · rintro ⟨y, hy, hyx⟩
      have := norm_pos_iff.2 hx
      rw [hi.injective hyx, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ this.ne'] at hy
      norm_num at hy
  · exact hout a h

end Orientation

variable {n : ℕ} [NeZero n] {A B P : OrientedManifold.{u} n}
  {i₁ : EuclideanSpace ℝ (Fin n) → A.carrier} {i₂ : EuclideanSpace ℝ (Fin n) → B.carrier}
  {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier}

namespace IsSumBy

/-- **The chart of the first summand squeezed into a ball.**  The second summand is pushed off its
centre. -/
theorem squeeze (h : IsSumBy i₁ i₂ j₁ j₂) :
    IsSumBy (i₁ ∘ squeezeBall) i₂ j₁ (j₂ ∘ pushChart i₂) := by
  have hB := B.isTopologicalManifold
  have := A.isTopologicalManifold.t2Space
  have := hB.t2Space
  have := P.isTopologicalManifold.t2Space
  have h0 : (i₁ ∘ squeezeBall) 0 = i₁ 0 := congrArg i₁ squeezeBall_zero
  have hpush := isOpenEmbedding_pushChart h.chart₂
  have hmem : ∀ b : ({i₂ 0}ᶜ : Set B.carrier), pushChart i₂ b ∈ ({i₂ 0}ᶜ : Set B.carrier) :=
    fun b => pushChart_ne_centre h.chart₂ b.2
  have hpiece : IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict (j₂ ∘ pushChart i₂)) :=
    h.piece₂.comp (.of_comp (fun b : ({i₂ 0}ᶜ : Set B.carrier) =>
      (⟨pushChart i₂ b, hmem b⟩ : ({i₂ 0}ᶜ : Set B.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal hpush)
  have hglue : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → (j₂ ∘ pushChart i₂)
      (i₂ (EuclideanGeometry.inversion 0 1 x)) = j₁ ((i₁ ∘ squeezeBall) x) := fun x hx => by
    rw [comp_apply, comp_apply, pushChart_apply h.chart₂, h.glue _ (squeezeBall_ne_zero hx)]
    unfold pushOut
    rw [EuclideanGeometry.inversion_inversion _ one_ne_zero]
  refine ⟨h.chart₁.comp isOpenEmbedding_squeezeBall, h.chart₂, h0 ▸ h.piece₁, hpiece,
    h0 ▸ h.preserves₁, ?_, h0 ▸ eq_univ_of_forall fun z => ?_,
    h0 ▸ Subset.antisymm ?_ ?_, fun x hx => (hglue x hx).symm⟩
  · refine (preservesOn_iff hB P.isTopologicalManifold isOpen_compl_singleton hpiece).2
      fun b hb hbi => (carries_pushChart hB _ h.chart₂ hb).comp (h.carries₂ (hmem ⟨b, hb⟩) ?_)
    exact (mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hpush hb).2 hbi
  · rcases h.cover.ge (mem_univ z) with hz | ⟨b, hb, rfl⟩
    · exact .inl hz
    by_cases hbi : b ∈ range i₂
    · obtain ⟨y, rfl⟩ := hbi
      have hy : y ≠ 0 := fun e => hb (congrArg i₂ e)
      exact .inl ⟨_, fun e => inversion_zero_one_ne_zero hy (h.chart₁.injective e),
        (h.swap.glue y hy).symm⟩
    · exact .inr ⟨b, hb, congrArg j₂ (extend_apply' _ _ _ hbi)⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
    obtain ⟨x, hx, rfl, hbx⟩ := h.exists_of_eq ha (hmem ⟨b, hb⟩) e.symm
    by_cases hbi : b ∈ range i₂
    · obtain ⟨y, rfl⟩ := hbi
      have hy : y ≠ 0 := fun e => hb (congrArg i₂ e)
      rw [pushChart_apply h.chart₂] at hbx
      refine ⟨_, ⟨EuclideanGeometry.inversion 0 1 y, inversion_zero_one_ne_zero hy, ?_⟩, rfl⟩
      rw [comp_apply, ← inversion_pushOut, h.chart₂.injective hbx,
        EuclideanGeometry.inversion_inversion _ one_ne_zero]
    · rw [show pushChart i₂ b = b from extend_apply' _ _ _ hbi] at hbx
      exact absurd ⟨_, hbx.symm⟩ hbi
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨mem_image_of_mem _ fun e => squeezeBall_ne_zero hx (h.chart₁.injective e),
      _, fun e => inversion_zero_one_ne_zero hx (h.chart₂.injective e), hglue x hx⟩

omit [NeZero n] in
/-- Homotheties of inverse ratios in the two charts. -/
theorem scale (h : IsSumBy i₁ i₂ j₁ j₂) {c : ℝ} (hc : 0 < c) :
    IsSumBy (fun x => i₁ (c • x)) (fun x => i₂ (c⁻¹ • x)) j₁ j₂ := by
  have h0 : i₁ (c • (0 : EuclideanSpace ℝ (Fin n))) = i₁ 0 := by rw [smul_zero]
  have h0' : i₂ (c⁻¹ • (0 : EuclideanSpace ℝ (Fin n))) = i₂ 0 := by rw [smul_zero]
  refine ⟨h.chart₁.comp (Homeomorph.smulOfNeZero c hc.ne').isOpenEmbedding,
    h.chart₂.comp (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')).isOpenEmbedding,
    h0 ▸ h.piece₁, h0' ▸ h.piece₂, h0 ▸ h.preserves₁, h0' ▸ h.preserves₂, h0 ▸ h0' ▸ h.cover,
    h0 ▸ h0' ▸ h.meet.trans (congrArg _ (Subset.antisymm ?_ ?_)), fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨c⁻¹ • x, smul_ne_zero (inv_ne_zero hc.ne') hx, by simp [smul_smul, hc.ne']⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨c • x, smul_ne_zero hc.ne' hx, rfl⟩
  · beta_reduce
    rw [h.glue _ (smul_ne_zero hc.ne' hx), inversion_zero_one_eq_smul, inversion_zero_one_eq_smul,
      norm_smul, Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
    congr 3
    field_simp

end IsSumBy

end TopManifold
