/-
Ordered functions of bent sides, and cuts above a given set.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Bends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideTower

/-!
# Functions of bent sides

A bend of a side is made by a birth in an ordered function of the side, which changes nothing off
the chart of the bend. So the last side of a composite of bends off a set has an ordered function
with the given germ about the set. To be ordered is a local property of a function. A cut through a
point may be changed a little such that a given set which touches it there is below it.

## Main results

* `RefinedNotions.SignedNaturality.exists_isOrdered_of_isBendComposite`
* `RefinedNotions.SignedNaturality.exists_isOrdered_of_forall`
* `RefinedNotions.SignedNaturality.exists_isSplitting_above`
-/

open CategoryTheory Set Metric Filter Function Canon Canon.BirthModel FloerAnalysis HandleCalculus
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

section Bends

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {K : Set X.carrier} {U V : BasedSide X} {f : X.carrier → ℝ} {Z : X.carrier → Space}

/-- **The ordered function of a bent side.** -/
theorem exists_isOrdered_of_isBendIn (hf : IsOrdered f Z) (hU : U.carrier = {x | f x < 0})
    {ψ : OpenPartialHomeomorph X.carrier Space} (hψ : IsBendIn ψ U.carrier V.carrier) :
    ∃ f' Z', IsOrdered f' Z' ∧ V.carrier = {x | f' x < 0} ∧ ∀ x ∉ ψ.source, f' =ᶠ[𝓝 x] f := by
  let M : ClosedOrientedManifold 3 := { carrier := X.carrier, orientation := X.orientation.toOther }
  -- two balls about that of the bend
  obtain ⟨s, hs, hst⟩ := exists_closedBall_subset_target hψ.closedBall_subset (by norm_num)
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hrt := (closedBall_subset_closedBall hrs.le).trans hst
  have h₁ := hψ.restr (closedBall_subset_restr_target hψ.closedBall_subset hr)
  have h₂ := hψ.restr (closedBall_subset_restr_target hψ.closedBall_subset hs)
  set ψ₁ := ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 r)
  set ψ₂ := ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 s)
  have hout₂ : ∀ x ∉ ψ.source, ∀ᶠ y in 𝓝 x, y ∉ ψ₂.source := fun x hx => by
    have h1 : x ∉ ψ.symm '' closedBall 0 s := fun ⟨y, hy, hyx⟩ => hx (hyx ▸ ψ.map_target (hst hy))
    filter_upwards [(isClosed_symm_image_closedBall hst).isOpen_compl.mem_nhds h1] with y hy h
    exact hy (restr_source_subset s h)
  -- a function with the side which is the model near the centre
  have h0 : (0 : Space) ∈ ψ₂.target := h₂.closedBall_subset (mem_closedBall_self (by norm_num))
  have hfc : (flatCoord 1 (-1)).symm 0 = 0 :=
    (flatCoord 1 (-1)).symm_apply_eq.2 (flatCoord_zero 1 (-1)).symm
  set e := ψ₂.transHomeomorph (flatCoord 1 (-1))
  have he0 : e.symm 0 = ψ₂.symm 0 := congrArg ψ₂.symm hfc
  have hfU : ∀ x, f x < 0 ↔ x ∈ U.carrier := fun x => (Set.ext_iff.1 hU x).symm
  obtain ⟨f₁, a, hf₁, hneg, hout, -, ha, hlin⟩ := hf.exists_eq_coord (M := M) (e := e)
    (transHomeomorph_mem_maximalAtlas_of_contDiff h₂.mem_maximalAtlas _
      (contDiff_flatCoord 1 (-1)) (contDiff_flatCoord_symm 1 (-1)))
    (show (flatCoord 1 (-1)).symm 0 ∈ ψ₂.target from hfc.symm ▸ h0) (by
      have h1 := (Bridge.Stable.mem_frontier_iff_flat h₂.mem_maximalAtlas
        (fun x hx => (h₂.mem_iff x hx).1) (ψ₂.map_target h0)).2
          (by rw [ψ₂.right_inv h0]; simp [flat])
      rw [hU] at h1
      rw [he0]
      exact frontier_lt_subset_eq hf.morse.1.continuous continuous_const h1)
    fun x hx => (hfU x).trans (h₂.mem_iff x hx).1
  rw [he0] at hlin
  -- the ball moved there
  obtain ⟨D, hDU, hDN, hfix, l, hl, hflat⟩ := Bridge.Stable.exists_isMove_shrink
    h₂.mem_maximalAtlas (r := r) (by linarith) (closedBall_subset_restr_target hrt hrs)
    (fun x hx => (h₂.mem_iff x hx).1) hlin
  have hDx : ∀ x, D x ∈ U.carrier ↔ x ∈ U.carrier := fun x => by
    conv_lhs => rw [← hDU.1]
    exact D.injective.mem_set_image
  -- the birth inserted in the model
  obtain ⟨f₂, Y, hf₂, hb⟩ := (hf₁.pushField D.symm).exists_isBirth (M := M) h₁.mem_maximalAtlas
    h₁.closedBall_subset (mul_pos ha hl) fun x hx => by
      show f₁ (D x) = a * l * flat 1 (-1) (ψ x)
      have hy : ψ x ∈ closedBall (0 : Space) r := ball_subset_closedBall (interior_subset hx.2).2
      have h3 := (hflat _ hy).2
      have h4 : f₁ (D (ψ₂.symm (ψ x))) = a * e (D (ψ₂.symm (ψ x))) 0 :=
        hDN ⟨_, ⟨_, hy, rfl⟩, rfl⟩
      rw [show ψ₂.symm (ψ x) = x from ψ.left_inv hx.1] at h3 h4
      rw [h4, show e (D x) 0 = flat 1 (-1) (ψ₂ (D x)) from rfl, h3, mul_assoc]
  refine ⟨f₂, Y, hf₂, Set.ext fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ ψ₁.source
    · rw [(h₁.mem_iff x hx).2, mem_ofPred_eq, hb.eq_height x hx, add_zero]
      exact ⟨mul_neg_of_pos_of_neg (mul_pos ha hl),
        fun h => neg_of_mul_neg_right h (mul_pos ha hl).le⟩
    · rw [h₁.mem_iff_of_notMem x hx, mem_ofPred_eq, hb.eq_outside x hx]
      exact ((hneg _).trans ((hfU _).trans (hDx x))).symm
  · filter_upwards [hout₂ x hx, hout x fun h => hx h.1] with y hy hfy
    rw [hb.eq_outside y fun h => hy ⟨h.1, interior_mono (inter_subset_inter_right _
      (preimage_mono (ball_subset_ball hrs.le))) h.2⟩]
    exact (congrArg f₁ (hfix y hy)).trans hfy

/-- **The ordered function of the last side** of a composite of bends off a set. -/
theorem exists_isOrdered_of_isBendComposite (hf : IsOrdered f Z) (hU : U.carrier = {x | f x < 0})
    {s : S.obj U ≅ S.obj V} (hs : IsBendComposite S K U s) :
    ∃ f' Z', IsOrdered f' Z' ∧ V.carrier = {x | f' x < 0} ∧ ∀ x ∈ K, f' =ᶠ[𝓝 x] f := by
  induction hs with
  | refl => exact ⟨f, Z, hf, hU, fun _ _ => .rfl⟩
  | bend _ hψ _ hK _ ih =>
    obtain ⟨f₁, Z₁, hf₁, hV, h⟩ := ih
    obtain ⟨f₂, Z₂, hf₂, hW, h'⟩ := exists_isOrdered_of_isBendIn hf₁ hV hψ
    exact ⟨f₂, Z₂, hf₂, hW, fun x hx => (h' x (disjoint_right.1 hK hx)).trans (h x hx)⟩

end Bends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M]

/-- **To be ordered is a local property** of a function. -/
theorem exists_isOrdered_of_forall {g : M → ℝ}
    (h : ∀ x, ∃ f Z, IsOrdered f Z ∧ g =ᶠ[𝓝 x] f) : ∃ Z, IsOrdered g Z := by
  have hg : IsMorseFunction (𝓡 3) g := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩ <;> obtain ⟨f, Z, hf, e⟩ := h x
    · exact hf.morse.1.contMDiffAt.congr_of_eventuallyEq e
    · exact (hf.morse.2 x ((isCriticalPoint_iff_of_eventuallyEq e).1 hx)).congr_of_eventuallyEq e
  obtain ⟨Z, hZ⟩ := hg.exists_isPseudoGradient
  refine ⟨Z, hg, hZ, ⟨hg.1, fun x hx => hZ.pos x fun hc => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨f, Y, hf, e⟩ := h x
    exact (hf.splitting.cut.pos x (e.eq_of_nhds ▸ hx)).ne'
      (DFunLike.congr_fun ((isCriticalPoint_iff_of_eventuallyEq e).1 hc).2 (Y x))
  · obtain ⟨f, Y, hf, e⟩ := h p
    rw [e.eq_of_nhds, isLowCritical_iff_of_eventuallyEq e]
    exact hf.splitting.neg_iff p ((isCriticalPoint_iff_of_eventuallyEq e).1 hp)

omit [T2Space M] in
/-- **A cut above a set.** A cut through a point is changed such that it passes above a closed set
which touches it there, and not above any other points of the upper part. -/
theorem exists_isSplitting_above {f k a : M → ℝ} {Z : M → Space} (hk : IsSplitting f Z k)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) {w : M} (hkw : k w = 0) (haw : a w = 0)
    (hpos : ∀ x, x ≠ w → 0 ≤ k x → 0 < a x) {C : Set M} (hC : IsClosed C)
    (hCk : ∀ x ∈ C, x ≠ w → k x < 0) (hCa : ∀ᶠ x in 𝓝 w, x ∈ C → a x ≤ 0) :
    ∃ k', IsSplitting f Z k' ∧ k' w = 0 ∧ (∀ x ∈ C, k' x ≤ 0) ∧
      ∀ x, x ≠ w → k' x ≤ 0 → k x < 0 := by
  have hX := hk.pseudoGradient.contMDiff_field
  have hkc := hk.cut.contMDiff
  set u : M → ℝ := fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) k x (Z x)
  set v : M → ℝ := fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) a x (Z x)
  -- near its level the cut rises
  obtain ⟨ε, hε, hεu⟩ : ∃ ε > 0, ∀ x, |k x| < ε → ε ≤ u x := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn ⟨w, mem_univ w⟩
      (hkc.continuous.abs.max (continuous_differential_apply hX hkc)).continuousOn
    refine ⟨max |k y| (u y), ?_, fun x hx =>
      (le_max_iff.1 (hy (mem_univ x))).resolve_left hx.not_ge⟩
    by_cases h : k y = 0
    · exact (hk.cut.pos y h).trans_le (le_max_right _ _)
    · exact (abs_pos.2 h).trans_le (le_max_left _ _)
  -- off a neighbourhood of the point the set is below a lower level
  obtain ⟨W, hW, hWo, hwW⟩ := mem_nhds_iff.1 hCa
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ x ∈ C, x ∉ W → k x ≤ -δ := by
    rcases (C \ W).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx hxW => (h.le ⟨hx, hxW⟩).elim⟩
    · obtain ⟨y, hy, hmax⟩ := (hC.sdiff hWo).isCompact.exists_isMaxOn h hkc.continuous.continuousOn
      exact ⟨-k y, neg_pos.2 (hCk y hy.1 fun e => hy.2 (e ▸ hwW)), fun x hx hxW =>
        (hmax ⟨hx, hxW⟩).trans_eq (neg_neg _).symm⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (ha.continuous.prodMk (continuous_differential_apply hX ha)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB w (mem_univ w))
  set μ := min ε δ / (B + 1)
  have hμ : 0 < μ := div_pos (lt_min hε hδ) (by linarith)
  have hμB : μ * B < min ε δ := by
    have h1 : μ * (B + 1) = min ε δ := div_mul_cancel₀ _ (by linarith)
    linarith
  have hle : ∀ x, |μ * a x| < min ε δ ∧ |μ * v x| < min ε δ := fun x => by
    rw [abs_mul, abs_mul, abs_of_pos hμ]
    exact ⟨(mul_le_mul_of_nonneg_left ((norm_fst_le (a x, v x)).trans (hB x (mem_univ x)))
      hμ.le).trans_lt hμB, (mul_le_mul_of_nonneg_left ((norm_snd_le (a x, v x)).trans
        (hB x (mem_univ x))) hμ.le).trans_lt hμB⟩
  have hd : ∀ x, differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y + μ * a y) x (Z x) = u x + μ * v x :=
    fun x => DFunLike.congr_fun ((hkc.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
      ((ha.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.const_smul μ)).mfderiv _
  refine ⟨fun x => k x + μ * a x, ⟨hk.pseudoGradient, ⟨hkc.add (contMDiff_const.mul ha),
    fun x hx => ?_⟩, fun p hp => ?_⟩, by simp [hkw, haw], fun x hx => ?_, fun x hxw hx => ?_⟩
  · have h1 := hle x
    have h2 := hεu x (by
      rw [eq_neg_of_add_eq_zero_left hx, abs_neg]
      exact h1.1.trans_le (min_le_left _ _))
    rw [hd]
    linarith [(abs_lt.1 h1.2).1, min_le_left ε δ]
  · rw [← hk.neg_iff p hp]
    have h1 := (hle p).1.trans_le (min_le_left _ _)
    have h2 : ε ≤ |k p| := not_lt.1 fun h => by
      have h3 := hεu p h
      have h4 : u p = 0 := by simp [u, hk.pseudoGradient.eq_zero p hp]
      linarith
    have h3 := abs_lt.1 h1
    rcases le_abs.1 h2 with h4 | h4
    · exact iff_of_false (by linarith) (by linarith)
    · exact iff_of_true (by linarith) (by linarith)
  · by_cases hxW : x ∈ W
    · refine add_nonpos ?_ (mul_nonpos_of_nonneg_of_nonpos hμ.le (hW hxW hx))
      by_cases hxw : x = w
      · rw [hxw, hkw]
      · exact (hCk x hx hxw).le
    · linarith [hδC x hx hxW, (abs_lt.1 (hle x).1).2, min_le_right ε δ]
  · by_contra! h
    exact hx.not_gt (add_pos_of_nonneg_of_pos h (mul_pos hμ (hpos x hxw h)))

end RefinedNotions.SignedNaturality

end
