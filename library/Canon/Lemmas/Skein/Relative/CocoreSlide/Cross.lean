/-
The crossing step of the walk of a cocore past a link.
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.Straighten
import Canon.Lemmas.Skein.Relative.CocoreSlide.Turn
import Canon.Lemmas.Skein.Relative.CocoreSlide.Margin
import Canon.Lemmas.Skein.Relative.CocoreSlide.WalkCalc

/-!
# The crossing step

Let `D` be an embedding of the plane in a surface and `K η` a family of subsets of the thickened
surface which, over a small disc about a point `q₀` of the open unit disc, are the narrowings
`{𝔟 (p₀ + q) | |q.2| ≤ η}` of one smooth strand `𝔟`, with common centre lines `C` which contain
that of `𝔟`.  If the shadow of the strand in the plane
is a local diffeomorphism at `p₀` and its centre line is not parallel to a vector `d`, the
cocore walks along the line through `q₀` in the direction `d` from one side of the strand to
the other in three steps of `Skein.Dent.IsCocoreStep`: to a point beside the strand, across the
strand, which is in crossing position after the shadow is straightened, and on.

## Main results

* `Skein.Dent.mem_planeLift_image_iff`: the points of the image of a set under the lift of a
  bijection of the plane.
* `Skein.Dent.exists_reflTransGen_isCocoreStep_of_strand`: the crossing step.
-/

open Set Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Skein

namespace Dent

variable {F : Type*} {D : EuclideanSpace ℝ (Fin 2) → F}

/-- A point over the image of `D` lies in the image of a set `K` under the lift of a bijection
`H` of the plane exactly when the point over its preimage lies in `K`. -/
theorem mem_planeLift_image_iff (hD : Injective D)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH₁H : ∀ u, H₁ (H u) = u)
    (hHH₁ : ∀ u, H (H₁ u) = u) {K : Set (F × unitInterval)} (v : EuclideanSpace ℝ (Fin 2))
    (t : unitInterval) :
    (D v, t) ∈ planeLift D (fun p => H p.1) '' K ↔ (D (H₁ v), t) ∈ K := by
  constructor
  · rintro ⟨x, hx, hxe⟩
    by_cases hr : x.1 ∈ range D
    · obtain ⟨z, hz⟩ := hr
      obtain ⟨x1, t'⟩ := x
      obtain rfl : D z = x1 := hz
      rw [planeLift_apply hD] at hxe
      have h1 : D (H z) = D v := congrArg Prod.fst hxe
      have h2 : t' = t := congrArg Prod.snd hxe
      rw [← hD h1, hH₁H, ← h2]
      exact hx
    · rw [planeLift_of_notMem _ hr] at hxe
      exact absurd ⟨v, (congrArg Prod.fst hxe).symm⟩ hr
  · intro h
    exact ⟨(D (H₁ v), t), h, by rw [planeLift_apply hD, hHH₁]⟩

/-- **The crossing step.**  Let `K η` be a family of subsets of the thickened surface which,
over a small disc about the point `q₀` of the open disc, are the narrowings
`{𝔟 (p₀ + q) | |q.2| ≤ η}` of one smooth strand `𝔟`, whose shadow in the plane is a local
diffeomorphism at `p₀` with the centre line not parallel to the vector `d`.  Then for small
`x < 0 < y` the cocore walks from `q₀ + x • d` to `q₀ + y • d` past `K η`, for all small
`η`, where `C` is a subset of every `K η` which contains the centre line of the strand. -/
theorem exists_reflTransGen_isCocoreStep_of_strand (hD : Injective D)
    {K : ℝ → Set (F × unitInterval)} {q₀ d : EuclideanSpace ℝ (Fin 2)}
    (hq₀ : q₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {𝔟 : ℝ × ℝ → F × unitInterval} {p₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hp₀ : p₀ ∈ U) (hrange : ∀ p ∈ U, (𝔟 p).1 ∈ range D)
    (hβ : ContDiffOn ℝ ∞ (fun p => invFun D (𝔟 p).1) U)
    (hθ : ContDiffOn ℝ ∞ (fun p => ((𝔟 p).2 : ℝ)) U) (h₀ : (𝔟 p₀).1 = D q₀)
    (hθ₀ : ((𝔟 p₀).2 : ℝ) ∈ Ioo (3 / 4 : ℝ) 1)
    (hinj : Injective (fderiv ℝ (fun p => invFun D (𝔟 p).1) p₀))
    (htr : ∀ x : ℝ, fderiv ℝ (fun p => invFun D (𝔟 p).1) p₀ (1, 0) ≠ x • d)
    (hiso : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ r' η₀ : ℝ, 0 < r' ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η, 0 < η → η ≤ η₀ → ∀ x : F × unitInterval, x.1 ∈ D '' Metric.closedBall q₀ r' →
        (x ∈ K η ↔ ∃ q : ℝ × ℝ, |q.1| < δ ∧ |q.2| ≤ η ∧ 𝔟 (p₀ + q) = x))
    {C : Set (F × unitInterval)} (hCK : ∀ η, 0 < η → η ≤ 1 → C ⊆ K η)
    (hC : ∀ q : ℝ, p₀ + (q, 0) ∈ U → 𝔟 (p₀ + (q, 0)) ∈ C) :
    ∃ ε > 0, ∀ x y : ℝ, -ε < x → x < 0 → 0 < y → y < ε → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η, 0 < η → η ≤ η₀ →
        Relation.ReflTransGen (IsCocoreStep D (K η) C) (q₀ + x • d) (q₀ + y • d) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, fun x y _ _ _ _ => ⟨1, one_pos, fun η _ _ => ?_⟩⟩
    rw [smul_zero, smul_zero]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hq₀n : ‖q₀‖ < 1 := mem_ball_zero_iff.1 hq₀
  set β : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => invFun D (𝔟 p).1 with hβdef
  set θ : ℝ × ℝ → ℝ := fun p => ((𝔟 p).2 : ℝ) with hθdef
  have hβ₀ : β p₀ = q₀ := by
    simp only [hβdef, h₀]
    exact leftInverse_invFun hD q₀
  have h𝔟 : ∀ p ∈ U, (𝔟 p).1 = D (β p) := fun p hp => (invFun_eq (hrange p hp)).symm
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fderiv ℝ β p₀ with hLdef
  -- the inverse of the derivative
  obtain ⟨M, hML, hLM⟩ : ∃ M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ,
      (∀ q, M (L q) = q) ∧ ∀ v, L (M v) = v := by
    have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    let A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearMap.linearEquivOfInjective (L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        hinj hdim).toContinuousLinearEquiv
    exact ⟨A.symm, fun q => A.symm_apply_apply q, fun v => A.apply_symm_apply v⟩
  -- the straightening of the shadow
  have hr : 0 < (1 - ‖q₀‖) / 2 := by linarith
  obtain ⟨δL, H, H₁, hδL, hHsm, hH₁sm, hH₁H, hHH₁, hHid, hHβ⟩ :=
    exists_contDiff_straighten hU hp₀ hβ hinj hr
  rw [hβ₀, ← hLdef] at hHβ
  rw [hβ₀] at hHid
  have hHq₀ : H q₀ = q₀ := by
    have h1 := hHβ 0 (by simpa using hδL.le)
    rwa [add_zero, hβ₀, map_zero, add_zero] at h1
  have hH₁q₀ : H₁ q₀ = q₀ := by
    have h1 := hH₁H q₀
    rwa [hHq₀] at h1
  have hHid' : ∀ u, ‖q₀‖ + (1 - ‖q₀‖) / 2 ≤ ‖u‖ → H u = u := by
    intro u hu
    refine hHid u ?_
    rw [dist_eq_norm]
    have := norm_sub_norm_le u q₀
    linarith
  -- the vectors of the straightened picture
  set T : EuclideanSpace ℝ (Fin 2) := L (1, 0) with hTdef
  have hT : T ≠ 0 := by
    intro h
    have h1 : ((1 : ℝ), (0 : ℝ)) = 0 := hinj (h.trans (map_zero L).symm)
    simp at h1
  have hTn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have hMT : M T = (1, 0) := hML _
  set e₀ : EuclideanSpace ℝ (Fin 2) := ‖T‖⁻¹ • T with he₀def
  have he₀ : ‖e₀‖ = 1 := by
    rw [he₀def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hTn]
  have he₀0 : e₀ ≠ 0 := fun h => by simp [h] at he₀
  have hMe₀ : (M e₀).2 = 0 := by
    rw [he₀def, map_smul, hMT]
    simp
  set ν : ℝ := (M (turn e₀)).2 with hνdef
  have hν : ν ≠ 0 := by
    intro h0
    have h1 : M (turn e₀) = (M (turn e₀)).1 • ((1 : ℝ), (0 : ℝ)) := by
      ext
      · simp
      · simpa using h0
    have h2 : turn e₀ = ((M (turn e₀)).1 * ‖T‖) • e₀ := by
      have h3 := congrArg L h1
      rw [hLM, map_smul] at h3
      have h4 : ((M (turn e₀)).1 * ‖T‖) • e₀ = (M (turn e₀)).1 • T := by
        rw [he₀def, smul_smul, mul_assoc, mul_inv_cancel₀ hTn, mul_one]
      rw [h4]
      exact h3
    have h4 : ⟪turn e₀, turn e₀⟫ = 0 := (exists_eq_smul_iff he₀0).1 ⟨_, h2⟩
    have h5 : turn e₀ = 0 := inner_self_eq_zero.1 h4
    exact turn_ne_zero he₀0 h5
  set κ : ℝ := (M d).2 with hκdef
  have hκ : κ ≠ 0 := by
    intro h0
    have h1 : M d = (M d).1 • ((1 : ℝ), (0 : ℝ)) := by
      ext
      · simp
      · simpa using h0
    have h2 : d = (M d).1 • T := by
      have h3 := congrArg L h1
      rwa [hLM, map_smul] at h3
    have h3 : (M d).1 ≠ 0 := fun h => hd0 (by rw [h2, h, zero_smul])
    refine htr ((M d).1)⁻¹ ?_
    nth_rewrite 2 [h2]
    rw [smul_smul, inv_mul_cancel₀ h3, one_smul]
  -- the side of the strand along the line
  have hβdiff : DifferentiableAt ℝ β p₀ := (hβ.contDiffAt (hU.mem_nhds hp₀)).differentiableAt hn
  have hHdiff : DifferentiableAt ℝ H (β p₀) := hHsm.contDiffAt.differentiableAt hn
  obtain ⟨ε₁, hε₁, hsign⟩ := exists_forall_mul_pos hβdiff M hLM hHdiff hδL
    (by rw [hβ₀]; exact hHβ) (d := d) hκ
  rw [hβ₀] at hsign
  -- the box of the strand
  obtain ⟨δ₁, hδ₁, hiso⟩ := hiso
  have hU' : IsOpen (U ∩ θ ⁻¹' Ioo (3 / 4 : ℝ) 1) :=
    hθ.continuousOn.isOpen_inter_preimage hU isOpen_Ioo
  obtain ⟨δU, hδU, hballU⟩ := Metric.isOpen_iff.1 hU' p₀ ⟨hp₀, hθ₀⟩
  set δ : ℝ := min (min δL δ₁) (δU / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδL hδ₁) (half_pos hδU)
  have hδδL : δ ≤ δL := (min_le_left _ _).trans (min_le_left _ _)
  have hδU' : ∀ q : ℝ × ℝ, ‖q‖ ≤ δ → p₀ + q ∈ U ∧ θ (p₀ + q) ∈ Ioo (3 / 4 : ℝ) 1 := by
    intro q hq
    refine hballU ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith [min_le_right (min δL δ₁) (δU / 2), half_lt_self hδU]
  obtain ⟨r', η₁, hr', hη₁, hη₁1, hK⟩ := hiso δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  -- the chart of the straightened picture
  have hψc : Continuous fun q : ℝ × ℝ => H₁ (q₀ + L q) :=
    hH₁sm.continuous.comp (continuous_const.add L.continuous)
  obtain ⟨δ₂', hδ₂', hψ⟩ : ∃ δ₂' > 0, ∀ q : ℝ × ℝ, ‖q‖ < δ₂' →
      dist (H₁ (q₀ + L q)) q₀ < min r' (1 - ‖q₀‖) := by
    obtain ⟨δ₂', hδ₂', h1⟩ := Metric.continuous_iff.1 hψc 0 (min r' (1 - ‖q₀‖))
      (lt_min hr' (by linarith))
    refine ⟨δ₂', hδ₂', fun q hq => ?_⟩
    have h2 := h1 q (by rwa [dist_zero_right])
    rwa [map_zero, add_zero, hH₁q₀] at h2
  set δ₂ : ℝ := min (δ / 2) (δ₂' / 2) with hδ₂def
  have hδ₂ : 0 < δ₂ := lt_min (half_pos hδ) (half_pos hδ₂')
  have hδ₂δ : δ₂ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hψ' : ∀ q : ℝ × ℝ, ‖q‖ ≤ δ₂ →
      H₁ (q₀ + L q) ∈ Metric.closedBall q₀ r' ∧ H₁ (q₀ + L q) ∈ Metric.ball (0 : _) 1 := by
    intro q hq
    have h1 := hψ q (lt_of_le_of_lt hq (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂')))
    refine ⟨Metric.mem_closedBall.2 (h1.le.trans (min_le_left _ _)), mem_ball_zero_iff.2 ?_⟩
    have h2 : dist (H₁ (q₀ + L q)) q₀ < 1 - ‖q₀‖ := lt_of_lt_of_le h1 (min_le_right _ _)
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le (H₁ (q₀ + L q)) q₀
    linarith
  have hβq : ∀ q : ℝ × ℝ, ‖q‖ ≤ δ → β (p₀ + q) = H₁ (q₀ + L q) := by
    intro q hq
    rw [← hHβ q (hq.trans hδδL), hH₁H]
  -- the narrowings of the strand in the chart
  have hKL : ∀ η, 0 < η → η ≤ η₁ → η ≤ δ → ∀ q : ℝ × ℝ, ‖q‖ ≤ δ₂ → ∀ t : unitInterval,
      ((D (H₁ (q₀ + L q)), t) ∈ K η ↔ |q.2| ≤ η ∧ (t : ℝ) = θ (p₀ + q)) := by
    intro η hη hη1 hηδ q hq t
    rw [hK η hη hη1 _ ⟨_, (hψ' q hq).1, rfl⟩]
    constructor
    · rintro ⟨q', hq'1, hq'2, hq'⟩
      have hq'δ : ‖q'‖ ≤ δ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le hq'1.le (hq'2.trans hηδ)
      have h1 : D (β (p₀ + q')) = D (H₁ (q₀ + L q)) := by
        rw [← h𝔟 _ (hδU' q' hq'δ).1, hq']
      have h2 : H₁ (q₀ + L q') = H₁ (q₀ + L q) := by
        rw [← hβq q' hq'δ]
        exact hD h1
      have h3 : q₀ + L q' = q₀ + L q := by
        have h4 := congrArg H h2
        rwa [hHH₁, hHH₁] at h4
      have h5 : q' = q := by
        have h6 := congrArg M (add_left_cancel h3)
        rwa [hML, hML] at h6
      subst h5
      refine ⟨hq'2, ?_⟩
      simp only [hθdef, hq']
    · rintro ⟨hq2, ht⟩
      have hqδ : ‖q‖ ≤ δ := hq.trans hδ₂δ.le
      refine ⟨q, lt_of_le_of_lt ((norm_fst_le q).trans hq) hδ₂δ |> fun h => by
        rwa [Real.norm_eq_abs] at h, hq2, Prod.ext ?_ (Subtype.ext ht.symm)⟩
      change (𝔟 (p₀ + q)).1 = D (H₁ (q₀ + L q))
      rw [h𝔟 _ (hδU' q hqδ).1, hβq q hqδ]
  -- the centre line of the strand in the chart
  have hCL : ∀ q : ℝ × ℝ, ‖q‖ ≤ δ₂ → ∀ t : unitInterval,
      ((D (H₁ (q₀ + L q)), t) ∈ C ↔ q.2 = 0 ∧ (t : ℝ) = θ (p₀ + q)) := by
    intro q hq t
    have hqδ : ‖q‖ ≤ δ := hq.trans hδ₂δ.le
    constructor
    · intro hmem
      have hsmall : ∀ η, 0 < η → η ≤ min η₁ δ → |q.2| ≤ η ∧ (t : ℝ) = θ (p₀ + q) := fun η hη hle =>
        (hKL η hη (hle.trans (min_le_left _ _)) (hle.trans (min_le_right _ _)) q hq t).1
          (hCK η hη ((hle.trans (min_le_left _ _)).trans hη₁1) hmem)
      refine ⟨?_, (hsmall _ (lt_min hη₁ hδ) le_rfl).2⟩
      by_contra hne
      have hpos' : 0 < min (|q.2| / 2) (min η₁ δ) :=
        lt_min (half_pos (abs_pos.2 hne)) (lt_min hη₁ hδ)
      linarith [(hsmall _ hpos' (min_le_right _ _)).1, min_le_left (|q.2| / 2) (min η₁ δ),
        abs_pos.2 hne]
    · rintro ⟨hq2, ht⟩
      have he : q = (q.1, 0) := Prod.ext rfl hq2
      have h1 : 𝔟 (p₀ + q) ∈ C := by
        rw [he]
        exact hC q.1 (by rw [← he]; exact (hδU' q hqδ).1)
      have h2 : 𝔟 (p₀ + q) = (D (H₁ (q₀ + L q)), t) :=
        Prod.ext (by rw [h𝔟 _ (hδU' q hqδ).1, hβq q hqδ]) (Subtype.ext ht.symm)
      rwa [h2] at h1
  -- the height of the strand as a function on the plane
  obtain ⟨τ, hτsm, hτval, hτeq⟩ : ∃ τ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ τ ∧
      (∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) ∧ ∀ q : ℝ × ℝ, ‖q‖ ≤ δ₂ → τ (q₀ + L q) = θ (p₀ + q) := by
    have hc : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => p₀ + M (v - q₀) :=
      contDiff_const.add (M.contDiff.comp (contDiff_id.sub contDiff_const))
    obtain ⟨τ, hτsm, hτval, hτeq⟩ := exists_contDiff_forall_mem_Ioo
      (V := (fun v : EuclideanSpace ℝ (Fin 2) => p₀ + M (v - q₀)) ⁻¹' (U ∩ θ ⁻¹' Ioo (3 / 4 : ℝ) 1))
      (S := (fun q : ℝ × ℝ => q₀ + L q) '' Metric.closedBall 0 δ₂)
      (τ₀ := fun v => θ (p₀ + M (v - q₀))) (hU'.preimage hc.continuous)
      ((isCompact_closedBall 0 δ₂).image (continuous_const.add L.continuous))
      (by
        rintro _ ⟨q, hq, rfl⟩
        change p₀ + M (q₀ + L q - q₀) ∈ U ∩ θ ⁻¹' Ioo (3 / 4 : ℝ) 1
        rw [add_sub_cancel_left, hML]
        exact hδU' q ((mem_closedBall_zero_iff.1 hq).trans hδ₂δ.le))
      (hθ.comp hc.contDiffOn fun v hv => hv.1) (lo := 3 / 4) (hi := 1) (by norm_num)
      (fun v hv => hv.2)
    refine ⟨τ, hτsm, hτval, fun q hq => ?_⟩
    rw [hτeq _ ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩, add_sub_cancel_left, hML]
  -- a bound for the chart
  obtain ⟨B, hB, hMB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ v, ‖M v‖ ≤ B * ‖v‖ :=
    ⟨‖M‖ + 1, by positivity, fun v => (M.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))⟩
  have hνpos : 0 < |ν| := abs_pos.2 hν
  -- the crossing position
  have hpos : ∀ η, 0 < η → η ≤ η₁ → η ≤ δ → 24 * B * η ≤ δ₂ * |ν| → ∀ σ : ℝ, |σ| = 1 →
      IsCrossingPosition D q₀ (σ • e₀) (2 * η / |ν|)
        (planeLift D (fun p => H p.1) '' K η) (planeLift D (fun p => H p.1) '' C) := by
    intro η hη hη1 hηδ hηC σ hσ
    refine ⟨τ, hτsm, hτval, fun x y t hx hy => ?_⟩
    set q : ℝ × ℝ := M (x • σ • e₀ + y • turn (σ • e₀)) with hq
    have hv : q₀ + x • σ • e₀ + y • turn (σ • e₀) = q₀ + L q := by rw [hq, hLM, add_assoc]
    have hqn : ‖q‖ ≤ δ₂ := by
      have h1 : ‖x • σ • e₀ + y • turn (σ • e₀)‖ ≤ |x| + |y| := by
        have h3 : ‖σ • e₀‖ = 1 := by rw [norm_smul, he₀, Real.norm_eq_abs, hσ, mul_one]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, h3, Real.norm_eq_abs, mul_one]
        · rw [norm_smul, norm_turn, h3, Real.norm_eq_abs, mul_one]
      have h2 : ‖q‖ ≤ B * (12 * (2 * η / |ν|)) :=
        (hMB _).trans (mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hB.le)
      have h3 : B * (12 * (2 * η / |ν|)) = 24 * B * η / |ν| := by ring
      rw [h3] at h2
      exact h2.trans ((div_le_iff₀ hνpos).2 hηC)
    have hq2 : q.2 = y * σ * ν := by
      have h3 : (M (σ • e₀)).2 = 0 := by
        rw [map_smul, Prod.smul_snd, hMe₀, smul_zero]
      have h4 : (M (turn (σ • e₀))).2 = σ * ν := by
        rw [turn_smul, map_smul, Prod.smul_snd, smul_eq_mul]
      have h5 : q = x • M (σ • e₀) + y • M (turn (σ • e₀)) := by
        rw [hq, map_add, map_smul M x (σ • e₀), map_smul M y]
      rw [h5, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h3, h4, smul_zero, zero_add,
        smul_eq_mul, mul_assoc]
    have h1 : |y * σ * ν| ≤ η ↔ |y| ≤ 2 * η / |ν| / 2 := by
      rw [abs_mul, abs_mul, hσ, mul_one, mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero,
        le_div_iff₀ hνpos]
    have h2 : y * σ * ν = 0 ↔ y = 0 := by
      have hσ0 : σ ≠ 0 := abs_ne_zero.1 (by rw [hσ]; exact one_ne_zero)
      simp [hσ0, hν]
    rw [hv, mem_planeLift_image_iff hD hH₁H hHH₁, mem_planeLift_image_iff hD hH₁H hHH₁,
      hKL η hη hη1 hηδ q hqn t, hCL q hqn t, hτeq q hqn, hq2, h1, h2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- two points of the chart on one side of the strand
  have hside : ∀ η, 0 < η → η ≤ η₁ → η ≤ δ → ∀ s : ℝ, |s| = 1 → ∀ q q' : ℝ × ℝ, ‖q‖ ≤ δ₂ →
      ‖q'‖ ≤ δ₂ → η < s * q.2 → η < s * q'.2 →
      IsCocoreStep D (K η) C (H₁ (q₀ + L q)) (H₁ (q₀ + L q')) := by
    intro η hη hη1 hηδ s hs q q' hq hq' hsq hsq'
    have hseg : ∀ u ∈ segment ℝ q q', ‖u‖ ≤ δ₂ ∧ η < s * u.2 := by
      intro u hu
      refine ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℝ × ℝ) δ₂).segment_subset
        (mem_closedBall_zero_iff.2 hq) (mem_closedBall_zero_iff.2 hq') hu), ?_⟩
      have hlin : IsLinearMap ℝ fun u : ℝ × ℝ => s * u.2 :=
        ⟨fun u u' => by simp [mul_add], fun c u => by simp [mul_left_comm]⟩
      exact (convex_halfSpace_gt hlin η).segment_subset hsq hsq' hu
    refine ⟨(hψ' q hq).2, (hψ' q' hq').2,
      Or.inl ⟨(fun u : ℝ × ℝ => H₁ (q₀ + L u)) '' segment ℝ q q',
        (convex_segment q q').isPreconnected.image _ hψc.continuousOn,
        ⟨q, left_mem_segment ℝ q q', rfl⟩, ⟨q', right_mem_segment ℝ q q', rfl⟩, ?_, ?_⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact (hψ' u (hseg u hu).1).2
    · rintro _ ⟨u, hu, rfl⟩
      rw [Set.disjoint_left]
      rintro ⟨x1, t⟩ hxK ⟨hx1, -⟩
      obtain rfl : x1 = D (H₁ (q₀ + L u)) := hx1
      have h1 := ((hKL η hη hη1 hηδ u (hseg u hu).1 t).1 hxK).1
      have h2 : s * u.2 ≤ |u.2| := by
        have h3 := le_abs_self (s * u.2)
        rwa [abs_mul, hs, one_mul] at h3
      linarith [(hseg u hu).2]
  -- the line in the chart
  obtain ⟨ε₂, hε₂, hline⟩ : ∃ ε₂ > 0, ∀ x : ℝ, |x| < ε₂ → ‖M (H (q₀ + x • d) - q₀)‖ ≤ δ₂ := by
    have hc : Continuous fun x : ℝ => M (H (q₀ + x • d) - q₀) :=
      M.continuous.comp ((hHsm.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const)
    obtain ⟨ε₂, hε₂, h1⟩ := Metric.continuous_iff.1 hc 0 δ₂ hδ₂
    refine ⟨ε₂, hε₂, fun x hx => ?_⟩
    have h2 := h1 x (by rwa [Real.dist_eq, sub_zero])
    rw [zero_smul, add_zero, hHq₀, sub_self, map_zero, dist_zero_right] at h2
    exact h2.le
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x y hx hx0 hy0 hy => ?_⟩
  set qx : ℝ × ℝ := M (H (q₀ + x • d) - q₀) with hqxdef
  set qy : ℝ × ℝ := M (H (q₀ + y • d) - q₀) with hqydef
  have hxabs : |x| < min ε₁ ε₂ := by
    rw [abs_of_neg hx0]
    linarith
  have hyabs : |y| < min ε₁ ε₂ := by rwa [abs_of_pos hy0]
  have hqx : ‖qx‖ ≤ δ₂ := hline x (hxabs.trans_le (min_le_right _ _))
  have hqy : ‖qy‖ ≤ δ₂ := hline y (hyabs.trans_le (min_le_right _ _))
  have hsx : 0 < qx.2 * (κ * x) := hsign x (hxabs.trans_le (min_le_left _ _)) hx0.ne
  have hsy : 0 < qy.2 * (κ * y) := hsign y (hyabs.trans_le (min_le_left _ _)) hy0.ne'
  have hx' : H₁ (q₀ + L qx) = q₀ + x • d := by
    rw [hqxdef, hLM, add_sub_cancel, hH₁H]
  have hy' : H₁ (q₀ + L qy) = q₀ + y • d := by
    rw [hqydef, hLM, add_sub_cancel, hH₁H]
  -- the sides of the two points
  have hκx : qx.2 * κ < 0 := by
    by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h) hx0.le
    rw [mul_assoc] at h1
    linarith
  have hκy : 0 < qy.2 * κ := by
    by_contra h
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hy0.le
    rw [mul_assoc] at h1
    linarith
  obtain ⟨s₀, hs₀, hs₀x, hs₀y⟩ : ∃ s₀ : ℝ, |s₀| = 1 ∧ 0 < s₀ * qx.2 ∧ 0 < -s₀ * qy.2 := by
    rcases lt_trichotomy qx.2 0 with h | h | h
    · have hκpos : 0 < κ := by
        by_contra hk
        linarith [mul_nonneg_of_nonpos_of_nonpos h.le (not_lt.1 hk)]
      have hqy0 : 0 < qy.2 := by
        by_contra hq
        linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hq) hκpos.le]
      exact ⟨-1, by simp, by linarith, by linarith⟩
    · rw [h, zero_mul] at hκx
      exact absurd hκx (lt_irrefl _)
    · have hκneg : κ < 0 := by
        by_contra hk
        linarith [mul_nonneg h.le (not_lt.1 hk)]
      have hqy0 : qy.2 < 0 := by
        by_contra hq
        linarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hq) hκneg.le]
      exact ⟨1, by simp, by linarith, by linarith⟩
  have hs₀sq : s₀ * s₀ = 1 := by rw [← abs_mul_abs_self, hs₀, mul_one]
  set σ : ℝ := s₀ * (ν / |ν|) with hσdef
  have hσ : |σ| = 1 := by rw [hσdef, abs_mul, hs₀, abs_div, abs_abs, div_self hνpos.ne', mul_one]
  have hσν : σ * ν = s₀ * |ν| := by
    rw [hσdef, mul_assoc, div_mul_eq_mul_div, ← abs_mul_abs_self ν, mul_div_assoc,
      div_self hνpos.ne', mul_one]
  have hσe : ‖σ • e₀‖ = 1 := by rw [norm_smul, he₀, Real.norm_eq_abs, hσ, mul_one]
  refine ⟨min (min η₁ δ) (min (min (s₀ * qx.2) (-s₀ * qy.2) / 2)
    (min (δ₂ * |ν| / (24 * B)) ((1 - ‖q₀‖) * |ν| / 36))), ?_, fun η hη hηle => ?_⟩
  · exact lt_min (lt_min hη₁ hδ) (lt_min (half_pos (lt_min hs₀x hs₀y))
      (lt_min (div_pos (mul_pos hδ₂ hνpos) (by positivity))
        (div_pos (mul_pos (by linarith) hνpos) (by norm_num))))
  have hη1 : η ≤ η₁ := hηle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηδ : η ≤ δ := hηle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηs : η ≤ min (s₀ * qx.2) (-s₀ * qy.2) / 2 :=
    hηle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηx : η < s₀ * qx.2 := by
    linarith [min_le_left (s₀ * qx.2) (-s₀ * qy.2), lt_min hs₀x hs₀y]
  have hηy : η < -s₀ * qy.2 := by
    linarith [min_le_right (s₀ * qx.2) (-s₀ * qy.2), lt_min hs₀x hs₀y]
  have hηC : 24 * B * η ≤ δ₂ * |ν| := by
    have h1 : η ≤ δ₂ * |ν| / (24 * B) :=
      hηle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * B)).1 h1
    linarith
  have hηq : 36 * η ≤ (1 - ‖q₀‖) * |ν| := by
    have h1 : η ≤ (1 - ‖q₀‖) * |ν| / 36 :=
      hηle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  -- the scale of the crossing and the two points beside the strand
  set ρ : ℝ := 2 * η / |ν| with hρdef
  have hρ : 0 < ρ := div_pos (by linarith) hνpos
  have hρν : ρ * |ν| = 2 * η := div_mul_cancel₀ _ hνpos.ne'
  have hcρ : ‖q₀‖ + 9 * ρ < 1 := by
    have h1 : 9 * ρ * |ν| < (1 - ‖q₀‖) * |ν| := by
      rw [mul_assoc, hρν]
      linarith
    have h2 := lt_of_mul_lt_mul_right h1 hνpos.le
    linarith
  set qp : ℝ × ℝ := M ((3 * ρ / 4) • turn (σ • e₀)) with hqpdef
  have hqp2 : qp.2 = 3 * η / 2 * s₀ := by
    rw [hqpdef, turn_smul, map_smul, map_smul, Prod.smul_snd, Prod.smul_snd, smul_eq_mul,
      smul_eq_mul, ← hνdef, hσν]
    have h1 : 3 * ρ / 4 * (s₀ * |ν|) = 3 / 4 * s₀ * (ρ * |ν|) := by ring
    rw [h1, hρν]
    ring
  have hqpn : ‖qp‖ ≤ δ₂ := by
    have h1 : ‖(3 * ρ / 4) • turn (σ • e₀)‖ = 3 * ρ / 4 := by
      rw [norm_smul, norm_turn, hσe, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h2 : ‖qp‖ ≤ B * (3 * ρ / 4) := by
      rw [← h1]
      exact hMB _
    have h3 : B * ρ * |ν| ≤ δ₂ * |ν| / 12 := by
      rw [mul_assoc, hρν]
      linarith
    have h4 : B * ρ ≤ δ₂ / 12 := by
      have h5 : δ₂ * |ν| / 12 = δ₂ / 12 * |ν| := by ring
      rw [h5] at h3
      exact le_of_mul_le_mul_right h3 hνpos
    have h5 : 0 < B * ρ := mul_pos hB hρ
    linarith
  have hLqp : q₀ + L qp = q₀ + (3 * ρ / 4) • turn (σ • e₀) := by rw [hqpdef, hLM]
  have hLqm : q₀ + L (-qp) = q₀ - (3 * ρ / 4) • turn (σ • e₀) := by
    rw [map_neg, hqpdef, hLM, sub_eq_add_neg]
  have hqmn : ‖-qp‖ ≤ δ₂ := by rwa [norm_neg]
  -- the three steps
  have step1 : IsCocoreStep D (K η) C (H₁ (q₀ + L qx)) (H₁ (q₀ + L qp)) := by
    refine hside η hη hη1 hηδ s₀ hs₀ qx qp hqx hqpn hηx ?_
    rw [hqp2]
    have h1 : s₀ * (3 * η / 2 * s₀) = 3 * η / 2 * (s₀ * s₀) := by ring
    rw [h1, hs₀sq]
    linarith
  have step3 : IsCocoreStep D (K η) C (H₁ (q₀ + L (-qp))) (H₁ (q₀ + L qy)) := by
    refine hside η hη hη1 hηδ (-s₀) (by rwa [abs_neg]) (-qp) qy hqmn hqy ?_ hηy
    rw [Prod.snd_neg, hqp2]
    have h1 : -s₀ * -(3 * η / 2 * s₀) = 3 * η / 2 * (s₀ * s₀) := by ring
    rw [h1, hs₀sq]
    linarith
  have step2 : IsCocoreStep D (K η) C (H₁ (q₀ + L qp)) (H₁ (q₀ + L (-qp))) := by
    refine ⟨(hψ' qp hqpn).2, (hψ' (-qp) hqmn).2, Or.inr ⟨q₀, σ • e₀, ρ, H, H₁, hρ, hσe, hcρ,
      hHsm, hH₁sm, hH₁H, hHH₁, ⟨‖q₀‖ + (1 - ‖q₀‖) / 2, by linarith, hHid'⟩,
      hpos η hη hη1 hηδ hηC σ hσ, ?_, ?_⟩⟩
    · rw [hHH₁, hLqp]
    · rw [hHH₁, hLqm]
  rw [← hx', ← hy']
  exact ((Relation.ReflTransGen.single step1).tail step2).tail step3

end Dent

end Skein
