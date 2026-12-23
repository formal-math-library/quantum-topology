import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Surfaces carried to the round sphere by diffeomorphisms of space

Space is written `ℂ × ℝ`, with the height as the second coordinate. A set is roundable when a
diffeomorphism of space takes the round sphere onto it; it then has an inside and an outside, and
a roundable set inside another has its whole inside there.

## Main definitions

* `Canon.Alexander.roundSphere`, `Canon.Alexander.roundBall`, `Canon.Alexander.roundExterior`
* `Canon.Alexander.IsRoundable`
-/

noncomputable section

open Set Metric Bornology
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- The square of the Euclidean norm on `ℂ × ℝ`. -/
def sqNorm (p : ℂ × ℝ) : ℝ := ‖p.1‖ ^ 2 + p.2 ^ 2

/-- The round unit sphere of `ℂ × ℝ`. -/
def roundSphere : Set (ℂ × ℝ) := {p | sqNorm p = 1}

/-- The open round unit ball of `ℂ × ℝ`. -/
def roundBall : Set (ℂ × ℝ) := {p | sqNorm p < 1}

/-- The outside of the round unit sphere. -/
def roundExterior : Set (ℂ × ℝ) := {p | 1 < sqNorm p}

/-- A diffeomorphism of space takes the round sphere onto the set. -/
def IsRoundable (S : Set (ℂ × ℝ)) : Prop :=
  ∃ Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), Φ '' roundSphere = S

/-- The square norm is smooth. -/
lemma contDiff_sqNorm : ContDiff ℝ ∞ sqNorm := by
  unfold sqNorm
  exact ((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2)

/-- The ball is open. -/
lemma isOpen_roundBall : IsOpen roundBall :=
  isOpen_lt contDiff_sqNorm.continuous continuous_const

/-- The outside is open. -/
lemma isOpen_roundExterior : IsOpen roundExterior :=
  isOpen_lt continuous_const contDiff_sqNorm.continuous

/-- The Euclidean model of `ℂ × ℝ`. -/
private abbrev W := WithLp 2 (ℂ × ℝ)

/-- The linear identification of the Euclidean model with `ℂ × ℝ`. -/
private def model : W ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ

private lemma norm_sq_model (w : W) : ‖w‖ ^ 2 = sqNorm (model w) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [sqNorm, model]

private lemma preimage_roundSphere : model ⁻¹' roundSphere = sphere 0 1 := by
  ext w
  rw [mem_preimage, mem_sphere_zero_iff_norm, roundSphere, mem_ofPred_eq, ← norm_sq_model,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

private lemma one_lt_rank : 1 < Module.rank ℝ W := by
  rw [← Module.finrank_eq_rank ℝ W, LinearEquiv.finrank_eq model.toLinearEquiv]
  simp [Complex.finrank_real_complex]

/-- The sphere is compact. -/
lemma isCompact_roundSphere : IsCompact roundSphere := by
  rw [← image_preimage_eq (f := model) roundSphere model.surjective, preimage_roundSphere]
  exact (isCompact_sphere 0 1).image model.continuous

/-- The sphere is connected. -/
lemma isConnected_roundSphere : IsConnected roundSphere := by
  rw [← image_preimage_eq (f := model) roundSphere model.surjective, preimage_roundSphere]
  exact (isConnected_sphere one_lt_rank 0 zero_le_one).image _ model.continuous.continuousOn

/-- The ball is bounded. -/
lemma isBounded_roundBall : IsBounded roundBall := by
  refine isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 1) |>.subset fun p hp => ?_
  have hp' : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := hp
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨by nlinarith [sq_nonneg p.2, norm_nonneg p.1],
    abs_le.2 ⟨by nlinarith [sq_nonneg ‖p.1‖], by nlinarith [sq_nonneg ‖p.1‖]⟩⟩

/-- The outside is connected and not bounded. -/
lemma isConnected_roundExterior : IsConnected roundExterior ∧ ¬ IsBounded roundExterior := by
  have h : model ⁻¹' roundExterior =
      (fun q : ℝ × W => q.1 • q.2) '' (Ioi (1 : ℝ) ×ˢ sphere (0 : W) 1) := by
    ext w
    rw [mem_preimage, roundExterior, mem_ofPred_eq, ← norm_sq_model,
      one_lt_sq_iff₀ (norm_nonneg _)]
    refine ⟨fun hw => ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨hw, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]
    · simp [smul_smul, mul_inv_cancel₀ (show ‖w‖ ≠ 0 by linarith)]
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      rw [mem_Ioi] at ht
      simp only at hu ⊢
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ht
  refine ⟨?_, fun hb => ?_⟩
  · rw [← image_preimage_eq (f := model) roundExterior model.surjective, h]
    exact ((isConnected_Ioi.prod (isConnected_sphere one_lt_rank 0 zero_le_one)).image _
      continuous_smul.continuousOn).image _ model.continuous.continuousOn
  · obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hmem : ((0 : ℂ), max R 1 + 1) ∈ roundExterior := by
      have : (1 : ℝ) < max R 1 + 1 := by linarith [le_max_right R 1]
      simp only [roundExterior, sqNorm, mem_ofPred_eq]
      nlinarith [norm_zero (E := ℂ)]
    have := hR hmem
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at this
    linarith [this.2.2, le_max_left R 1]

/-- The image of a roundable set under a diffeomorphism is roundable. -/
lemma IsRoundable.image {S : Set (ℂ × ℝ)} (h : IsRoundable S)
    (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : IsRoundable (Ψ '' S) := by
  obtain ⟨Φ, rfl⟩ := h
  exact ⟨Φ.trans Ψ, by rw [Diffeomorph.coe_trans, image_comp]⟩

/-- A set is roundable if a diffeomorphic image of it is. -/
lemma IsRoundable.of_image {S : Set (ℂ × ℝ)} (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    (h : IsRoundable (Ψ '' S)) : IsRoundable S := by
  simpa using h.image Ψ.symm

/-- A roundable set is compact. -/
lemma IsRoundable.isCompact {S : Set (ℂ × ℝ)} (h : IsRoundable S) : IsCompact S := by
  obtain ⟨Φ, rfl⟩ := h
  exact isCompact_roundSphere.image Φ.continuous

/-- A roundable set is connected. -/
lemma IsRoundable.isConnected {S : Set (ℂ × ℝ)} (h : IsRoundable S) : IsConnected S := by
  obtain ⟨Φ, rfl⟩ := h
  exact isConnected_roundSphere.image _ Φ.continuous.continuousOn

variable {Φ Φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A connected set off the image of the sphere lies inside or outside it. -/
lemma subset_inside_or_outside {Y : Set (ℂ × ℝ)} (hY : IsPreconnected Y)
    (hd : Disjoint Y (Φ '' roundSphere)) :
    Y ⊆ Φ '' roundBall ∨ Y ⊆ Φ '' roundExterior := by
  refine hY.subset_or_subset (Φ.toHomeomorph.isOpenMap _ isOpen_roundBall)
    (Φ.toHomeomorph.isOpenMap _ isOpen_roundExterior) ?_ fun y hy => ?_
  · exact (disjoint_image_iff Φ.injective).2
      (disjoint_left.2 fun p (hp : sqNorm p < 1) (hp' : 1 < sqNorm p) => lt_asymm hp hp')
  · obtain ⟨p, rfl⟩ := Φ.surjective y
    have : sqNorm p ≠ 1 := fun h => disjoint_left.1 hd hy ⟨p, h, rfl⟩
    rcases this.lt_or_gt with h | h
    · exact Or.inl ⟨p, h, rfl⟩
    · exact Or.inr ⟨p, h, rfl⟩

/-- Two diffeomorphisms with the same image of the sphere have the same outside. -/
lemma image_exterior_eq (h : Φ' '' roundSphere = Φ '' roundSphere) :
    Φ' '' roundExterior = Φ '' roundExterior := by
  have key : ∀ F G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), F '' roundSphere = G '' roundSphere →
      F '' roundExterior ⊆ G '' roundExterior := fun F G e => by
    refine (subset_inside_or_outside (Φ := G) (isConnected_roundExterior.1.image _
      F.continuous.continuousOn).isPreconnected ?_).resolve_left fun hin => ?_
    · rw [← e]
      exact (disjoint_image_iff F.injective).2 (disjoint_left.2
        fun p (hp : 1 < sqNorm p) (hp' : sqNorm p = 1) => hp.ne' hp')
    · refine isConnected_roundExterior.2 ?_
      have hb : IsBounded (G '' roundBall) :=
        ((isCompact_of_isClosed_isBounded isClosed_closure
          isBounded_roundBall.closure).image G.continuous).isBounded.subset
          (image_mono subset_closure)
      have := ((isCompact_of_isClosed_isBounded isClosed_closure (hb.subset hin).closure).image
        F.symm.continuous).isBounded.subset (image_mono subset_closure)
      simpa using this
  exact (key _ _ h).antisymm (key _ _ h.symm)

/-- A roundable set in the inside of another has its inside there too. -/
lemma inside_subset_of_subset (h : Φ' '' roundSphere ⊆ Φ '' roundBall) :
    Φ' '' roundBall ⊆ Φ '' roundBall := by
  have hout : Φ '' roundExterior ⊆ Φ' '' roundExterior := by
    rcases subset_inside_or_outside (Φ := Φ') (isConnected_roundExterior.1.image _
      Φ.continuous.continuousOn).isPreconnected (disjoint_left.2 fun y hy hy' => by
        obtain ⟨p, hp, rfl⟩ := hy
        obtain ⟨q, hq, hqp⟩ := h hy'
        exact lt_asymm (Φ.injective hqp ▸ hq : sqNorm p < 1) hp) with hin | hout
    · refine absurd ?_ isConnected_roundExterior.2
      have hb : IsBounded (Φ' '' roundBall) :=
        ((isCompact_of_isClosed_isBounded isClosed_closure
          isBounded_roundBall.closure).image Φ'.continuous).isBounded.subset
          (image_mono subset_closure)
      have : IsBounded (Φ '' roundExterior) := hb.subset hin
      have := ((isCompact_of_isClosed_isBounded isClosed_closure this.closure).image
        Φ.symm.continuous).isBounded.subset (image_mono subset_closure)
      simpa using this
    · exact hout
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq⟩ := Φ.surjective (Φ' p)
  have h1 : ¬ 1 < sqNorm q := fun hlt => by
    obtain ⟨r, hr, hrp⟩ := hout ⟨q, hlt, hq⟩
    exact lt_asymm (Φ'.injective hrp ▸ hr : 1 < sqNorm p) hp
  rcases (not_lt.1 h1).lt_or_eq with hlt | heq
  · exact ⟨q, hlt, hq⟩
  · exfalso
    have hopen : IsOpen (Φ.symm '' (Φ' '' roundBall)) :=
      Φ.symm.toHomeomorph.isOpenMap _ (Φ'.toHomeomorph.isOpenMap _ isOpen_roundBall)
    have hqm : q ∈ Φ.symm '' (Φ' '' roundBall) :=
      ⟨Φ' p, ⟨p, hp, rfl⟩, by rw [← hq]; exact Φ.symm_apply_apply q⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen q hqm
    set t : ℝ := min 1 (ε / (2 * (‖q‖ + 1))) with ht
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have hm : (1 + t) • q ∈ ball q ε := by
      rw [mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0.le]
      calc t * ‖q‖ ≤ ε / (2 * (‖q‖ + 1)) * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg q]
    obtain ⟨_, ⟨r, hr, rfl⟩, hrq⟩ := hball hm
    have hlt : 1 < sqNorm ((1 + t) • q) := by
      have : sqNorm ((1 + t) • q) = (1 + t) ^ 2 * sqNorm q := by
        simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
          mul_pow, sq_abs]
        ring
      rw [this, heq]
      nlinarith
    obtain ⟨r', hr', hrr'⟩ := hout ⟨_, hlt, rfl⟩
    have : Φ (Φ.symm (Φ' r)) = Φ ((1 + t) • q) := congrArg Φ hrq
    rw [Diffeomorph.apply_symm_apply, ← hrr'] at this
    exact lt_asymm hr (Φ'.injective this ▸ hr' : 1 < sqNorm r)

end Canon.Alexander

end
