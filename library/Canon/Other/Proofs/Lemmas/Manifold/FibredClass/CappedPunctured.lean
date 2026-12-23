import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped

/-!
# The capped surface without the centres of its caps

Where the cap weights have sum less than one the caps retract radially onto their rims, so this
part of the capped surface is homotopy equivalent to the surface. It is not compact when there is
a cap.

## Main results

* `Canon.CircleBoundary.nonempty_homotopyEquiv_puncturedSet`
* `Canon.CircleBoundary.noncompactSpace_puncturedSet`
-/

noncomputable section

open Set Topology Metric Function
open scoped BoundedContinuousFunction unitInterval

namespace Canon.CircleBoundary

variable {S κ : Type*} [TopologicalSpace S] (B : CircleBoundary S κ) [Fintype κ]

/-- The capped surface without the centres of the caps. -/
def puncturedSet : Set B.cappedSet := {p | ∑ i, p.1.2 i < 1}

theorem isOpen_puncturedSet : IsOpen B.puncturedSet :=
  isOpen_lt (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)) continuous_const

/-- The sum of the cap weights of a point. -/
theorem sum_capPoint (i : κ) (d : ℂ) : ∑ j, (B.capPoint i d).2 j = 1 - ‖d‖ := by
  classical
  simp [capPoint, Finset.sum_pi_single']

variable [CompactSpace S]

omit [CompactSpace S] in
theorem inclusion_mem_puncturedSet (x : S) : B.inclusion x ∈ B.puncturedSet := by
  simp [puncturedSet, inclusion, surfacePoint]

/-- The point of the surface under a point that is not a centre, read in the ambient space. -/
theorem exists_embed_eq (p : B.puncturedSet) :
    ∃ x, B.embed x = (1 - ∑ j, p.1.1.2 j)⁻¹ • p.1.1.1 := by
  rcases B.exists_inclusion_or_cap p.1 with ⟨x, hx⟩ | ⟨i, d, hd⟩
  · exact ⟨x, by simp [← hx, inclusion, surfacePoint]⟩
  · refine ⟨B.circle i (circleDir d), ?_⟩
    have hp : p.1.1 = B.capPoint i d := by rw [← hd]; rfl
    have hlt : 1 - ‖(d : ℂ)‖ < 1 := by
      rw [← B.sum_capPoint i d, ← hp]
      exact p.2
    rw [hp, B.sum_capPoint, sub_sub_cancel, capPoint,
      inv_smul_smul₀ (show ‖(d : ℂ)‖ ≠ 0 by linarith)]

/-- Radial motion of a point towards the surface. -/
def radialPush (q : I × B.puncturedSet) : (ℕ →ᵇ ℝ) × (κ → ℝ) :=
  (((1 - (1 - (q.1 : ℝ)) * ∑ j, q.2.1.1.2 j) * (1 - ∑ j, q.2.1.1.2 j)⁻¹) • q.2.1.1.1,
    (1 - (q.1 : ℝ)) • q.2.1.1.2)

theorem radialPush_mem (q : I × B.puncturedSet) :
    B.radialPush q ∈ B.cappedSet ∧ ∑ j, (B.radialPush q).2 j < 1 := by
  classical
  obtain ⟨t, p⟩ := q
  have ht := t.2
  rcases B.exists_inclusion_or_cap p.1 with ⟨x, hx⟩ | ⟨i, d, hd⟩
  · have : B.radialPush (t, p) = B.surfacePoint x := by
      simp [radialPush, ← hx, inclusion, surfacePoint]
    rw [this]
    exact ⟨Or.inl ⟨x, rfl⟩, by simp [surfacePoint]⟩
  · have hp : p.1.1 = B.capPoint i d := by rw [← hd]; rfl
    have hd1 : ‖(d : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
    have hd0 : 0 < ‖(d : ℂ)‖ := by
      have h : ∑ j, p.1.1.2 j < 1 := p.2
      rw [hp, B.sum_capPoint] at h
      linarith
    set ρ := 1 - (1 - (t : ℝ)) * (1 - ‖(d : ℂ)‖) with hρ
    have hρ0 : 0 < ρ := by nlinarith [ht.1, ht.2]
    have hρ1 : ρ ≤ 1 := by nlinarith [ht.1, ht.2]
    have hn : ‖(ρ : ℂ) * circleDir d‖ = ρ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    have e1 : B.radialPush (t, p) = ((ρ * ‖(d : ℂ)‖⁻¹) • (B.capPoint i d).1,
        (1 - (t : ℝ)) • (B.capPoint i d).2) := by
      simp only [radialPush, hp]
      rw [B.sum_capPoint, sub_sub_cancel]
    have key : B.radialPush (t, p) = B.capPoint i ((ρ : ℂ) * circleDir d) := by
      rw [e1]
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · simp only [capPoint, smul_smul, hn, circleDir_mul hρ0]
        rw [mul_assoc, inv_mul_cancel₀ hd0.ne', mul_one]
      · rcases eq_or_ne j i with rfl | hji
        · simp only [capPoint, hn, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
          rw [hρ]
          ring
        · simp [capPoint, Pi.single_eq_of_ne hji]
    rw [key, B.sum_capPoint, hn]
    exact ⟨Or.inr (mem_iUnion.2 ⟨i, _, mem_closedBall_zero_iff.2 (hn.le.trans hρ1), rfl⟩),
      by linarith⟩

omit [CompactSpace S] in
theorem continuous_radialPush : Continuous B.radialPush := by
  have hs : Continuous fun q : I × B.puncturedSet ↦ ∑ j, q.2.1.1.2 j :=
    continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp
      (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))
  have ht : Continuous fun q : I × B.puncturedSet ↦ 1 - (q.1 : ℝ) := by fun_prop
  have hv : Continuous fun q : I × B.puncturedSet ↦ q.2.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  exact (((continuous_const.sub (ht.mul hs)).mul ((continuous_const.sub hs).inv₀
    fun q ↦ (sub_pos.2 q.2.2).ne')).smul (continuous_fst.comp hv)).prodMk
      (ht.smul (continuous_snd.comp hv))

/-- The surface is homotopy equivalent to the capped surface without the centres of the caps. -/
theorem nonempty_homotopyEquiv_puncturedSet :
    Nonempty (ContinuousMap.HomotopyEquiv S B.puncturedSet) := by
  choose r hr using B.exists_embed_eq
  have hrc : Continuous r := by
    refine B.isEmbedding_embed.continuous_iff.2 ?_
    have hv : Continuous fun p : B.puncturedSet ↦ p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hs : Continuous fun p : B.puncturedSet ↦ ∑ j, p.1.1.2 j :=
      continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp (continuous_snd.comp hv)
    rw [show B.embed ∘ r = _ from funext hr]
    exact ((continuous_const.sub hs).inv₀ fun p ↦ (sub_pos.2 p.2).ne').smul
      (continuous_fst.comp hv)
  let ι : C(S, B.puncturedSet) :=
    ⟨fun x ↦ ⟨B.inclusion x, B.inclusion_mem_puncturedSet x⟩,
      B.inclusion.continuous.subtype_mk B.inclusion_mem_puncturedSet⟩
  let r' : C(B.puncturedSet, S) := ⟨r, hrc⟩
  refine ⟨⟨ι, r', ?_, ⟨(?_ : ContinuousMap.Homotopy (ContinuousMap.id B.puncturedSet)
    (ι.comp r')).symm⟩⟩⟩
  · rw [show r'.comp ι = ContinuousMap.id S from ContinuousMap.ext fun x ↦
      B.isEmbedding_embed.injective (by simp [r', hr, ι, inclusion, surfacePoint])]
  · exact
      { toFun := fun q ↦ ⟨⟨B.radialPush q, (B.radialPush_mem q).1⟩, (B.radialPush_mem q).2⟩
        continuous_toFun := ((B.continuous_radialPush).subtype_mk _).subtype_mk _
        map_zero_left := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext
          (by simp [radialPush,
            mul_inv_cancel₀ (show (1 : ℝ) - ∑ j, p.1.1.2 j ≠ 0 from (sub_pos.2 p.2).ne')])
          (by simp [radialPush])))
        map_one_left := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext
          (by simp [radialPush, ι, r', inclusion, surfacePoint, hr])
          (by simp [radialPush, ι, inclusion, surfacePoint]))) }

/-- With a cap the capped surface without its centres is not compact. -/
theorem noncompactSpace_puncturedSet [ConnectedSpace S] [Nonempty κ] :
    NoncompactSpace B.puncturedSet := by
  refine not_compactSpace_iff.1 fun hc ↦ ?_
  have := B.connectedSpace_cappedSet
  have hclosed : IsClosed B.puncturedSet := (isCompact_iff_compactSpace.2 hc).isClosed
  rcases isClopen_iff.1 ⟨hclosed, B.isOpen_puncturedSet⟩ with h | h
  · obtain ⟨x⟩ := (inferInstance : Nonempty S)
    exact h.le (B.inclusion_mem_puncturedSet x)
  · obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    have := h.ge (mem_univ (B.cap i ⟨0, mem_closedBall_self zero_le_one⟩))
    simp [puncturedSet, cap, B.sum_capPoint] at this

end Canon.CircleBoundary

end
