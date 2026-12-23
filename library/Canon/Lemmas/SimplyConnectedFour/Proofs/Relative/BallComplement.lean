/-
The complement of a closed four-ball in a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Even
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.InteriorMove

/-!
# The complement of a closed four-ball

The complement of a closed ball in a four-manifold has the second homology of the manifold, and
every nonempty open set in the interior of a bordism with one end has a positive ball.

## Main results

* `SimplyConnectedFour.bijective_push₂_compl_closedBall`: the second homology.
* `SimplyConnectedFour.exists_isBall_subset`: balls inside open sets.
-/

open Set Function Topology Metric AlgebraicTopology
open BordismB (IsGluing)
open HandleCalculus.Wall
open SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)
/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Pushing outwards along the rays carries the punctured space onto the outside of the unit
ball. -/
theorem nonempty_homeomorph_compl_closedBall :
    Nonempty (↥({0}ᶜ : Set R4) ≃ₜ ↥((closedBall (0 : R4) 1)ᶜ)) := by
  have h0 : ∀ v : ↥({0}ᶜ : Set R4), 0 < ‖(v : R4)‖ := fun v => norm_pos_iff.2 v.2
  have h1 : ∀ w : ↥((closedBall (0 : R4) 1)ᶜ), 1 < ‖(w : R4)‖ := fun w =>
    not_le.1 fun h => w.2 (mem_closedBall_zero_iff.2 h)
  have hn : ∀ v : ↥({0}ᶜ : Set R4), ‖(1 + ‖(v : R4)‖⁻¹) • (v : R4)‖ = ‖(v : R4)‖ + 1 := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      inv_mul_cancel₀ (h0 v).ne']
  have hm : ∀ w : ↥((closedBall (0 : R4) 1)ᶜ),
      ‖(1 - ‖(w : R4)‖⁻¹) • (w : R4)‖ = ‖(w : R4)‖ - 1 := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (h1 w).le)), sub_mul,
      one_mul, inv_mul_cancel₀ (zero_lt_one.trans (h1 w)).ne']
  exact ⟨{
    toFun := fun v => ⟨(1 + ‖(v : R4)‖⁻¹) • (v : R4), fun h => by
      have := mem_closedBall_zero_iff.1 h
      rw [hn] at this
      linarith [h0 v]⟩
    invFun := fun w => ⟨(1 - ‖(w : R4)‖⁻¹) • (w : R4), fun h => by
      have := hm w
      rw [mem_singleton_iff.1 h, norm_zero] at this
      linarith [h1 w]⟩
    left_inv := fun v => Subtype.ext (by
      show (1 - ‖(1 + ‖(v : R4)‖⁻¹) • (v : R4)‖⁻¹) • ((1 + ‖(v : R4)‖⁻¹) • (v : R4)) = v
      have : ‖(v : R4)‖ + 1 ≠ 0 := by positivity
      rw [hn, smul_smul]
      convert one_smul ℝ (v : R4)
      field_simp [(h0 v).ne']
      ring)
    right_inv := fun w => Subtype.ext (by
      show (1 + ‖(1 - ‖(w : R4)‖⁻¹) • (w : R4)‖⁻¹) • ((1 - ‖(w : R4)‖⁻¹) • (w : R4)) = w
      have : ‖(w : R4)‖ - 1 ≠ 0 := (sub_pos.2 (h1 w)).ne'
      rw [hm, smul_smul]
      convert one_smul ℝ (w : R4)
      field_simp [(zero_lt_one.trans (h1 w)).ne']
      ring)
    continuous_toFun := ((continuous_const.add (continuous_subtype_val.norm.inv₀
      fun v => (h0 v).ne')).smul continuous_subtype_val).subtype_mk _
    continuous_invFun := ((continuous_const.sub (continuous_subtype_val.norm.inv₀
      fun w => (zero_lt_one.trans (h1 w)).ne')).smul continuous_subtype_val).subtype_mk _ }⟩

/-- **Removing a closed four-ball does not change second homology.** -/
theorem bijective_push₂_compl_closedBall {X : Type} [TopologicalSpace X] [T2Space X] {i : R4 → X}
    (hi : IsOpenEmbedding i) :
    Bijective (push₂ (⟨Subtype.val, continuous_subtype_val⟩ :
      C(((i '' closedBall 0 1)ᶜ : Set X), X))) := by
  set A : Set X := (i '' closedBall 0 1)ᶜ
  have hA : IsOpen A :=
    ((isCompact_closedBall 0 1).image hi.continuous).isClosed.isOpen_compl
  have hU : A ∪ range i = univ := eq_univ_of_forall fun x =>
    (em (x ∈ i '' closedBall 0 1)).symm.imp id fun h => image_subset_range _ _ h
  obtain ⟨e'⟩ := nonempty_homeomorph_compl_closedBall
  have hf : IsEmbedding (fun v : ↥({0}ᶜ : Set R4) => i (e' v)) :=
    hi.isEmbedding.comp (IsEmbedding.subtypeVal.comp e'.isEmbedding)
  have hQ : range (fun v : ↥({0}ᶜ : Set R4) => i (e' v)) = A ∩ range i := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨fun ⟨w, hw, he⟩ => (e' v).2 (hi.injective he ▸ hw), mem_range_self _⟩
    · rintro ⟨hx, v, rfl⟩
      exact ⟨e'.symm ⟨v, fun hv => hx ⟨v, hv, rfl⟩⟩, by simp⟩
  have := subsingleton_homology_of_punctured hf hQ (k := 1) (by norm_num) (by norm_num)
  have := subsingleton_homology_of_punctured hf hQ (k := 2) (by norm_num) (by norm_num)
  have : ContractibleSpace (range i) := hi.isEmbedding.toHomeomorph.symm.contractibleSpace
  have := subsingleton_singularHomology_of_contractibleSpace Zc (show (2 : ℕ) ≠ 0 by norm_num)
    (range i)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have h : IsCoverSquare (A ∩ range i) A (range i) univ := ⟨hA, hi.isOpen_range, rfl, hU⟩
    obtain ⟨w, hw, -⟩ := (h.incl_eq_incl_iff Zc 2 u 0).1 <| by
      rw [map_zero]
      apply (univHomologyEquiv Zc 2).injective
      rw [HandleCalculus.Wall.univHomologyEquiv_incl, map_zero, hu]
    rw [← hw, Subsingleton.elim w 0, map_zero]
  · intro z
    obtain ⟨u, v, rfl⟩ := exists_add_of_cover hA hi.isOpen_range hU z
    exact ⟨u, by rw [Subsingleton.elim v 0, map_zero, add_zero]⟩

variable {L : BordismB.ClosedOrientedManifold 3}
  {W : BordismB (BordismB.ClosedOrientedManifold.empty 3) L}
  {Y : BordismB L (BordismB.ClosedOrientedManifold.empty 3)} {Z : ClosedFour}
  {j₁ : W.carrier → Z.carrier} {j₂ : Y.carrier → Z.carrier}

/-- **A ball in an open set** of the interior of a piece. -/
theorem exists_isBall_subset (h : IsGluing W Y Z j₁ j₂) {O : Set W.carrier} (hO : IsOpen O)
    (hne : O.Nonempty) (hOi : O ⊆ (𝓡∂ 4).interior W.carrier) :
    ∃ i : R4 → W.carrier, W.IsBall i ∧ range i ⊆ O := by
  have hj : IsEmbedding j₁ := (h.continuous_left.isClosedEmbedding h.injective_left).isEmbedding
  obtain ⟨S, hS, hSO⟩ := hj.eq_induced ▸ hO
  have e : j₁ '' O = S ∩ j₁ '' (𝓡∂ 4).interior W.carrier := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hSO.symm ▸ hw : w ∈ j₁ ⁻¹' S), w, hOi hw, rfl⟩
    · rintro ⟨hz, w, -, rfl⟩
      exact ⟨w, hSO ▸ (show w ∈ j₁ ⁻¹' S from hz), rfl⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨b, hb, hbi, hbp, -, hbO⟩ := exists_positiveBall_subset
    (show IsOpen (j₁ '' O) from e ▸ hS.inter (isOpen_image_interior h)) ⟨w, hw, rfl⟩
  choose i hi hib using fun v => hbO (mem_range_self v)
  have hnot := fun v => notMem_outSeam_of_isInteriorPoint (hOi (hi v))
  have hcomp : j₁ ∘ i = b := funext hib
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left h.injective_left
      (h.isLocalDiffeomorphAt_left _ (hnot v)) (hcomp ▸ hb v)
  refine ⟨i, ⟨hloc, fun v v' e => hbi (by rw [← hib, ← hib, e]), fun v => ?_⟩,
    range_subset_iff.2 hi⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (h.preservesAt_left _ (hnot v))
    (hcomp ▸ hbp v) ((h.isLocalDiffeomorphAt_left _ (hnot v)).mdifferentiableAt (by simp))
    ((hloc v).mdifferentiableAt (by simp))

end SimplyConnectedFour

end
