/-
The reference configuration of a cut manifold, from those of the pieces.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothJets
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Identification
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Level

/-!
# The reference configuration of a cut manifold

In the frame of a piece given by necks the reference configuration of the datum is rotated.  Where
the piece enters the collar of the seams it has the constant spinor `2 √r` and no gauge field, and
the perturbation has the components of `r` times the direction.  So the rotated references glue to
a smooth configuration of the manifold which is that constant on the collar.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.Neck.pieceReference`: the rotated reference.
* `SeibergWitten.TorsionSide.TorusCut.Neck.pieceForm`: the components of the perturbation.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.pieceReference_eq_and_pieceForm_eq`: their values in
  the collar.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_reference`: the configuration of the manifold.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter Function Module Manifold Quaternion

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- The reference configuration of a piece in its frame of the necks. -/
def pieceReference (a : ι) : (P a).carrier → ℍ[ℝ] × (Fin 3 → ℝ) :=
  rotatedConfiguration (d a).isFrame (N.pieceFrame a) (d a).endField
    (fun z => ((d a).reference z).1) fun z => ((d a).reference z).2

/-- The components of the perturbation of a piece in its frame of the necks. -/
def pieceForm (a : ι) (z : (P a).carrier) (k : Fin 3) : ℝ :=
  (d a).form (d a).endField z ![N.pieceFrame a (k + 1) z, N.pieceFrame a (k + 2) z]

theorem contMDiff_pieceReference (a : ι) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (N.pieceReference a) := fun z =>
  contMDiffAt_rotatedConfiguration (d a).isFrame (N.isFrame_piece a) (d a).isEndField.contMDiff
    (d a).isEndField.ne_zero (w := (d a).reference) ((d a).contMDiff_reference z)

theorem contMDiff_pieceForm (a : ι) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.pieceForm a) :=
  contMDiff_pi_space.2 fun k => IsSmoothForm.contMDiff_apply_vectorFields
    ((d a).isSmoothForm_form _) (contMDiff_totalSpace_of_isLocalFrameOn (N.isFrame_piece a) (k + 1))
    (contMDiff_totalSpace_of_isLocalFrameOn (N.isFrame_piece a) (k + 2))

omit N in
/-- A piece enters the collar by the outer parts of its ends. -/
theorem exhaustion_pos_of_pushed_mem (h : C.IsMatched d r) (a : ι) {z : (P a).carrier}
    (hz : C.pushed d a z ∈ C.seamRegion d 1) : 0 < (d a).exhaustion z := by
  obtain ⟨i, u, hu, rfl⟩ := (h.pushed_mem_seamRegion_iff a z).1 hz
  have hu2 : 0 < u 2 := pos_of_lt_seamPush (by linarith)
  rw [(d a).exhaustion_endMap _ hu2]
  exact hu2

/-- **In the collar** the rotated reference is the constant solution and the components of the
perturbation are `r` times the direction. -/
theorem pieceReference_eq_and_pieceForm_eq (h : C.IsMatched d r) (a : ι) {z : (P a).carrier}
    (hz : C.pushed d a z ∈ C.seamRegion d 1) :
    N.pieceReference a z = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) ∧
      N.pieceForm a z = r • direction N.isFrame N.field (C.pushed d a z) := by
  have he' := N.isFrame_piece a
  have hu := (d a).isEndField.contMDiff
  have hu0 := (d a).isEndField.ne_zero
  have hpos : ∀ y ∈ C.pushed d a ⁻¹' C.seamRegion d 1, 0 < (d a).exhaustion y :=
    fun y hy => exhaustion_pos_of_pushed_mem h a hy
  have hR1 : ∀ y ∈ C.pushed d a ⁻¹' C.seamRegion d 1,
      (N.pieceReference a y).1 = ((2 * Real.sqrt r : ℝ) : ℍ[ℝ]) := fun y hy => by
    show rotQ _ ((d a).reference y).1 = _
    rw [(d a).reference_spinor y (hpos y hy), h.strength_eq a]
    ext <;> simp [rotQ, imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have heq : ∀ y ∈ C.pushed d a ⁻¹' C.seamRegion d 1, seibergWittenAt he' (d a).endField
      ((d a).form (d a).endField) y (N.pieceReference a y,
        fun i => frameDeriv (N.pieceFrame a) i (N.pieceReference a) y) = 0 := fun y hy => by
    have hj : (N.pieceReference a y, fun i => frameDeriv (N.pieceFrame a) i (N.pieceReference a) y) =
        rotatedJet (d a).isFrame (N.pieceFrame a) (d a).endField y
          ((d a).reference y, fun k => frameDeriv (d a).frame k (d a).reference y) :=
      Prod.ext rfl (funext fun i => frameDeriv_rotatedConfiguration (d a).isFrame he'
        (N.frameMatrix_mul_transpose a) hu hu0 (w := (d a).reference)
        ((d a).contMDiff_reference y) i)
    rw [hj, seibergWittenAt_rotatedJet (d a).isFrame he' (N.frameMatrix_mul_transpose a)
      (N.det_frameMatrix a) hu hu0, (d a).reference_equation y (hpos y hy)]
    refine Prod.ext (rotQ_zero _) (funext fun i => ?_)
    simp
  obtain ⟨h2, hf⟩ := (N.isTurningRegion_piece h a).eq_mul_direction_of_constant
    (SeibergWitten.contMDiff_direction he' _ hu hu0) (fun y => by
      rw [← Fin.sum_univ_three fun i => direction he' _ y i ^ 2]
      exact sum_sq_direction he' _ (hu0 y))
    ((d a).strength_pos.trans_eq (h.strength_eq a)) (N.contMDiff_pieceReference a) hR1 heq
    (x := z) hz
  refine ⟨Prod.ext (hR1 z hz) h2, funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, N.direction_pushed a z]
  exact hf k

/-- **The reference configuration** of the manifold. -/
theorem exists_reference (h : C.IsMatched d r) :
    ∃ R : M.carrier → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ R ∧
      (∀ x ∈ C.seamRegion d 1, R x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)) ∧
      ∀ a z, R (C.pushed d a z) = N.pieceReference a z := by
  classical
  let R : M.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun x =>
    if hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = x then
      N.pieceReference hx.choose.1 hx.choose.2
    else (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)
  have hRp : ∀ a z, R (C.pushed d a z) = N.pieceReference a z := fun a z => by
    have hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z := ⟨⟨a, z⟩, rfl⟩
    simp only [R, dif_pos hx]
    have key : ∀ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z →
        N.pieceReference q.1 q.2 = N.pieceReference a z := by
      rintro ⟨a', z'⟩ e
      obtain rfl : a' = a := by
        by_contra hne
        exact disjoint_left.1 (C.disjoint_range_pushed d hne) ⟨z', e⟩ ⟨z, rfl⟩
      rw [(C.isOpenEmbedding_pushed d a').injective e]
    exact key _ hx.choose_spec
  have hRU : ∀ x ∈ C.seamRegion d 1, R x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) := fun x hxU => by
    by_cases hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = x
    · obtain ⟨⟨a, z⟩, rfl⟩ := hx
      rw [hRp, (N.pieceReference_eq_and_pieceForm_eq h a hxU).1]
    · simp only [R, dif_neg hx]
  refine ⟨R, fun x => ?_, hRU, hRp⟩
  by_cases hx : x ∈ C.seamRegion d 1
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem ((IsMatched.isOpen_seamRegion 1).mem_nhds hx) hRU)
  · obtain ⟨a, z, rfl⟩ := exists_pushed_eq_of_notMem hx
    refine ((C.isLocalDiffeomorph_pushed d a z).contMDiffAt_comp_iff).1 ?_
    rw [show R ∘ C.pushed d a = N.pieceReference a from funext (hRp a)]
    exact N.contMDiff_pieceReference a z

end SeibergWitten.TorsionSide.TorusCut.Neck

end
