/-
Glueing data for turned starts on a cut manifold.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.PieceOperator
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TurnedPiece

/-!
# Glueing turned starts

The turned configurations of the pieces of a cut manifold, read in the frames of the necks, make
one configuration of the manifold, constant around the middle tori, whose spinor is zero but where
fields glued from the turned fields and from fields with the direction of the ends agree.  Cut-offs
on the manifold with the middle tori removed split into cut-offs of the pieces.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_turnedReference`: the configuration.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_pieceIdentifications`: the identifications.
* `SeibergWitten.TorsionSide.TorusCut.Neck.isSharedCutoff_piece`: the cut-offs of a piece.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter Function Module Manifold Quaternion TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) (h : C.IsMatched d r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))

include h hU in
/-- **The turned configurations glue** to a continuous configuration with real spinor, constant on
an open region around the middle tori, where a field glued from the turned fields has the direction
of `u`; elsewhere it has it where the spinor is not zero. -/
theorem exists_turnedReference [Finite ι]
    (huU : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
    {w : ∀ a, (P a).Field} (hw : ∀ a, IsEndField (d a).isFrame (d a).endField (w a))
    (hwu : ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (w a) z)
    (hwd : ∀ a z, 1 < (d a).exhaustion z →
      direction (d a).isFrame (w a) z = direction (d a).isFrame (d a).endField z)
    (Q : ∀ a, (P a).OutwardField) {X : M.Field}
    (hXp : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z)
    (hXm : ∀ x ∈ C.seamMiddle d, direction N.isFrame X x = direction N.isFrame N.field x) :
    ∃ (ρ : M.carrier → C₇) (O : Set M.carrier), Continuous ρ ∧ IsOpen O ∧ C.seamMiddle d ⊆ O ∧
      O ⊆ C.seamRegion d 1 ∧
      (∀ x ∈ O, ρ x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) ∧
        direction N.isFrame X x = direction N.isFrame u x) ∧
      (∀ a z, ρ (C.pushed d a z) = rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a)
        (fun y => ((d a).turnedConfiguration (Q a) y).1)
        (fun y => ((d a).turnedConfiguration (Q a) y).2) z) ∧
      ∀ x, (ρ x).1 = (((ρ x).1.re : ℝ) : ℍ[ℝ]) ∧
        ((ρ x).1 = 0 ∨ direction N.isFrame X x = direction N.isFrame u x) := by
  choose R hR using
    N.exists_forall_frameRotationForm_eq_zero h hU hw hwu (T := fun _ => 1) hwd
  obtain ⟨O, hO, hmid, hOU, hOT, -⟩ := C.exists_middleRegion (d := d)
    fun a => max (R a) (TorusManifold.PreData.turnDepth (Q a) + 2)
  set Φ : (Σ a, (P a).carrier) → M.carrier := fun q => C.pushed d q.1 q.2
  set ρ : M.carrier → C₇ := Function.extend Φ (fun q => rotatedConfiguration (d q.1).isFrame
    (N.pieceFrame q.1) (w q.1) (fun y => ((d q.1).turnedConfiguration (Q q.1) y).1)
    (fun y => ((d q.1).turnedConfiguration (Q q.1) y).2) q.2)
    fun _ => (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)
  have hρ : ∀ a z, ρ (C.pushed d a z) = rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a)
      (fun y => ((d a).turnedConfiguration (Q a) y).1)
      (fun y => ((d a).turnedConfiguration (Q a) y).2) z := fun a z =>
    (injective_pushed_sigma (C := C) (d := d)).extend_apply _ _ ⟨a, z⟩
  have hXu : ∀ a z, TorusManifold.PreData.turnDepth (Q a) + 1 < (d a).exhaustion z →
      direction N.isFrame X (C.pushed d a z) = direction N.isFrame u (C.pushed d a z) :=
    fun a z hz => by
    rw [hXp, hwu, direction_eq_mulVec (d a).isFrame (N.isFrame_piece a)
        (N.frameMatrix_mul_transpose a z),
      direction_eq_mulVec (d a).isFrame (N.isFrame_piece a) (N.frameMatrix_mul_transpose a z),
      (d a).direction_turnedField (Q a) hz,
      hwd a z (by linarith [le_max_right (Q a).bound 1,
        show TorusManifold.PreData.turnDepth (Q a) = max (Q a).bound 1 from rfl])]
  have hpush : ∀ x, x ∉ C.seamMiddle d → ∃ a z, C.pushed d a z = x := fun x hx => by
    have hm : x ∈ ⋃ a, range (C.pushed d a) := by rwa [IsMatched.iUnion_range_pushed]
    obtain ⟨a, z, hz⟩ := mem_iUnion.1 hm
    exact ⟨a, z, hz⟩
  have hρO : ∀ x ∈ O, ρ x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) ∧
      direction N.isFrame X x = direction N.isFrame u x := fun x hx => by
    by_cases hr : ∃ q, Φ q = x
    · obtain ⟨⟨a, z⟩, rfl⟩ := hr
      have hz := hOT a z hx
      have hzR : R a < (d a).exhaustion z := (le_max_left _ _).trans_lt hz
      have hzT : TorusManifold.PreData.turnDepth (Q a) + 2 < (d a).exhaustion z :=
        (le_max_right _ _).trans_lt hz
      refine ⟨?_, hXu a z (by linarith)⟩
      show ρ (C.pushed d a z) = _
      rw [hρ]
      simp only [rotatedConfiguration, TorusManifold.PreData.turnedConfiguration,
        Real.smoothTransition.one_of_one_le (by linarith :
          1 ≤ (d a).exhaustion z - TorusManifold.PreData.turnDepth (Q a) - 1), mul_one,
        h.strength_eq a, rotQ_coe, hR a z hzR]
      refine Prod.ext rfl (funext fun m => ?_)
      simp
    · refine ⟨Function.extend_apply' _ _ _ hr, ?_⟩
      have hm : x ∈ C.seamMiddle d := by
        by_contra hn
        obtain ⟨a, z, hz⟩ := hpush x hn
        exact hr ⟨⟨a, z⟩, hz⟩
      rw [hXm x hm, huU x (hOU hx)]
  have hend : Continuous fun x : endPiece hU => ρ (x : M.carrier) :=
    N.continuous_pieceConfiguration h hU hw
      (f := fun a => (d a).turnedConfiguration (Q a)) (fun a z _ => hρ a z)
      fun a => (d a).continuous_turnedConfiguration (Q a)
  refine ⟨ρ, O, continuous_iff_continuousAt.2 fun x => ?_, hO, hmid, hOU, hρO, hρ, fun x => ?_⟩
  · by_cases hx : x ∈ C.seamMiddle d
    · exact continuousAt_const.congr (eventually_of_mem (hO.mem_nhds (hmid hx))
        fun y hy => (hρO y hy).1.symm)
    · have hx' : x ∈ endPiece hU := hU.mem_endPiece.2 fun hxU h0 =>
        hx (h.mem_seamMiddle_iff.2 ⟨hxU, h0⟩)
      exact (continuousOn_iff_continuous_domRestrict.2 hend).continuousAt
        ((endPiece hU).isOpen.mem_nhds hx')
  · by_cases hx : x ∈ O
    · obtain ⟨h1, h2⟩ := hρO x hx
      exact ⟨by simp [h1], Or.inr h2⟩
    · obtain ⟨a, z, rfl⟩ := hpush x fun hm => hx (hmid hm)
      rw [hρ]
      simp only [rotatedConfiguration, TorusManifold.PreData.turnedConfiguration, rotQ_coe,
        Quaternion.re_coe, true_and]
      rcases le_or_gt ((d a).exhaustion z) (TorusManifold.PreData.turnDepth (Q a) + 1) with hz | hz
      · left
        simp [Real.smoothTransition.zero_of_nonpos (by linarith :
          (d a).exhaustion z - TorusManifold.PreData.turnDepth (Q a) - 1 ≤ 0)]
      · exact Or.inr (hXu a z hz)

include h in
/-- The pieces are open parts of the manifold with the middle tori removed. -/
theorem exists_pieceIdentifications [∀ a, Nonempty (P a).carrier] :
    ∃ J : ∀ a, OpenPartialHomeomorph (P a).carrier (endPiece hU),
      ∀ a, (∀ z, (J a z : M.carrier) = C.pushed d a z) ∧ (J a).source = univ ∧
        IsFrameIdentification (N.pieceFrame a) (endFrame hU) (J a) := by
  choose J hJ using fun a => N.exists_pieceIdentification h hU a
  exact ⟨J, hJ⟩

/-- Identifications compose. -/
theorem isFrameIdentification_trans {Y Y' Z : Type*} [TopologicalSpace Y] [ChartedSpace E₃ Y]
    [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace E₃ Y'] [IsManifold (𝓡 3) ∞ Y']
    [TopologicalSpace Z] [ChartedSpace E₃ Z] [IsManifold (𝓡 3) ∞ Z]
    {f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {f' : Fin 3 → (x : Y') → TangentSpace (𝓡 3) x}
    {f'' : Fin 3 → (x : Z) → TangentSpace (𝓡 3) x} {j : OpenPartialHomeomorph Y Y'}
    {k : OpenPartialHomeomorph Y' Z} (hj : IsFrameIdentification f f' j)
    (hk : IsFrameIdentification f' f'' k) : IsFrameIdentification f f'' (j ≫ₕ k) where
  contMDiffOn := hk.contMDiffOn.comp' hj.contMDiffOn
  contMDiffOn_symm := (hj.contMDiffOn_symm.comp' hk.contMDiffOn_symm).mono fun y hy => by
    simpa using hy
  mfderiv_eq x hx i := by
    have hx' : x ∈ j.source ∧ j x ∈ k.source := by simpa using hx
    rw [OpenPartialHomeomorph.coe_trans,
      mfderiv_comp_apply x (hk.mdifferentiableAt hx'.2) (hj.mdifferentiableAt hx'.1),
      hj.mfderiv_eq x hx'.1, hk.mfderiv_eq _ hx'.2]
    rfl

include h in
/-- **A cut-off splits into cut-offs of the pieces**: on the pushed piece it is the cut-off and
elsewhere zero. -/
theorem isSharedCutoff_piece {e : Fin 3 → M.Field}
    {j : OpenPartialHomeomorph (endPiece hU) M.carrier} (hj0 : ⇑j = Subtype.val) {δ : ℝ}
    {χ : endPiece hU → ℝ} {χ' : M.carrier → ℝ} (hχ : IsSharedCutoff e j δ χ χ') {a : ι}
    {J : OpenPartialHomeomorph (P a).carrier (endPiece hU)}
    (hJ : ∀ z, (J z : M.carrier) = C.pushed d a z) (hJs : J.source = univ)
    (hJd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J J.source) :
    IsSharedCutoff e (J ≫ₕ j) δ (fun z => χ (J z)) ((range (C.pushed d a)).indicator χ') := by
  set Kc : Set M.carrier := tsupport χ' \ ⋃ a' ≠ a, range (C.pushed d a')
  have hKc : IsClosed Kc := (isClosed_tsupport _).sdiff
    (isOpen_biUnion fun a' _ => (C.isOpenEmbedding_pushed d a').isOpen_range)
  have hKr : Kc ⊆ range (C.pushed d a) := fun y hy => by
    have hyt := hχ.tsupport_subset' hy.1
    have hye : y ∈ endPiece hU := by
      have h1 := (j.symm y).2
      rwa [show ((j.symm y : endPiece hU) : M.carrier) = j (j.symm y) by rw [hj0],
        j.right_inv hyt] at h1
    obtain ⟨a', z, hz⟩ := N.exists_pushed_eq h hU ⟨y, hye⟩
    obtain rfl : a' = a := by
      by_contra hne
      exact hy.2 (mem_iUnion₂.2 ⟨a', hne, z, hz⟩)
    exact ⟨z, hz⟩
  have hsupp : support ((range (C.pushed d a)).indicator χ') ⊆ Kc := fun y hy => by
    rw [Set.support_indicator] at hy
    refine ⟨subset_tsupport _ hy.2, fun hm => ?_⟩
    obtain ⟨a', hne, hy'⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (C.disjoint_range_pushed d hne) hy' hy.1
  have hts : tsupport ((range (C.pushed d a)).indicator χ') ⊆ Kc := closure_minimal hsupp hKc
  have hloc : ∀ y, (range (C.pushed d a)).indicator χ' =ᶠ[𝓝 y] χ' ∨
      (range (C.pushed d a)).indicator χ' =ᶠ[𝓝 y] fun _ => 0 := fun y => by
    by_cases hy : y ∈ range (C.pushed d a)
    · exact Or.inl (eventually_of_mem ((C.isOpenEmbedding_pushed d a).isOpen_range.mem_nhds hy)
        fun z hz => indicator_of_mem hz χ')
    · exact Or.inr (eventually_of_mem (hKc.isOpen_compl.mem_nhds fun hk => hy (hKr hk))
        fun z hz => notMem_support.1 fun hs => hz (hsupp hs))
  have hJc : ContMDiff (𝓡 3) (𝓡 3) ∞ J := contMDiffOn_univ.1 (hJs ▸ hJd)
  refine
    { contMDiff := hχ.contMDiff.comp hJc
      contMDiff' := fun y => ?_
      tsupport_subset := ?_
      tsupport_subset' := fun y hy => ?_
      apply_eq := fun z hz => ?_
      abs_le := fun y => ?_
      nonneg := hχ.nonneg
      abs_frameDeriv_le := fun i y => ?_ }
  · rcases hloc y with he | he
    · exact (hχ.contMDiff' y).congr_of_eventuallyEq he
    · exact contMDiffAt_const.congr_of_eventuallyEq he
  · refine (closure_minimal (fun z hz => ?_)
      ((isClosed_tsupport χ).preimage hJc.continuous)).trans fun z hz => ?_
    · exact subset_tsupport χ (show χ (J z) ≠ 0 from hz)
    · simpa [hJs] using hχ.tsupport_subset hz
  · have hy' := hts hy
    have hyt := hχ.tsupport_subset' hy'.1
    obtain ⟨z, hz⟩ := hKr hy'
    have hJz : j.symm y = J z := Subtype.ext <| by
      rw [show ((j.symm y : endPiece hU) : M.carrier) = j (j.symm y) by rw [hj0],
        j.right_inv hyt, hJ, hz]
    simp only [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
    exact ⟨hyt, hJz ▸ J.map_source (hJs ▸ mem_univ z)⟩
  · have hz' : J z ∈ j.source := by simpa [hJs] using hz
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, ← hχ.apply_eq (J z) hz', hj0, hJ,
      indicator_of_mem (mem_range_self z)]
  · by_cases hy : y ∈ range (C.pushed d a)
    · rw [indicator_of_mem hy]
      exact hχ.abs_le y
    · rw [indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  · unfold frameDeriv
    rcases hloc y with he | he <;> rw [he.mfderiv_eq]
    · exact hχ.abs_frameDeriv_le i y
    · rw [mfderiv_const]
      exact (abs_zero (α := ℝ)).trans_le hχ.nonneg

end SeibergWitten.TorsionSide.TorusCut.Neck

end
