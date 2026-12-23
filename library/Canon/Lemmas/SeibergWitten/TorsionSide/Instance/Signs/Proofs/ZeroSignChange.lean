/-
A change of the outward field in the signs of zeros.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.CapOverlap
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.CoreField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.PieceChange
import Canon.Lemmas.SeibergWitten.TurnDefect.DefectPath

/-!
# Signs of zeros against two outward fields

Two signs of one zero differ as the signs of the two fields in a closing do.  Below a height the
piece is a part of the closing, the turned fields differ only there, and the operators between
their defects have a gap on both sides, so excision gives the two flows one parity.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.pieceSign_mul_pieceSign`: for configurations.
* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign_mul_zeroSign`: for zeros.
* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign_eq_fieldSign_mul_zeroSign`: the change.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal RealInnerProductSpace Matrix
open Set Filter Quaternion Manifold MeasureTheory Module AffineMap TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- Outward fields agree beyond their bounds. -/
private theorem outwardField_eq_of_bound_le (d : P.PreData b) (Q Q' : P.OutwardField)
    {x : P.carrier} (h0 : 0 < d.exhaustion x) (h : Q.bound ≤ d.exhaustion x)
    (h' : Q'.bound ≤ d.exhaustion x) : Q.toFun x = Q'.toFun x := by
  obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 h0
  rw [d.exhaustion_torusEnd i p hp] at h h'
  rw [Q.apply_torusEnd i p h, Q'.apply_torusEnd i p h']

/-- A structure of the ends continues, beyond a height, to an outward field. -/
private theorem exists_extendField (d : P.PreData b) (Q : P.OutwardField) {D : ℝ}
    (hD : PreData.turnDepth Q ≤ D) {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x →
      direction d.isFrame u x = direction d.isFrame d.endField x) :
    ∃ U : P.OutwardField, U.bound = D + 4 ∧ ∀ x, d.exhaustion x ≤ D + 3 → U.toFun x = u x := by
  have hD1 : 1 ≤ D := (le_max_right _ _).trans hD
  set c : P.carrier → ℝ := fun x => Real.smoothTransition (d.exhaustion x - (D + 3)) with hc
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff
      d.contMDiff_exhaustion
  refine ⟨{
    toFun := fun x => (1 - c x) • u x + c x • Q.toFun x
    contMDiff := ((contMDiff_const.sub hcs).smul_section hu.contMDiff).add_section
      (hcs.smul_section Q.contMDiff)
    ne_zero := fun x hx => ?_
    bound := D + 4
    apply_torusEnd := fun i p hp => ?_ }, rfl, fun x hx => ?_⟩
  · rcases le_or_gt (d.exhaustion x) (D + 3) with h | h
    · simp [hc, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)] at hx
      exact hu.ne_zero x hx
    · have h2 := congrArg (d.isFrame.coeff 2 x) hx
      simp only [map_add, map_smul, d.coeff_two_outwardField Q (by linarith),
        d.coeff_two_eq_zero (by linarith) (hu.ne_zero x) (hdu x (by linarith)), map_zero,
        smul_eq_mul, mul_one, mul_zero, zero_add] at h2
      exact hu.ne_zero x (by simpa [h2] using hx)
  · have hb : Q.bound ≤ D := (le_max_left _ _).trans hD
    have h1 : c (P.torusEnd i p) = 1 := by
      simp [hc, d.exhaustion_torusEnd i p (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ p.2 - (D + 3))]
    simp [h1, Q.apply_torusEnd i p (by linarith)]
  · simp [hc, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]

/-- A cut-off which is one below a height and lives below the next. -/
private theorem exists_heightCutoff (d : P.PreData b) {D : ℝ} {S : Opens P.carrier}
    (hS : (S : Set P.carrier) = {x | d.exhaustion x < D + 3}) :
    ∃ s : S → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s ∧ HasCompactSupport s ∧ (∀ x, |s x| ≤ 1) ∧
      (∀ x : S, d.exhaustion x ≤ D + 1 → s x = 1) ∧
      ∀ x ∈ tsupport s, d.exhaustion x ≤ D + 2 := by
  set s : S → ℝ := fun x => 1 - Real.smoothTransition (d.exhaustion x - (D + 1)) with hs
  have hsupp : tsupport s ⊆ {x : S | d.exhaustion x ≤ D + 2} := by
    refine closure_minimal (fun x hx => show d.exhaustion x ≤ D + 2 from not_lt.1 fun h => hx ?_)
      (isClosed_le (d.contMDiff_exhaustion.continuous.comp continuous_subtype_val)
        continuous_const)
    show s x = 0
    simp [hs, Real.smoothTransition.one_of_one_le
      (by linarith : 1 ≤ d.exhaustion (x : P.carrier) - (D + 1))]
  refine ⟨s, contMDiff_const.sub
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff
      (d.contMDiff_exhaustion.comp contMDiff_subtype_val)),
    ((S.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' (d.isCompact_le (D + 2))
      fun x hx => ⟨⟨x, ?_⟩, rfl⟩).of_isClosed_subset (isClosed_tsupport s) hsupp), fun x => ?_,
    fun x hx => by simp [hs, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)],
    fun x hx => hsupp hx⟩
  · show x ∈ (S : Set P.carrier)
    rw [hS]
    show d.exhaustion x < D + 3
    have : d.exhaustion x ≤ D + 2 := hx
    linarith
  · rw [abs_le]
    constructor <;>
      linarith [Real.smoothTransition.nonneg (d.exhaustion (x : P.carrier) - (D + 1)),
        Real.smoothTransition.le_one (d.exhaustion (x : P.carrier) - (D + 1))]

namespace PreData

variable (d : P.PreData b) {u : P.Field} {f : P.carrier → C₇}

/-- The product of two signs in a closing, from the two completed turned fields. -/
private theorem fieldSign_mul_fieldSign (κ : P.Closing) (Y Y' : P.OutwardField) :
    κ.fieldSign Y * κ.fieldSign Y' =
      κ.space.closedParity (κ.capField Y) * κ.space.closedParity (κ.capField Y') := by
  rw [Closing.fieldSign, Closing.fieldSign, mul_mul_mul_comm, Int.units_mul_self, one_mul]

/-- The completed turned fields agree from the height `D + 1` on. -/
private theorem coreFields_eq (Q Q' Y Y' : P.OutwardField) {D : ℝ} (hQD : turnDepth Q ≤ D)
    (hQD' : turnDepth Q' ≤ D) {x : P.carrier}
    (hY : Y.toFun x = Real.smoothTransition (d.exhaustion x - (D + 3)) • Q.toFun x +
      (1 - Real.smoothTransition (d.exhaustion x - (D + 3))) • d.endField x)
    (hY' : Y'.toFun x = Real.smoothTransition (d.exhaustion x - (D + 3)) • Q'.toFun x +
      (1 - Real.smoothTransition (d.exhaustion x - (D + 3))) • d.endField x) :
    Y.toFun x = Y'.toFun x := by
  rw [hY, hY']
  rcases le_or_gt (d.exhaustion x) (D + 3) with h | h
  · simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  · rw [outwardField_eq_of_bound_le d Q Q' (by linarith [turnDepth_pos Q])
      (((le_max_left _ _).trans hQD).trans (by linarith))
      (((le_max_left _ _).trans hQD').trans (by linarith))]

/-- The change in a closing, for a piece with points. -/
private theorem pieceSign_mul_pieceSign_of_nonempty [Nonempty P.carrier] (Q Q' : P.OutwardField)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (κ : P.Closing) :
    d.pieceSign Q u f * d.pieceSign Q' u f = κ.fieldSign Q * κ.fieldSign Q' := by
  set D := max (turnDepth Q) (turnDepth Q') with hDdef
  have hQD : turnDepth Q ≤ D := le_max_left _ _
  have hQD' : turnDepth Q' ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := (turnDepth_pos Q).le.trans hQD
  obtain ⟨Y, hYb, hYin, hYout, hYs⟩ := d.exists_coreField Q hQD
  obtain ⟨Y', hYb', hYin', hYout', hYs'⟩ := d.exists_coreField Q' hQD'
  obtain ⟨U, hUb, hUin⟩ := exists_extendField d Q hQD hu hdu
  obtain ⟨S, f', e', hfS, hf', he', j, j', hpos, hS, -, hSσ, hj, -, hj', h, -, hdirj⟩ :=
    κ.exists_capOverlap d hD0
  have hmem : ∀ x : P.carrier, x ∈ S ↔ d.exhaustion x < D + 3 := fun x => Set.ext_iff.1 hS x
  have hdirS : ∀ (X : P.Field) (Z : P.OutwardField), Z.bound = D + 4 →
      (∀ x, d.exhaustion x ≤ D + 3 → Z.toFun x = X x) → ∀ x : S,
      direction d.isFrame X (j x) =
        frameMatrix hf' (opensFrame S d.frame) x *ᵥ direction he' (κ.capField Z) (j' x) :=
    fun X Z hb hin => hdirj X (κ.capField Z) fun x hx => by
      have hlt := (hmem x).1 hx
      rw [κ.capField_eq_mfderiv_of_exhaustion_le d (by linarith) (by linarith), hin x hlt.le]
  have := κ.space.compactSpace_of_numEnds_eq_zero κ.numEnds_eq
  have hsm : ∀ Z : P.OutwardField,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x =>
          (⟨x, κ.capField Z x⟩ : TangentBundle (𝓡 3) κ.space.carrier)) ∧
        ∀ x, κ.capField Z x ≠ 0 :=
    fun Z => ⟨κ.contMDiff_capField Z, κ.capField_ne_zero Z⟩
  have hcq := fun Z : P.OutwardField =>
    contMDiff_direction he' (κ.capField Z) (hsm Z).1 (hsm Z).2
  have hcq1 : ∀ (Z : P.OutwardField) x,
      direction he' (κ.capField Z) x ⬝ᵥ direction he' (κ.capField Z) x = 1 :=
    fun Z x => dotProduct_direction_self he' _ (κ.capField_ne_zero Z x)
  have hq := d.contMDiff_direction_turnedField
  have hq1 : ∀ (Z : P.OutwardField) x, direction d.isFrame (d.turnedField Z) x ⬝ᵥ
      direction d.isFrame (d.turnedField Z) x = 1 :=
    fun Z x => dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Z x)
  obtain ⟨A₁, C₁, g, hg, hA₁, hC₁, hgap₁, hJ₁, hJ₁', hprod⟩ :=
    d.exists_pieceSign_mul_pieceSign_halved Q Q' (R := D + 2) (by linarith) (by linarith)
      hu hdu hfc hf
  -- the closing
  obtain ⟨A₂, C₂, hA₂, hC₂, hcr, hpar, hJ₂, hJ₂'⟩ := exists_defectPath finrank_euclideanSpace_fin
    he' (hsm U) (hcq Y) (hcq1 Y) (hcq Y') (hcq1 Y')
  -- where the fields differ
  obtain ⟨s, hs, hsc, hs1, hsone, hssupp⟩ := exists_heightCutoff d hS
  have hoff : ∀ y, direction d.isFrame (d.turnedField Q) y ≠
      direction d.isFrame (d.turnedField Q') y → y ∈ j '' {x | s x = 1} := fun y hy => by
    have hle : d.exhaustion y ≤ D + 1 := not_lt.1 fun hlt => hy (by
      rw [d.direction_turnedField Q (by linarith), d.direction_turnedField Q' (by linarith)])
    exact ⟨⟨y, (hmem y).2 (by linarith)⟩, hsone _ hle, by rw [hj]⟩
  have hYY : ∀ x, D + 1 ≤ d.exhaustion x → Y.toFun x = Y'.toFun x := fun x hx =>
    d.coreFields_eq Q Q' Y Y' hQD hQD' (hYout x hx) (hYout' x hx)
  have hoff' : ∀ z, direction he' (κ.capField Y) z ≠ direction he' (κ.capField Y') z →
      z ∈ j' '' {x | s x = 1} := fun z hz => by
    by_contra hn
    refine hz ?_
    have hzero : z ∉ κ.incl '' {x | d.exhaustion x ≤ D + 1} := by
      rintro ⟨x, hx, rfl⟩
      exact hn ⟨⟨x, (hmem x).2 (by linarith [show d.exhaustion x ≤ D + 1 from hx])⟩,
        hsone _ hx, by rw [hj']; rfl⟩
    simp only [direction, κ.capField_eq_of_exhaustion d (hYb.trans hYb'.symm) hYY hzero]
  have := completeSpace_frameSobolevJets (V := V₈) d.isFrame
  have := completeSpace_frameSobolevJets (V := V₈) he'
  have hex := h.negOnePow_segmentFlow_eq_of_defects hfS d.isFrame he' ⟨hu.contMDiff, hu.ne_zero⟩
    (hsm U) (hdirS u U hUb hUin) (hq Q) (hq Q') (hcq Y) (hcq Y') (hq1 Q) (hcq1 Y) (hcq1 Y')
    (hdirS _ Y hYb hYin) (hdirS _ Y' hYb' hYin') hs hsc hs1 hoff hoff'
    (ρ := d.delayedConfiguration (D + 2)) (ρ' := fun _ => 0)
    (fun x hx => ⟨by rw [hj]; exact d.delayedConfiguration_eq_zero (hssupp x hx), rfl⟩)
    hA₁ hC₁ hA₂ hC₂ hg hgap₁ (fun t _ => (hcr t).gapResolvent g) hJ₁ hJ₁' hJ₂ hJ₂'
  rw [hprod, hex, hpar, ← hYs κ, ← hYs' κ, fieldSign_mul_fieldSign,
    closedParity_eq_turnParity he' hpos (hsm U) (hsm Y).1 (hsm Y).2,
    closedParity_eq_turnParity he' hpos (hsm U) (hsm Y').1 (hsm Y').2]

/-- **Two signs of a configuration** differ as the signs of the fields in a closing. -/
theorem pieceSign_mul_pieceSign (Q Q' : P.OutwardField)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (κ : P.Closing) :
    d.pieceSign Q u f * d.pieceSign Q' u f = κ.fieldSign Q * κ.fieldSign Q' := by
  rcases isEmpty_or_nonempty P.carrier with hP | hP
  · have : IsEmpty (Fin P.numEnds) := ⟨fun i => hP.false (P.torusEnd i (((1, 1) : Torus), 0))⟩
    have h1 : κ.capField Q = κ.capField Q' := funext fun x => by
      simp [Closing.capField, Subsingleton.elim Q.toFun Q'.toFun]
    have h2 : d.pieceSign Q u f = d.pieceSign Q' u f := by
      simp only [pieceSign, Subsingleton.elim (d.turnedField Q) (d.turnedField Q'),
        Subsingleton.elim (d.turnedConfiguration Q) (d.turnedConfiguration Q')]
    rw [h2, Closing.fieldSign, Closing.fieldSign, h1, Int.units_mul_self, Int.units_mul_self]
  · exact d.pieceSign_mul_pieceSign_of_nonempty Q Q' hu hdu hfc hf κ

end PreData

namespace Data

variable (d : P.Data b) (Q Q' : P.OutwardField) (z : d.Zero)

/-- **Two signs of a zero** differ as the signs of the fields in a closing. -/
theorem zeroSign_mul_zeroSign (κ : P.Closing) :
    d.zeroSign Q z * d.zeroSign Q' z = ((κ.fieldSign Q * κ.fieldSign Q' : ℤˣ) : ℤ) := by
  set p := (d.exists_representative z).choose
  obtain ⟨-, hdu, hf⟩ := (d.exists_representative z).choose_spec
  show ((d.pieceSign Q p.1.1 p.1.2 : ℤˣ) : ℤ) * (d.pieceSign Q' p.1.1 p.1.2 : ℤˣ) = _
  rw [← Units.val_mul,
    d.pieceSign_mul_pieceSign Q Q' p.2.1 hdu p.2.2.contMDiff.continuous hf κ]

/-- **The change of the outward field** in the sign of a zero. -/
theorem zeroSign_eq_fieldSign_mul_zeroSign (κ : P.Closing) :
    d.zeroSign Q z = ((κ.fieldSign Q * κ.fieldSign Q' : ℤˣ) : ℤ) * d.zeroSign Q' z := by
  have h : d.zeroSign Q' z * d.zeroSign Q' z = 1 := by
    rw [← Int.natAbs_mul_self, d.natAbs_zeroSign Q' z]
    norm_num
  rw [← d.zeroSign_mul_zeroSign Q Q' z κ, mul_assoc, h, mul_one]

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
