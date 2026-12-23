/-
Outward fields which follow the turned field on a large compact part.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.RaisedField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TurnedPiece

/-!
# The turned field as an outward field

Turned into the field of the ends only on a band of the ends, an outward field stays one.  It
equals the turned field up to a chosen height and has the sign of the field itself in every
closing, since every combination of the two is an outward field.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_coreField`: the field.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

namespace Closing

variable {M : TorusManifold} (κ : M.Closing)

/-- The field of a closing is affine in fields read from one height. -/
theorem capField_combination (Q Q' R : M.OutwardField) (hb : Q'.bound = Q.bound)
    (hbR : R.bound = Q.bound) (s : ℝ)
    (hR : ∀ y, R.toFun y = (1 - s) • Q.toFun y + s • Q'.toFun y) (x : κ.space.carrier) :
    κ.capField R x = (1 - s) • κ.capField Q x + s • κ.capField Q' x := by
  have h1 : (capBump R : ℂ → ℝ) = capBump Q := by simp only [capBump, hbR]
  have h2 : (capBump Q' : ℂ → ℝ) = capBump Q := by simp only [capBump, hb]
  simp only [capField, h1, h2]
  by_cases hx : x ∈ range κ.incl
  · obtain ⟨y, rfl⟩ := hx
    simp only [pushFieldZero_apply κ.isOpenEmbedding_incl.injective, hR, map_add, map_smul]
    module
  · simp only [pushFieldZero_of_notMem_range _ hx]
    module

end Closing

namespace PreData

open Module

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
  (Q : P.OutwardField)

/-- Beyond the depth no combination of the outward field and the field of the ends vanishes. -/
theorem combination_ne_zero {x : P.carrier} (hx : turnDepth Q < d.exhaustion x) (c : ℝ) :
    (1 - c) • Q.toFun x + c • d.endField x ≠ 0 := by
  intro h
  have h2 := congrArg (d.isFrame.coeff 2 x) h
  simp only [map_add, map_smul, d.coeff_two_outwardField Q hx,
    d.coeff_two_endField ((turnDepth_pos Q).trans hx), map_zero, smul_eq_mul] at h2
  have hc : c = 1 := by linarith
  exact d.isEndField.ne_zero x (by simpa [hc] using h)

/-- **The turned field up to the height `D + 3`, completed to an outward field** with the same
signs.  Beyond the height `D + 1` it depends only on the values of the field there. -/
theorem exists_coreField {D : ℝ} (hD : turnDepth Q ≤ D) :
    ∃ Y : P.OutwardField, Y.bound = D + 4 ∧
      (∀ x, d.exhaustion x ≤ D + 3 → Y.toFun x = d.turnedField Q x) ∧
      (∀ x, D + 1 ≤ d.exhaustion x → Y.toFun x =
        Real.smoothTransition (d.exhaustion x - (D + 3)) • Q.toFun x +
          (1 - Real.smoothTransition (d.exhaustion x - (D + 3))) • d.endField x) ∧
      ∀ κ : P.Closing, κ.fieldSign Y = κ.fieldSign Q := by
  set c : P.carrier → ℝ := fun x => Real.smoothTransition (d.exhaustion x - turnDepth Q) *
    (1 - Real.smoothTransition (d.exhaustion x - (D + 3))) with hc
  have hsm : ∀ a : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x =>
      Real.smoothTransition (d.exhaustion x - a) := fun a =>
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff
      d.contMDiff_exhaustion
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c :=
    (hsm _).mul (contMDiff_const.sub (hsm _))
  have h0 : ∀ s : ℝ, ∀ x, (1 - s * c x) • Q.toFun x + (s * c x) • d.endField x ≠ 0 := fun s x => by
    rcases le_or_gt (d.exhaustion x) (turnDepth Q) with hx | hx
    · simpa [hc, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)] using Q.ne_zero x
    · exact d.combination_ne_zero Q hx _
  have hbd : Q.bound ≤ D + 4 := ((le_max_left _ _).trans hD).trans (by linarith)
  let R : ℝ → P.OutwardField := fun s =>
    { toFun := fun x => (1 - s * c x) • Q.toFun x + (s * c x) • d.endField x
      contMDiff := ((contMDiff_const.sub (contMDiff_const.mul hcs)).smul_section
        Q.contMDiff).add_section ((contMDiff_const.mul hcs).smul_section d.isEndField.contMDiff)
      ne_zero := h0 s
      bound := D + 4
      apply_torusEnd := fun i p hp => by
        have hp0 : 0 < p.2 := by linarith [turnDepth_pos Q]
        have hz : c (P.torusEnd i p) = 0 := by
          simp [hc, d.exhaustion_torusEnd i p hp0,
            Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ p.2 - (D + 3))]
        simp [hz, Q.apply_torusEnd i p (hbd.trans hp)] }
  refine ⟨R 1, rfl, fun x hx => ?_, fun x hx => ?_, fun κ => ?_⟩
  · simp [R, hc, turnedField, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]
  · simp [R, hc, Real.smoothTransition.one_of_one_le
      (by linarith : 1 ≤ d.exhaustion x - turnDepth Q)]
  · have hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
        (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X' :=
      fun X X' => closedParity_eq_of_segment X X'
    rw [← κ.fieldSign_raise Q hseg (D + 4) hbd, Closing.fieldSign, Closing.fieldSign,
      hseg (κ.capField (Q.raise (D + 4) hbd)) (κ.capField (R 1)) (κ.contMDiff_capField _)
        (κ.contMDiff_capField _) fun s x => ?_]
    rw [← κ.capField_combination (Q.raise (D + 4) hbd) (R 1) (R s) rfl rfl s (fun y => ?_) x]
    · exact κ.capField_ne_zero _ x
    · show (1 - s * c y) • Q.toFun y + (s * c y) • d.endField y = (1 - s) • Q.toFun y +
        s • ((1 - 1 * c y) • Q.toFun y + (1 * c y) • d.endField y)
      module

end PreData

end SeibergWitten.TorsionSide.TorusManifold

end
