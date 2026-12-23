/-
The change of the outward field in the sign of a configuration of a piece.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.ChangeTerm
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.HalvedDefect
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignRepresentative

/-!
# A change of the outward field on a piece

A configuration which is zero up to a height past the depth of an outward field and the constant
solution further out is turned by it, so the sign against the field may be read from it.  Two
fields have one such start, and the product of their signs is the parity of the flow at this
start from the defect of one turned field to that of the other.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.PreData.delayedConfiguration`: the start.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.delayedOperator`: the operator there.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.pieceSign_eq_delayed`: the sign from it.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_pieceSign_mul_pieceSign`: the product.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_pieceSign_mul_pieceSign_halved`: the
  product from the halved operators.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal RealInnerProductSpace Matrix
open Set Filter Quaternion Manifold MeasureTheory Module AffineMap

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **A delayed start**: zero up to the height `R` and the constant solution one step further. -/
def delayedConfiguration (R : ℝ) (x : P.carrier) : C₇ :=
  (((2 * Real.sqrt d.strength * Real.smoothTransition (d.exhaustion x - R) : ℝ) : ℍ[ℝ]), 0)

/-- Up to the height it is zero. -/
theorem delayedConfiguration_eq_zero {R : ℝ} {x : P.carrier} (hx : d.exhaustion x ≤ R) :
    d.delayedConfiguration R x = 0 := by
  simp [delayedConfiguration, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]

/-- It is continuous. -/
theorem continuous_delayedConfiguration (R : ℝ) : Continuous (d.delayedConfiguration R) :=
  (Quaternion.continuous_coe.comp (continuous_const.mul
    (Real.smoothTransition.continuous.comp
      (d.contMDiff_exhaustion.continuous.sub continuous_const)))).prodMk continuous_const

/-- It tends to the constant solution. -/
theorem tendsto_delayedConfiguration (R : ℝ) : Tendsto (d.delayedConfiguration R)
    (comap d.exhaustion atTop) (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (R + 1))] with x hx
  simp [delayedConfiguration, Real.smoothTransition.one_of_one_le
    (by linarith [show R + 1 ≤ d.exhaustion x from hx] : 1 ≤ d.exhaustion x - R)]

/-- **It is turned by the fields of smaller depth.** -/
theorem isTurnedPiece_delayedConfiguration (Q : P.OutwardField) {R : ℝ}
    (hR : turnDepth Q + 1 ≤ R) {u : P.Field}
    (hu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x) :
    IsTurnedPiece d.isFrame u (direction d.isFrame (d.turnedField Q))
      (d.delayedConfiguration R) := by
  intro x
  rcases le_or_gt (d.exhaustion x) R with hx | hx
  · exact Or.inl (by simp [d.delayedConfiguration_eq_zero hx])
  · refine Or.inr ⟨?_, Quaternion.coe_commutes _ _⟩
    rw [d.direction_turnedField Q (hR.trans_lt hx), hu x (by linarith [turnDepth_pos Q])]

/-- The defect of a turned field is symmetric. -/
theorem inner_defectTerm_turnedField (Q : P.OutwardField) (x : P.carrier) (v w : TripleSpace) :
    ⟪defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x v, w⟫ =
      ⟪v, defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x w⟫ :=
  inner_defectTerm (d.contMDiff_direction_turnedField Q)
    (fun y => dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q y)) x v w

/-- Past a height above the depth there is no defect, for the translated exhaustion. -/
theorem defectTerm_eq_zero_of_sub_lt (Q : P.OutwardField) {R : ℝ} (hR : turnDepth Q + 1 ≤ R)
    (x : P.carrier) (hx : R - max 1 0 < d.exhaustion x - max 1 0) :
    defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x = 0 :=
  d.defectTerm_turnedField_eq_zero Q (by linarith)

variable {u : P.Field} {f : P.carrier → C₇}

/-- An adapted configuration tends to the constant solution. -/
theorem tendsto_of_sub_reference
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    Tendsto f (comap d.exhaustion atTop) (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
  tendsto_sub_nhds_zero_iff.1 (hf.congr' (((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono
    fun x hx => by rw [d.reference_eq hx]))

/-- **The sign is read from a delayed start.** -/
theorem pieceSign_eq_delayed (Q : P.OutwardField) {R : ℝ} (hR : turnDepth Q + 1 ≤ R)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    d.pieceSign Q u f = pieceParity d.isFrame u
      (defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)))
      (d.delayedConfiguration R) f := by
  have hs : 2 * Real.sqrt d.strength ≠ 0 :=
    (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
  have hm := fun {F : P.carrier → C₇} (hF : Continuous F) (hl : Tendsto F
      (comap d.exhaustion atTop) (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0))) =>
    d.memLp_top_linearizationField_of_tendsto hdu hu hF hl
  obtain ⟨B₁, hB₁⟩ := d.exists_bound_frameDeriv_direction_of_eq hdu hu
  obtain ⟨B₂, hB₂⟩ := d.exists_bound_frameDeriv_direction_of_eq
    (fun x hx => d.direction_turnedField Q (show turnDepth Q + 1 < d.exhaustion x from hx))
    (d.isEndField_turnedField Q)
  have hcomap := d.comap_exhaustion_sub (max 1 0)
  have hfl := d.tendsto_of_sub_reference hf
  exact pieceParity_eq_of_turned (d.isCylindricalEnd hdu) ⟨hu.contMDiff, hu.ne_zero⟩
    (d.contMDiff_direction_turnedField Q)
    (fun x => dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q x))
    (B := max B₁ B₂) (fun i x => (hB₁ x i).trans (le_max_left _ _))
    (fun i x => (hB₂ x i).trans (le_max_right _ _)) (d.memLp_defectTerm_turnedField Q)
    (R := turnDepth Q + 1 - max 1 0)
    (fun x hx => d.defectTerm_turnedField_eq_zero Q (by linarith)) hs
    (hm (d.continuous_turnedConfiguration Q) (d.tendsto_turnedConfiguration Q))
    (hm (d.continuous_delayedConfiguration R) (d.tendsto_delayedConfiguration R)) (hm hfc hfl)
    (by rw [hcomap]; exact d.tendsto_turnedConfiguration Q)
    (by rw [hcomap]; exact d.tendsto_delayedConfiguration R) (by rw [hcomap]; exact hfl)
    (d.isTurnedPiece_turnedConfiguration Q hdu) (d.isTurnedPiece_delayedConfiguration Q hR hdu)

/-- The operator at a delayed start with the defect of a turned field. -/
abbrev delayedOperator (Q : P.OutwardField) (R : ℝ)
    (hρ : MemLp (linearizationField d.isFrame u (d.delayedConfiguration R)) ∞
      (frameVolume d.frame)) :=
  boundedLinearization d.isFrame u (d.delayedConfiguration R) hρ +
    fieldMulL (frameVolume d.frame)
      (defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)))
      (d.memLp_defectTerm_turnedField Q) ∘L tripleIncl d.isFrame

/-- **The change of the outward field on a piece**: at a common delayed start the operators keep a
gap from the defect of one turned field to that of the other, and the parity of this flow is the
product of the two signs. -/
theorem exists_pieceSign_mul_pieceSign (Q Q' : P.OutwardField) {R : ℝ}
    (hR : turnDepth Q + 1 ≤ R) (hR' : turnDepth Q' + 1 ≤ R)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hρ : MemLp (linearizationField d.isFrame u (d.delayedConfiguration R)) ∞
      (frameVolume d.frame)) :
    ∃ g > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl d.isFrame)
        (lineMap (d.delayedOperator Q R hρ) (d.delayedOperator Q' R hρ) t) g) ∧
      d.pieceSign Q u f * d.pieceSign Q' u f =
        (SpectralFlow.segmentFlow (tripleIncl d.isFrame)
          (lineMap (d.delayedOperator Q R hρ) (d.delayedOperator Q' R hρ))
          (0 : ℝ) 1).negOnePow := by
  have hfl := d.tendsto_of_sub_reference hf
  exact (exists_pieceParity_mul_pieceParity (he := d.isFrame) (u := u) (f := f)
    (ρ := d.delayedConfiguration R)
    (A := defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)))
    (B := defectTerm d.isFrame (direction d.isFrame (d.turnedField Q')))
    (σ := 2 * Real.sqrt d.strength) (R := R - max 1 0) (d.isCylindricalEnd hdu)
    ⟨hu.contMDiff, hu.ne_zero⟩ (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne' hρ
    (d.memLp_top_linearizationField_of_tendsto hdu hu hfc hfl)
    (d.memLp_defectTerm_turnedField Q) (d.memLp_defectTerm_turnedField Q')
    (d.inner_defectTerm_turnedField Q) (d.inner_defectTerm_turnedField Q')
    (d.defectTerm_eq_zero_of_sub_lt Q hR) (d.defectTerm_eq_zero_of_sub_lt Q' hR')
    ((d.tendsto_delayedConfiguration R).mono_left (d.comap_exhaustion_sub _).le)
    (hfl.mono_left (d.comap_exhaustion_sub _).le)).imp fun g h =>
      ⟨h.1, h.2.1, (congrArg₂ (· * ·) (d.pieceSign_eq_delayed Q hR hu hdu hfc hf)
        (d.pieceSign_eq_delayed Q' hR' hu hdu hfc hf)).trans h.2.2⟩

/-- The turned field and a field with the direction of the ends carry one direction along a
delayed start. -/
theorem mul_imQ_delayedConfiguration (Q : P.OutwardField) {R : ℝ} (hR : turnDepth Q + 1 ≤ R)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (x : P.carrier) :
    (d.delayedConfiguration R x).1 * imQ (direction d.isFrame u x) =
      imQ (direction d.isFrame (d.turnedField Q) x) * (d.delayedConfiguration R x).1 :=
  (d.isTurnedPiece_delayedConfiguration Q hR hdu).mul_imQ x

/-- The directions of the field and of two turned fields have bounded derivatives. -/
private theorem exists_common_bound (Q Q' : P.OutwardField)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x) :
    ∃ B, (∀ i x, ‖frameDeriv d.frame i (direction d.isFrame u) x‖ ≤ B) ∧
      (∀ i x, ‖frameDeriv d.frame i (direction d.isFrame (d.turnedField Q)) x‖ ≤ B) ∧
      ∀ i x, ‖frameDeriv d.frame i (direction d.isFrame (d.turnedField Q')) x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := d.exists_bound_frameDeriv_direction_of_eq hdu hu
  obtain ⟨B₁, hB₁⟩ := d.exists_bound_frameDeriv_direction_of_eq
    (fun x hx => d.direction_turnedField Q (show turnDepth Q + 1 < d.exhaustion x from hx))
    (d.isEndField_turnedField Q)
  obtain ⟨B₂, hB₂⟩ := d.exists_bound_frameDeriv_direction_of_eq
    (fun x hx => d.direction_turnedField Q' (show turnDepth Q' + 1 < d.exhaustion x from hx))
    (d.isEndField_turnedField Q')
  exact ⟨max B₀ (max B₁ B₂), fun i x => (hB₀ x i).trans (le_max_left _ _),
    fun i x => (hB₁ x i).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun i x => (hB₂ x i).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The halved segment, for given bounds. -/
private theorem exists_halved_of_bounds (Q Q' : P.OutwardField) {R : ℝ}
    (hR : turnDepth Q + 1 ≤ R) (hR' : turnDepth Q' + 1 ≤ R)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) (B : ℝ)
    (hB₀ : ∀ i x, ‖frameDeriv d.frame i (direction d.isFrame u) x‖ ≤ B)
    (hB₁ : ∀ i x, ‖frameDeriv d.frame i (direction d.isFrame (d.turnedField Q)) x‖ ≤ B)
    (hB₂ : ∀ i x, ‖frameDeriv d.frame i (direction d.isFrame (d.turnedField Q')) x‖ ≤ B) :
    ∃ (A C : ↥(frameSobolevJets V₈ d.isFrame) →L[ℝ]
        Lp TripleSpace 2 (frameVolume d.frame)) (g : ℝ), 0 < g ∧
      (∀ a, A a =ᵐ[frameVolume d.frame] fun x => tripleEquiv
        (scaledSymbol d.isFrame u x (d.delayedConfiguration R x) (a.1 x) +
          turnDefect d.isFrame (direction d.isFrame (d.turnedField Q)) x (a.1 x).1)) ∧
      (∀ a, C a =ᵐ[frameVolume d.frame] fun x => tripleEquiv
        (turnDefect d.isFrame (direction d.isFrame (d.turnedField Q')) x (a.1 x).1 -
          turnDefect d.isFrame (direction d.isFrame (d.turnedField Q)) x (a.1 x).1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        SpectralFlow.GapResolvent (tripleIncl d.isFrame) (A + t • C) g) ∧
      CommutesWithTurn d.isFrame u (direction d.isFrame (d.turnedField Q)) A ∧
      CommutesWithTurn d.isFrame u (direction d.isFrame (d.turnedField Q')) (A + C) ∧
      d.pieceSign Q u f * d.pieceSign Q' u f =
        (SpectralFlow.segmentFlow (tripleIncl d.isFrame) (fun t : ℝ => A + t • C) 0 1).negOnePow :=
  have := completeSpace_frameSobolevJets (V := V₈) d.isFrame
  have hρ := d.memLp_top_linearizationField_of_tendsto hdu hu
    (d.continuous_delayedConfiguration R) (d.tendsto_delayedConfiguration R)
  (d.exists_pieceSign_mul_pieceSign Q Q' hR hR' hu hdu hfc hf hρ).elim fun g h =>
    (exists_halved_defects (he := d.isFrame) (u := u)
      (q := direction d.isFrame (d.turnedField Q)) (q' := direction d.isFrame (d.turnedField Q'))
      (ρ := d.delayedConfiguration R)
      ⟨hu.contMDiff, hu.ne_zero⟩ (d.contMDiff_direction_turnedField Q)
      (fun x => dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q x))
      (d.contMDiff_direction_turnedField Q')
      (fun x => dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q' x))
      (B := B) hB₀ hB₁ hB₂
      (d.mul_imQ_delayedConfiguration Q hR hdu) (d.mul_imQ_delayedConfiguration Q' hR' hdu) hρ
      (d.memLp_defectTerm_turnedField Q) (d.memLp_defectTerm_turnedField Q') h.1 h.2.1).elim
        fun A hA => hA.elim fun C hC => ⟨A, C, g / 2 ^ 2, div_pos h.1 (pow_pos two_pos 2), hC.1,
          hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1,
          h.2.2.trans (congrArg Int.negOnePow hC.2.2.2.2.2).symm⟩

/-- **The change of the outward field in halved coordinates**: the product of the two signs is
the parity of an affine segment given by the scaled symbol at a delayed start and the two
defects, with a gap and commuting with the turns at its ends, as the excision of defects asks. -/
theorem exists_pieceSign_mul_pieceSign_halved (Q Q' : P.OutwardField) {R : ℝ}
    (hR : turnDepth Q + 1 ≤ R) (hR' : turnDepth Q' + 1 ≤ R)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    ∃ (A C : ↥(frameSobolevJets V₈ d.isFrame) →L[ℝ]
        Lp TripleSpace 2 (frameVolume d.frame)) (g : ℝ), 0 < g ∧
      (∀ a, A a =ᵐ[frameVolume d.frame] fun x => tripleEquiv
        (scaledSymbol d.isFrame u x (d.delayedConfiguration R x) (a.1 x) +
          turnDefect d.isFrame (direction d.isFrame (d.turnedField Q)) x (a.1 x).1)) ∧
      (∀ a, C a =ᵐ[frameVolume d.frame] fun x => tripleEquiv
        (turnDefect d.isFrame (direction d.isFrame (d.turnedField Q')) x (a.1 x).1 -
          turnDefect d.isFrame (direction d.isFrame (d.turnedField Q)) x (a.1 x).1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        SpectralFlow.GapResolvent (tripleIncl d.isFrame) (A + t • C) g) ∧
      CommutesWithTurn d.isFrame u (direction d.isFrame (d.turnedField Q)) A ∧
      CommutesWithTurn d.isFrame u (direction d.isFrame (d.turnedField Q')) (A + C) ∧
      d.pieceSign Q u f * d.pieceSign Q' u f =
        (SpectralFlow.segmentFlow (tripleIncl d.isFrame) (fun t : ℝ => A + t • C) 0
          1).negOnePow := by
  exact (d.exists_common_bound Q Q' hu hdu).elim fun B hB =>
    d.exists_halved_of_bounds Q Q' hR hR' hu hdu hfc hf B hB.1 hB.2.1 hB.2.2

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
