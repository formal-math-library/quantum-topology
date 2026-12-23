/-
The signs of the zeros of the datum of the solid torus of a filling.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.End.ComplexSpinor
import Canon.Lemmas.SeibergWitten.SolidTorus.End.CoreDefect
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusZeros
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.EndFieldSign

/-!
# One sign on a solid torus

The core field of a solid torus has no defect and the spinor of every monopole carries its
direction to it, so against one outward field every zero of the datum has sign one, and the core
less one kills the series of their signs to a sign.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.exists_outwardField_zeroSign_capData`: one sign.
* `SeibergWitten.TorsionSide.TorusFilling.exists_seriesAction_zeroSign_capData`: the series.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Module Manifold Quaternion AlgebraicTopology AddMonoidAlgebra GroupRing
  SeibergWitten.SolidTorus SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

attribute [local instance] finrank_real_complex_fact'

variable {E N : TorusManifold} (f : TorusFilling E N) {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
  (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A) {r : ℝ} (hr : 0 < r)

/-- The spinor of every monopole of the datum carries its direction to that of the core field. -/
private theorem mul_imQ_direction_capData (b : Basis (Fin 1) ℤ f.solidPiece.H)
    (hb : b 0 = f.solidPieceCore)
    (p : EndSolution (f.capData hA hpos hr b hb).isFrame (f.capData hA hpos hr b hb).endField
      (f.capData hA hpos hr b hb).form (f.capData hA hpos hr b hb).reference)
    (x : f.solidPiece.carrier) :
    (p.1.2 x).1 * imQ (direction (f.isLocalFrameOn_capFrame hA) p.1.1 x) =
      imQ (direction (f.isLocalFrameOn_capFrame hA) (f.capField A) x) * (p.1.2 x).1 := by
  have hκ := hA.capScale_pos
  obtain ⟨L, hL⟩ := exists_cigar_le
  have hr₀ : 0 < r / capScale A ^ 2 := div_pos hr (pow_pos hκ 2)
  let z := (endSolutionScale (he := f.isLocalFrameOn_capModelFrame hA)
    (he' := f.isLocalFrameOn_capFrame hA) (u₀ := f.capField A) (η := fun _ => f.capForm hA r)
    (R := pieceReference (f.capCover A) contDiff_cigar cigar_pos (capTwist A)
      (r / capScale A ^ 2)) hκ).symm ⟨p.1, p.2⟩
  have h := (f.isSolidTorusCover_capCover hA).mul_imQ_direction contDiff_cigar cigar_pos
    cigar_eq_inv hA.irrational_capTwist hr₀
    (fun σ hσ => by linarith [gaussCurvature_cigar_nonneg σ hσ]) hL tendsto_integral_cigar z x
  have hf : p.1.2 x = capScale A • z.1.2 x := by
    show p.1.2 x = capScale A • ((capScale A)⁻¹ • p.1.2 x)
    rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  simp only [direction_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA) hκ]
  rw [hf, Prod.smul_fst, smul_mul_assoc, mul_smul_comm]
  exact congrArg _ h

/-- The core field has no defect in the frame of the datum. -/
private theorem turnDefect_capField (x : f.solidPiece.carrier) :
    turnDefect (f.isLocalFrameOn_capFrame hA)
      (direction (f.isLocalFrameOn_capFrame hA) (f.capField A)) x = 0 := by
  rw [turnDefect_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA) hA.capScale_pos.ne',
    direction_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA) hA.capScale_pos,
    (f.isSolidTorusCover_capCover hA).turnDefect_pieceField contDiff_cigar cigar_pos]
  exact ContinuousLinearMap.ext fun v => by simp

/-- **One sign on a solid torus**: against some outward field every zero has sign one. -/
theorem exists_outwardField_zeroSign_capData (b₀ : Basis (Fin 1) ℤ f.solidPiece.H)
    (hb₀ : b₀ 0 = f.solidPieceCore) {n : ℕ} (b : Basis (Fin n) ℤ f.solidPiece.H) :
    ∃ Q : f.solidPiece.OutwardField,
      (∀ z, ((f.capData hA hpos hr b₀ hb₀).changeBasis b).zeroSign Q z = 1) ∧
      (∀ x, f.capExhaustion A x ≤ 1 → Q.toFun x = f.capField A x) ∧
      ∀ i p, 1 < p.2 → ∃ c ∈ Icc (0 : ℝ) 1, Q.toFun (f.solidPiece.torusEnd i p) =
        (1 - c) • f.capField A (f.solidPiece.torusEnd i p) +
          c • mfderiv endModel (𝓡 3) (f.solidPiece.torusEnd i) p (endDirection p) :=
  ((f.capData hA hpos hr b₀ hb₀).changeBasis b).exists_outwardField_zeroSign_eq_one
    (f.turnDefect_capField hA) (f.mul_imQ_direction_capData hA hpos hr b₀ hb₀)

/-- **The series of the signs of a solid torus**: the core less one kills it to minus the sign
of the turn of the coordinates about the core. -/
theorem exists_seriesAction_zeroSign_capData (b₀ : Basis (Fin 1) ℤ f.solidPiece.H)
    (hb₀ : b₀ 0 = f.solidPieceCore) {n : ℕ} (b : Basis (Fin n) ℤ f.solidPiece.H) :
    ∃ (Q : f.solidPiece.OutwardField) (δ : ℤˣ), 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 ∧
      ∀ {G : Type*} [AddCommGroup G] (φ : f.solidPiece.H →+ G),
      (∀ m : ℕ, m • φ f.solidPieceCore = 0 → m = 0) →
      seriesAction (single (φ f.solidPieceCore) 1 - 1)
          (mapSeries (fun z => φ (((f.capData hA hpos hr b₀ hb₀).changeBasis b).relClass
              f.solidPieceCore z))
            (((f.capData hA hpos hr b₀ hb₀).changeBasis b).zeroSign Q)) =
        ⇑(single (0 : G) (-(δ : ℤ))).coeff := by
  obtain ⟨Q, hQ, -⟩ := f.exists_outwardField_zeroSign_capData hA hpos hr b₀ hb₀ b
  obtain ⟨δ, hδ, h⟩ := f.exists_seriesAction_mapSeries_capData hA hpos hr b₀ hb₀ b
  exact ⟨Q, δ, hδ, fun φ hφ => by rw [h φ hφ hQ, mul_one]⟩

end SeibergWitten.TorsionSide.TorusFilling

end
