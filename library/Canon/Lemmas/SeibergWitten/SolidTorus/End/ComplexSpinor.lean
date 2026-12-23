/-
The spinors of the monopoles of the solid torus carry their direction to the core field.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.End.NonDegenerate

/-!
# The spinors are complex for the core field

A vortex has no part `β`, so read in the end frame its spinor commutes with the direction of the
core field.  A conjugation by `g` turns `ψ` into `ψ g` and the direction `n` into `g⁻¹ n g`, so
it keeps the rule that the spinor carries the direction to that of the core field.

## Main results

* `SeibergWitten.SolidTorus.commute_endMonopole`: the spinor of a vortex commutes with it.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.mul_imQ_direction`: the rule for every monopole.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion Manifold Real MeasureTheory SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ}

/-- **The spinor of a vortex commutes with the direction of the core field.** -/
theorem commute_endMonopole (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (k : ℕ)
    (v u : ℝ → ℝ) (y : Fin 3 → ℝ) :
    Commute (endMonopole hqs hq s r k v u y).1
      (imQ (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)) := by
  show Commute (rotQ (frameMatrix _ _ y) (vortexSpinor r k v y)) _
  rw [frameMatrix_endFrame hqs hq, rotQ_eq_coe_add_imQ]
  refine Commute.add_left (Quaternion.coe_commutes _ _) ?_
  have h : endFrameMatrix y *ᵥ imVec (vortexSpinor r k v y) = (vortexSpinor r k v y).imI •
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y := funext fun i => by
    rw [Pi.smul_apply, direction_endFrame_eq hqs hq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, imVec, vortexSpinor, mul_comm]
  rw [h, imQ_smul]
  exact (Commute.refl _).smul_left _

namespace IsSolidTorusCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {Φ : (Fin 3 → ℝ) → M}

/-- **The spinor of every monopole carries its direction to that of the core field.** -/
theorem mul_imQ_direction (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (hs : Irrational (s * ℓ / (2 * π))) (hr : 0 < r)
    (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
    (z : EndSolution he (pieceField I Φ q s) (fun _ => pieceForm hqs hq s r he)
      (pieceReference Φ hqs hq s r)) (x : M) :
    (z.1.2 x).1 * imQ (direction he z.1.1 x) =
      imQ (direction he (pieceField I Φ q s) x) * (z.1.2 x).1 := by
  obtain ⟨k, v, u, hm, hc⟩ := hΦ.exists_isConjugate_endMonopole hqs hq hA hs hr hK hL hdiv z
  obtain ⟨g, -, hg1, hgn, hgf⟩ := hc.symm
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  set n := imQ (direction he (pieceField I Φ q s) (Φ y))
  have hψ : Commute (coverMap Φ (endMonopole hqs hq s r k v u) (Φ y)).1 n := by
    rw [hΦ.coverMap_apply (endMonopole_add hqs hq hm)]
    simp only [n, hΦ.direction_pieceField hqs hq]
    exact commute_endMonopole hqs hq k v u y
  rw [hgf, hgn]
  dsimp only
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (g (Φ y)) (star (g (Φ y))), Quaternion.self_mul_star,
    hg1, Quaternion.coe_one, mul_one, hψ.eq, mul_assoc]

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
