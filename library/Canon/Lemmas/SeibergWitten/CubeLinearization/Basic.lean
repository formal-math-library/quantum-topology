/-
The pointwise linearised Seiberg-Witten operator and Sobolev jets on the flat cube.
-/
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Manifold.SobolevJets
import Canon.SeibergWitten.Dirac

/-!
# Elements of the Sobolev space `L²_1`

* `Manifold.sobolevJetOf`: the element of the Sobolev space `L²_1` given by a square integrable
  function `F` with values in `V × (ι → V)` whose second components are weak derivatives of the
  first one along the frame.
* `Manifold.sobolevJetOf_ae`: the element `Manifold.sobolevJetOf he F hF h` of `L²_1` is the class
  of `F`.
* `Manifold.frameSobolevJets_eq_zero_of_fst_ae_eq_zero`: an element of the Sobolev space `L²_1`
  whose function vanishes almost everywhere is zero: the derivatives are determined by the function.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The element of the Sobolev space `L²_1` given by a square integrable function `F` with values
in `V × (ι → V)` whose second components are weak derivatives of the first one along the
frame. -/
def sobolevJetOf (he : IsLocalFrameOn I E ∞ e univ) (F : M → V × (ι → V))
    (hF : MemLp F 2 (frameVolume e))
    (h : ∀ i, IsWeakFrameDeriv he i (fun x => (F x).1) (fun x => (F x).2 i)) :
    ↥(frameSobolevJets V he) :=
  ⟨hF.toLp F, fun i => (h i).congr
    (by
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx])
    (by
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx])⟩

/-- The element `Manifold.sobolevJetOf he F hF h` of `L²_1` is the class of `F`. -/
theorem sobolevJetOf_ae (he : IsLocalFrameOn I E ∞ e univ) (F : M → V × (ι → V))
    (hF : MemLp F 2 (frameVolume e))
    (h : ∀ i, IsWeakFrameDeriv he i (fun x => (F x).1) (fun x => (F x).2 i)) :
    ∀ᵐ x ∂frameVolume e, (sobolevJetOf he F hF h).1 x = F x :=
  hF.coeFn_toLp

/-- An element of the Sobolev space `L²_1` whose function vanishes almost everywhere is zero:
the derivatives are determined by the function. -/
theorem frameSobolevJets_eq_zero_of_fst_ae_eq_zero [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (J : ↥(frameSobolevJets V he))
    (h : ∀ᵐ x ∂frameVolume e, (J.1 x).1 = 0) : J = 0 := by
  have h2 : ∀ i, ∀ᵐ x ∂frameVolume e, (J.1 x).2 i = 0 := fun i =>
    ((J.2 i).congr h (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_zero he i)
  have h3 : ∀ᵐ x ∂frameVolume e, ∀ i, (J.1 x).2 i = 0 := ae_all_iff.mpr h2
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h, h3, Lp.coeFn_zero (V × (ι → V)) 2 (frameVolume e)] with x hx hx3 h0
  rw [Submodule.coe_zero, h0]
  exact Prod.ext hx (funext hx3)

end Manifold
