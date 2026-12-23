/-
Regular data with one monopole on a product of a torus and the line.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.Uniqueness

/-!
# The data of a product of a torus and the line

The data of a flat cylinder are regular and have one monopole up to conjugation, the constant
solution of the flat field.  So every admissible class of a product of a torus and the line with a
positive frame is the class of regular data with exactly one monopole.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.FlatCylinder.data`: the data.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates.exists_data_unique_zero`: data
  with one monopole.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Manifold Module AlgebraicTopology Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

namespace FlatCylinder

variable {W : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ W.H} {x : Fin n → ℝ}
  (K : W.FlatCylinder b x)

/-- **The regular data of a flat cylinder.** -/
def data : W.Data b where
  toPreData := K.preData
  regular _ _ hu hf := K.eq_zero_of_linearisation hu hf

/-- The constant solution is a monopole of the flat field. -/
theorem isEndMonopole_reference :
    IsEndMonopole K.isModelFrame (K.frame 0) K.form reference reference where
  contMDiff := contMDiff_const
  equation := K.seibergWittenAt_reference
  memLp_sub := by simp
  memLp_frameDeriv_sub _ := by simp

/-- The constant monopole. -/
def constantSolution : EndSolution K.data.isFrame K.data.endField K.data.form K.data.reference :=
  ⟨(K.frame 0, reference), K.isEndField_frame, K.isEndMonopole_reference⟩

/-- **There is one monopole up to conjugation.** -/
theorem zero_eq_constant (z : K.data.Zero) : z = Quot.mk _ K.constantSolution := by
  obtain ⟨⟨⟨u, f⟩, hu, hf⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨G, hG, hG1, hGc, hGψ, hGa⟩ := K.exists_trivialisation hu hf
  refine Quot.sound ⟨G, hG, hG1, hGc, fun p => ?_⟩
  exact Prod.ext (hGψ p).symm (hGa p).symm

end FlatCylinder

/-- **Every admissible class of a product of a torus and the line has regular data with exactly
one monopole.** -/
theorem CylinderCoordinates.exists_data_unique_zero {W : TorusManifold}
    (C : W.CylinderCoordinates) (h₀ : ∀ q, C.torusMap 0 q = q)
    (h₁ : ∀ q, C.torusMap 1 q = q.swap) {e₀ : Fin 3 → W.Field}
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ)
    (hpos : ∀ p, ((he₀.toBasisAt (mem_univ p)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = W.orientation.toFun p)
    {α : W.H →+ ℤ} (hα : W.IsAdmissible α) :
    ∃ (d : W.Data W.basisH) (z₀ : d.Zero),
      d.periods = intClass W.basisH α ∧ ∀ z : d.Zero, z = z₀ := by
  obtain ⟨c, hc⟩ := hα.2 (C.ends 0)
  obtain ⟨K⟩ := nonempty_flatCylinder C he₀ hpos h₀ h₁ W.basisH (intClass W.basisH α)
    ⟨c, by rw [constr_intClass]; exact_mod_cast hc⟩
  exact ⟨K.data, Quot.mk _ K.constantSolution, rfl, K.zero_eq_constant⟩

end SeibergWitten.TorsionSide.TorusManifold

end
