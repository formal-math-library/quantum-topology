/-
The quantum dimensions of a modular category as values of the unknot.
-/
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.ReshetikhinTuraev.Proofs.LinkDiagramValue
import Canon.Lemmas.ReshetikhinTuraev.TrivialStrand
import Canon.TensorCat.LabelQuantumDim

/-!
# The quantum dimensions of a modular category as values of the unknot

## Main results

* `TensorCat.isValue_unknot_iff`: the value of the unknot with framing zero.
* `TensorCat.SimpleClass.isValue_unknot_iff`: the quantum dimension of a label.
-/

open CategoryTheory MonoidalCategory ReshetikhinTuraev
open scoped Manifold

noncomputable section

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of the unknot** with framing zero, coloured by `X`, is the dimension of `X`. -/
theorem isValue_unknot_iff (hθ : IsRibbon θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (X : C) (z : k) :
    Published2.LinkCombination.IsValue k θ (fun _ : Unit => X)
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) z ↔ z = ribbonScalarDim k θ X := by
  obtain ⟨G, a, hG⟩ := HandleCalculus.exists_spatialModel
    (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  obtain ⟨T, hT⟩ := (G.reverseComponents fun _ => true).exists_isNumberedDiagram
  have key := isValue_iff_eq_colourEvaluation hθ h1 hG hT (fun _ : Unit => X) fun _ _ => 1
  refine (key z).trans (Eq.congr_right ((key _).1 ⟨hθ, 1, [], _, Braid.isFramedClosure_nil_unknot,
    ?_⟩).symm)
  rw [Fintype.sum_unique, colouredTrace_trivialStrand θ _ hθ.1]
  simp [ribbonScalarDim]

/-- **The quantum dimension of a label** of a modular category is the value of the unknot with
framing zero whose component has this label. -/
theorem SimpleClass.isValue_unknot_iff (h : IsModular k θ) (a : SimpleClass C) (z : k) :
    Published2.LinkCombination.IsValue k θ (fun _ : Unit => a.out)
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) z ↔ z = a.quantumDim k θ := by
  rw [quantumDim, if_pos h]
  exact TensorCat.isValue_unknot_iff h.1.2 h.1.1.unit_end a.out z

end TensorCat

end
