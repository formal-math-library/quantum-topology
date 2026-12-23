/-
The image of a section under an identity morphism between two labellings.
-/
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.AssocImage

/-!
# Changing labels which are equal point by point

A morphism of labelled marked surfaces which is the identity of the marked surface takes a section
to the one with the same values, read through the equality of the labels.

## Main results

* `FarTopology.ConformalBlocks.label_eq_of_id`: the labels are equal.
* `FarTopology.ConformalBlocks.relabelTensor`: the identification of the tensors.
* `FarTopology.ConformalBlocks.IsSectionImage.apply_of_id`: the values.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB BordismB.MarkedSurface CFT

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {l l' : S.points → LevelLabel hN K}
  {m : ℕ}

/-- An identity morphism joins equal labellings. -/
theorem label_eq_of_id (f : Labeled.mk S l ⟶ Labeled.mk S l')
    (hf : f.toMorphism = Morphism.id S) (p : S.points) : l' p = l p :=
  f.preservesLabels ⟨_, Morphism.isMarkedDiffeo_refl S⟩
    ((congrArg Morphism.isotopyClass hf).trans rfl).symm p

/-- Equal labels give equal weights at all the indices. -/
theorem pointWeight_relabel (h : ∀ p, l' p = l p) (i : PointIndex S m) :
    pointWeight hN (labelWeight (Labeled.mk S l')) i =
      pointWeight hN (labelWeight (Labeled.mk S l)) i := by
  rcases i with p | k
  · exact congrArg LevelLabel.weight (h p)
  · rfl

/-- The tensors of one labelling, read with an equal one. -/
def relabelTensor (h : ∀ p, l' p = l p) :
    StateSpace hN (labelWeight (Labeled.mk S l')) m →ₗ[ℂ]
      StateSpace hN (labelWeight (Labeled.mk S l)) m :=
  PiTensorProduct.map fun i => (moduleCast hN (pointWeight_relabel h i)).toLinearMap

/-- **The image of a section under an identity morphism has the same values.** -/
theorem IsSectionImage.apply_of_id {f : Labeled.mk S l ⟶ Labeled.mk S l'}
    (hf : f.toMorphism = Morphism.id S) {Φ : sectionSpace (Labeled.mk S l)}
    {Ψ : sectionSpace (Labeled.mk S l')} (h : IsSectionImage f Φ Ψ) (c : PointedCurve S m)
    (v : StateSpace hN (labelWeight (Labeled.mk S l')) m) :
    Ψ.1 m c v = Φ.1 m c (relabelTensor (label_eq_of_id f hf) v) := by
  have hcl : f.toMorphism.isotopyClass = Morphism.oneClass S := congrArg Morphism.isotopyClass hf
  have h₁ := h ⟨_, Morphism.isMarkedDiffeo_refl S⟩ hcl.symm m c c (PointedCurve.IsImage.refl c)
  have hz : ghostFactor (S := (Labeled.mk S l).toMarkedSurface)
      (T := (Labeled.mk S l').toMarkedSurface) (centralCharge N K / 2) f.toMorphism c = 1 :=
    ghostFactor_eq_one _ (by rw [hcl]; exact Morphism.push_oneClass _)
      (congrArg Morphism.weight hf) c
  rw [hz, one_smul] at h₁
  refine LinearMap.congr_fun (f := Ψ.1 m c)
    (g := Φ.1 m c ∘ₗ relabelTensor (label_eq_of_id f hf))
    (PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)) v
  refine (h₁ (fun i => moduleCast hN (pointWeight_relabel (label_eq_of_id f hf) i) (u i)) u
    (fun _ => rfl) fun _ => rfl).trans (congrArg (Φ.1 m c) ?_)
  exact (PiTensorProduct.map_tprod _ _).symm

end FarTopology.ConformalBlocks

end
