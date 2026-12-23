import Canon.RepresentationTheory.Smooth.Admissible
import Canon.RepresentationTheory.Smooth.Admissible.Sanity
import Mathlib.GroupTheory.Perm.Fin


open MeasureTheory

namespace NT.Witnesses.RepresentationTheory.Smooth.Admissible

def S3 : Type := Equiv.Perm (Fin 3)

instance : Group S3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))

instance : Fintype S3 := inferInstanceAs (Fintype (Equiv.Perm (Fin 3)))

instance : TopologicalSpace S3 := ⊥

instance : DiscreteTopology S3 := ⟨rfl⟩

instance : MeasurableSpace S3 := ⊤

instance : MeasurableSingletonClass S3 := ⟨fun _ => trivial⟩

theorem card_S3 : Fintype.card S3 = 6 := by
  change Fintype.card (Equiv.Perm (Fin 3)) = 6
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

noncomputable def augmentationS3 : HeckeRepresentation (Measure.count : Measure S3) ℂ :=
  augmentationHeckeRepresentation

theorem isAdmissible_augmentationS3 : augmentationS3.IsAdmissible :=
  isAdmissible_augmentationHeckeRepresentation

theorem augmentationS3_act_ne_zero : augmentationS3.act ≠ 0 := by
  intro h
  have := isAdmissible_augmentationS3.1
  rw [h] at this
  exact Module.not_isNondegenerate_zero _ (by simpa using this)

end NT.Witnesses.RepresentationTheory.Smooth.Admissible
