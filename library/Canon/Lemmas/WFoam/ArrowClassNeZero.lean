import Canon.WFoam.ArrowFoam
import Canon.Lemmas.WFoam.ArrowAugmentation

/-!
# The class of a skeleton without arrows is not zero

The class of a valid diagram without arrows is not zero in the space of arrow diagrams: the
augmentation takes the value `1` on it.

* `WFoamB.ArrowSpace.of_ne_zero_of_chords_eq_nil`: the class of a valid diagram without arrows
  is not zero.
-/

namespace WFoamB

open Diagram

/-- The class of a valid diagram without arrows is not zero in the space of arrow diagrams. -/
theorem ArrowSpace.of_ne_zero_of_chords_eq_nil (K : Type*) [Field K] (o : Bool)
    {d : Diagram Unit} (hv : d.Valid) (h0 : d.chords = []) : ArrowSpace.of K o d ≠ 0 := by
  intro h
  have h1 := congrArg ((ArrowSpace.ideal K o).liftQ (ArrowSpace.augmentation K)
    (sInf_le ⟨ArrowSpace.rel_subset_ker_augmentation K o,
      ArrowSpace.stable_ker_augmentation K⟩)) h
  rw [map_zero] at h1
  change ArrowSpace.augmentation K (Finsupp.single d 1) = 0 at h1
  rw [ArrowSpace.augmentation_single, if_pos ⟨hv, hv.bare_iff.2 h0⟩] at h1
  exact one_ne_zero h1

end WFoamB
