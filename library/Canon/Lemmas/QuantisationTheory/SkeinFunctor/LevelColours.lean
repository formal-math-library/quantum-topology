/-
The colours of the labels in Blanchet's category of SU(N) at level K.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.LabelDiagram
import Canon.Lemmas.Homfly.SUNSkein.YoungObjects

/-!
# The colours of the skein modular functor

At the parameters of level `K` the objects of the labels are scalar-simple, pairwise
non-isomorphic, and each is isomorphic to the dual of the object of the dual label, so that the
label isomorphisms of Turaev's construction exist.

## Main results

* `QuantisationTheory.SkeinFunctor.isSimpleObject_levelColour`: the colours are scalar-simple.
* `QuantisationTheory.SkeinFunctor.eq_of_iso_levelColour`: distinct labels have distinct colours.
* `QuantisationTheory.SkeinFunctor.nonempty_levelColour_iso_dual`: the label isomorphisms exist.
-/

open CategoryTheory FarTopology.ConformalBlocks Homfly MonoidalCategory
open ModularFunctor (LabelSet)

noncomputable section

namespace QuantisationTheory.SkeinFunctor

variable {N K : ℕ}

/-- The object of a label in the completed category. -/
abbrev levelColour {hN : 2 ≤ N} (a : LevelLabel hN K) :
    TensorCat.additiveCompletion
      (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)) :=
  (TensorCat.additiveCompletion.embedding
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
      (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram)

/-- The framing parameter is a primitive root of order `2N(N+K)`, and its `N`th power is the
inverse of the quantum parameter. -/
theorem isPrimitiveRoot_levelFraming (hN : 2 ≤ N) (K : ℕ) :
    IsPrimitiveRoot (levelFraming N K) (2 * N * (N + K)) ∧
      levelFraming N K ^ N = (levelParameter N K)⁻¹ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNK0 : (N : ℂ) + K ≠ 0 := by exact_mod_cast (show N + K ≠ 0 by omega)
  refine ⟨IsPrimitiveRoot.coe_units_iff.1 ?_, Units.ext ?_⟩
  · have h := (Complex.isPrimitiveRoot_exp (2 * N * (N + K))
      (Nat.mul_pos (by omega) (by omega)).ne').inv
    rwa [← Complex.exp_neg, show -(2 * (Real.pi : ℂ) * Complex.I / ↑(2 * N * (N + K))) =
      -((Real.pi : ℂ) * Complex.I) / (N * (N + K)) by push_cast; field_simp] at h
  · simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, levelFraming, levelParameter,
      Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    field_simp

/-- **The colour of a label is scalar-simple.** -/
theorem isSimpleObject_levelColour {hN : 2 ≤ N} (hK : 1 ≤ K) (a : LevelLabel hN K) :
    IsSimpleObject ℂ (levelColour a) := by
  obtain ⟨hx, hxs⟩ := isPrimitiveRoot_levelFraming hN K
  obtain ⟨hne, hsc⟩ :=
    SUNSkeinCategory.exists_smul_id_young hN hK hxs hx a.diagram_admissible
  let E := TensorCat.additiveCompletion.embedding
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))
  have : E.Full := inferInstanceAs (Mat_.embedding _).Full
  have : E.Faithful := inferInstanceAs (Mat_.embedding _).Faithful
  have : E.Additive := inferInstanceAs (Mat_.embedding _).Additive
  have : E.Linear ℂ := { map_smul := fun _ _ => Mat_.hom_ext _ _ fun _ _ => rfl }
  have hne' : 𝟙 (levelColour a) ≠ 0 := fun h =>
    hne (E.map_injective ((E.map_id _).trans (h.trans (E.map_zero _ _).symm)))
  refine ⟨fun c d h => ?_, fun f => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_eq_zero,
      ← sub_smul] at h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hne')
  · obtain ⟨g, hg⟩ := E.map_surjective f
    obtain ⟨c, rfl⟩ := hsc g
    exact ⟨c, (Algebra.algebraMap_eq_smul_one (A := End (levelColour a)) c).trans
      ((by rw [E.map_smul, E.map_id]; rfl :
        (c • (1 : End (levelColour a))) = E.map (c • 𝟙 _)).trans hg)⟩

/-- **Labels with isomorphic colours are equal.** -/
theorem eq_of_iso_levelColour {hN : 2 ≤ N} (hK : 1 ≤ K) {a b : LevelLabel hN K}
    (i : levelColour a ≅ levelColour b) : a = b := by
  obtain ⟨hx, hxs⟩ := isPrimitiveRoot_levelFraming hN K
  let E := TensorCat.additiveCompletion.embedding
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))
  have : E.Full := inferInstanceAs (Mat_.embedding _).Full
  have : E.Additive := inferInstanceAs (Mat_.embedding _).Additive
  refine LevelLabel.diagram_injective (by_contra fun hne => ?_)
  obtain ⟨f, hf⟩ := E.map_surjective i.hom
  rw [SUNSkeinCategory.young_hom_eq_zero hN hK hxs hx a.diagram_admissible b.diagram_admissible
    hne f, E.map_zero] at hf
  have h1 : 𝟙 (levelColour a) = 0 := by rw [← i.hom_inv_id, ← hf, Limits.zero_comp]
  obtain ⟨h2, -⟩ := isSimpleObject_levelColour hK a
  exact zero_ne_one (α := ℂ) (h2 (by rw [map_zero, map_one, End.one_def]; exact h1.symm))

/-- **Each colour is isomorphic to the dual of the colour of the dual label.** -/
theorem nonempty_levelColour_iso_dual {hN : 2 ≤ N} (hK : 1 ≤ K) (a : LevelLabel hN K) :
    Nonempty (levelColour a ≅ (levelColour (LabelSet.dual a))ᘁ) := by
  obtain ⟨hx, hxs⟩ := isPrimitiveRoot_levelFraming hN K
  obtain ⟨i⟩ := SUNSkeinCategory.nonempty_dual_young_iso hN hK hxs hx
    (LabelSet.dual a).diagram_admissible
  rw [← LevelLabel.diagram_dual_eq_sunDual, LabelSet.dual_dual] at i
  exact ⟨(TensorCat.additiveCompletion.embedding
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).mapIso i.symm⟩

end QuantisationTheory.SkeinFunctor

end
