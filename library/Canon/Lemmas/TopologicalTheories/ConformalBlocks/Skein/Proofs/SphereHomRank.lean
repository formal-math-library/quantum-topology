/-
The invariants of words of one and two label objects of the skein category at level K.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Category
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Pairing

/-!
# Invariants of short words

In a fusion category a word of one simple object has an invariant only for the unit, and a word of
two only for dual objects, and then a line of them.  So it is with the objects of the labels in
the category of the skein modular functor: these are the dimensions of the spheres with one and
with two marked points.

## Main results

* `FarTopology.ConformalBlocks.Skein.finrank_unit_word`, `finrank_unit_pair`: fusion categories.
* `FarTopology.ConformalBlocks.Skein.finrank_colour_word`: the labels at level `K`.
-/

open CategoryTheory MonoidalCategory
open TensorCat (IsFusion IsLocallyFinite tensorWord)

noncomputable section

universe v u

namespace FarTopology.ConformalBlocks.Skein

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Classes with isomorphic representatives are equal. -/
theorem eq_of_out_iso {a b : TensorCat.SimpleClass C} (i : a.out ≅ b.out) : a = b := by
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  exact Quotient.sound ⟨i⟩

open Classical in
omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The morphisms between representatives. -/
theorem finrank_out_hom (a b : TensorCat.SimpleClass C) :
    Module.finrank ℂ (a.out ⟶ b.out) = if a = b then 1 else 0 :=
  TensorCat.SimpleClass.finrank_hom_out ℂ
    (fun X _ f => by
      obtain ⟨c, hc⟩ :=
        TensorCat.exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ X) f
      exact ⟨c, hc.symm⟩) a b

open Classical in
omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A word of one simple letter.** -/
theorem finrank_unit_word (X : C) (p : TensorCat.SimpleClass C) (i : p.out ≅ X)
    (u : TensorCat.SimpleClass C) (j : u.out ≅ 𝟙_ C) :
    Module.finrank ℂ (𝟙_ C ⟶ tensorWord [X]) = if u = p then 1 else 0 := by
  rw [← finrank_out_hom]
  exact (Linear.homCongr ℂ j.symm (ρ_ X ≪≫ i.symm)).finrank_eq

open Classical in
/-- **A word of two simple letters.** -/
theorem finrank_unit_pair {X Y : C} {p q : TensorCat.SimpleClass C} (i : p.out ≅ X)
    (j : q.out ≅ Y) :
    Module.finrank ℂ (𝟙_ C ⟶ tensorWord [X, Y]) =
      if TensorCat.SimpleClass.dual ℂ p = q then 1 else 0 := by
  rw [← finrank_out_hom, ← (BordismPresentation.ModularFunctor.pairWordEquiv p q).finrank_eq]
  exact (Linear.homCongr ℂ (Iso.refl _)
    (i.symm ⊗ᵢ (whiskerRightIso j.symm (𝟙_ C)))).finrank_eq

section Level

open Homfly

variable {N K : ℕ}

open Classical in
/-- The spaces of the spheres with one and with two points. -/
theorem finrank_colour_word (hN : 2 ≤ N) (hK : 1 ≤ K) (a b : LevelLabel hN K) :
    Module.finrank ℂ (𝟙_ (TensorCat.additiveCompletion
        (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))) ⟶
        tensorWord [(TensorCat.additiveCompletion.embedding
          (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
            (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram)]) =
        (if a = ModularFunctor.LabelSet.one then 1 else 0) ∧
      Module.finrank ℂ (𝟙_ (TensorCat.additiveCompletion
        (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))) ⟶
        tensorWord [(TensorCat.additiveCompletion.embedding
          (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
            (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram),
          (TensorCat.additiveCompletion.embedding
          (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
            (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) b.diagram)]) =
        if a = ModularFunctor.LabelSet.dual b then 1 else 0 := by
  have hmod := isModular_level hN hK
  have := hmod.1.1
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := TensorCat.additiveCompletion
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)))
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := TensorCat.additiveCompletion
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)))
  obtain ⟨e, he⟩ := exists_simpleClassEquiv_level hN hK
  let i := fun c => (he c).some
  obtain ⟨u⟩ := nonempty_colour_one_iso_unit hN hK
  refine ⟨?_, ?_⟩
  · rw [finrank_unit_word _ (e a) (i a) (e _) (i _ ≪≫ u)]
    simp only [e.injective.eq_iff, eq_comm]
  · obtain ⟨d⟩ := nonempty_colour_iso_dual hN hK (ModularFunctor.LabelSet.dual a)
    rw [ModularFunctor.LabelSet.dual_dual] at d
    have hd : TensorCat.SimpleClass.dual ℂ (e a) = e (ModularFunctor.LabelSet.dual a) :=
      eq_of_out_iso ((BordismPresentation.ModularFunctor.dualOutIso (e a)).symm ≪≫
        ⟨(i a).invᘁ, (i a).homᘁ,
          by rw [← comp_rightAdjointMate, (i a).hom_inv_id, rightAdjointMate_id],
          by rw [← comp_rightAdjointMate, (i a).inv_hom_id, rightAdjointMate_id]⟩ ≪≫
            d.symm ≪≫ (i _).symm)
    rw [finrank_unit_pair (i a) (i b), hd]
    simp only [e.injective.eq_iff]
    exact if_congr ⟨fun h => by rw [← h, ModularFunctor.LabelSet.dual_dual],
      fun h => by rw [h, ModularFunctor.LabelSet.dual_dual]⟩ rfl rfl

end Level

end FarTopology.ConformalBlocks.Skein

end
