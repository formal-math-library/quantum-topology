import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOver
import Canon.Lemmas.FusionFieldTheory.FullFaithfulAdditive
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.StandardForms.GaloisSignature

/-!
# Fusion categories over a symmetric fusion category, bundled and official

A bundled fusion category over `E` is a fusion category `A` with a full and faithful braided functor
from `E` to the Drinfeld centre of `A`. The official notion asks in addition that the functor be
linear and that it stay full when the half-braidings are forgotten. So it is the special case of the
bundled notion in which these two conditions hold.

## Main results

* `SharedLemmas.exists_centreData_eq_iff`: the bundled fusion categories over `E` among the braided
  functors to the official centre.
* `SharedLemmas.isFusionOver_iff`: the official ones are the bundled ones whose functor is linear and
  stays full.
-/

open CategoryTheory Limits MonoidalCategory TensorCat StandardForms.GaloisSignature

namespace SharedLemmas

universe w v u v₁ u₁

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A fusion category with bundled classes is one in the official sense. -/
theorem isFusion_of_isFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [h : IsFusionCategory k C] : IsFusion k C := by
  obtain ⟨m, R, hR⟩ := h.exists_simple_representatives
  refine SemisimpleAbelian.isFusion_of_schur k (fun X : C => Simple X)
    (fun _ _ _ => isIso_of_hom_simple) (fun S T _ _ => h.finiteDimensional_hom S T) (fun X => ?_) R
    (fun A hA => .inr (hR A hA)) ⟨inferInstance⟩ inferInstance inferInstance ?_
  · obtain ⟨n, S, hS, he⟩ := h.exists_iso_biproduct_simple X
    exact ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, he⟩
  · have : Module.Finite k (End (𝟙_ C)) := h.finiteDimensional_hom _ _
    exact bijective_algebraMap_of_linearEquiv (.ofFinrankEq k (End (𝟙_ C))
      ((Module.finrank_self k).trans h.finrank_end_tensorUnit.symm))

/-- For a symmetric source, a functor that is braided for the official braiding of the Drinfeld
centre is braided for the reverse braiding. -/
theorem map_braiding_reverse {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
    [SymmetricCategory E] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (s : E ⥤ DrinfeldCenter C) [s.Braided] (X Y : E) :
    Functor.LaxMonoidal.μ s X Y ≫ s.map (β_ X Y).hom =
      (β_ (s.obj Y) (s.obj X)).inv ≫ Functor.LaxMonoidal.μ s Y X := by
  rw [← cancel_mono (s.map (β_ Y X).hom), Category.assoc, Category.assoc,
    Functor.LaxBraided.braided, Iso.inv_hom_id_assoc, ← s.map_comp, SymmetricCategory.symmetry,
    s.map_id, Category.comp_id]

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Abelian E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E]
  [IsFusionCategory k E] [SymmetricCategory E]

/-- The data of a bundled fusion category over `E`, read in the official Drinfeld centre: the fusion
category and the braided functor from `E` to its centre. -/
noncomputable def centreData (B : FusionCatOver.{w, v, u, v₁, u₁} k E) :
    (A : FusionCat.{w, v, u} k) × (s : E ⥤ DrinfeldCenter A.carrier) × s.Braided :=
  ⟨B.toFusionCat, B.T.toFunctor,
    letI : Functor.Monoidal (D := DrinfeldCenter B.carrier) B.T.toFunctor := B.T.braided.toMonoidal
    { braided := B.T_braided_default }⟩

/-- A bundled fusion category over `E` is determined by its data in the official centre. -/
theorem centreData_injective :
    Function.Injective (centreData : FusionCatOver.{w, v, u, v₁, u₁} k E → _) := by
  rintro ⟨A, ⟨T, hT⟩, _, _⟩ ⟨A', ⟨T', hT'⟩, _, _⟩ h
  cases hT
  cases hT'
  cases h
  rfl

/-- The data of the bundled fusion categories over `E` are the fusion categories with a full and
faithful braided functor from `E` to the official centre. -/
theorem exists_centreData_eq_iff (A : FusionCat.{w, v, u} k) (s : E ⥤ DrinfeldCenter A.carrier)
    [hs : s.Braided] :
    (∃ B : FusionCatOver k E, centreData B = ⟨A, s, hs⟩) ↔ s.Full ∧ s.Faithful := by
  constructor
  · rintro ⟨B, hB⟩
    cases hB
    exact ⟨B.full, B.faithful⟩
  · rintro ⟨hf, hff⟩
    exact ⟨{ toFusionCat := A
             T := ⟨s, @Functor.Braided.mk _ _ _ _ _ _ _ (reverseBraiding (Center A.carrier)) s
               hs.toMonoidal (map_braiding_reverse s)⟩
             full := hf
             faithful := hff }, rfl⟩

/-- A fusion category `A` with a braided functor from `E` to its Drinfeld centre is an official
fusion category over `E` exactly when it is a bundled one and the functor, followed by the forgetful
functor to `A`, is linear and full. -/
theorem isFusionOver_iff (A : FusionCat.{w, v, u} k) (s : E ⥤ DrinfeldCenter A.carrier)
    [hs : s.Braided] :
    IsFusionOver k s ↔ (∃ B : FusionCatOver k E, centreData B = ⟨A, s, hs⟩) ∧
      (s ⋙ DrinfeldCenter.forget A.carrier).Linear k ∧
        (s ⋙ DrinfeldCenter.forget A.carrier).Full := by
  rw [exists_centreData_eq_iff]
  constructor
  · rintro ⟨_, _, _, _, hf, _⟩
    exact ⟨⟨Functor.Full.of_comp_faithful s (DrinfeldCenter.forget A.carrier),
      Functor.Faithful.of_comp s (DrinfeldCenter.forget A.carrier)⟩, inferInstance, hf⟩
  · rintro ⟨⟨_, _⟩, hl, hf⟩
    exact ⟨isFusion_of_isFusionCategory k E, isFusion_of_isFusionCategory k A.carrier,
      s.additive_of_full_of_faithful, ⟨fun f r => DrinfeldCenter.hom_ext (hl.map_smul f r)⟩, hf,
      inferInstance⟩

end SharedLemmas
