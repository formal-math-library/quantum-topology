import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.CentralMod.Cancellation
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Gauging.SplittingMap
import Canon.Lemmas.TensorCat.WittGroup.CenterLagrangian

/-!
# Cancellation of a Drinfeld centre

Let `A` and `B` be fusion categories over an algebraically closed field of characteristic zero.

* `TensorCat.isCondensable_map`: the image of a connected étale algebra under a fully faithful
  braided linear functor is connected étale.
* `TensorCat.exists_isBraidedEquivalent_drinfeldCenter_of_centralize`: a braided fusion
  category `X` with trivial Müger centre that maps to `Z(A)` centralizing an image of `Z(B)`,
  with `FPdim X * (FPdim B)² = (FPdim A)²`, is the centre of a fusion category (Davydov, Müger,
  Nikshych and Ostrik, §5.1).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Module
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj

universe w v u u₁ u₂ v₁ v₂

noncomputable section

namespace TensorCat

section Map

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (A : C) [MonObj A]

/-- The image of a separable algebra under a monoidal functor is separable. -/
theorem isSeparableAlgebra_obj (h : IsSeparableAlgebra A) : IsSeparableAlgebra (F.obj A) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨F.map s ≫ δ F A A, ?_, ?_, ?_⟩
  · rw [Functor.obj.μ_def, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, h1,
      F.map_id]
  · have e := congrArg (fun f => Functor.LaxMonoidal.μ F A A ≫ F.map f ≫ δ F A A) h2
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at e
    simp only [Functor.obj.μ_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    exact e
  · have e := congrArg (fun f => Functor.LaxMonoidal.μ F A A ≫ F.map f ≫ δ F A A) h3
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at e
    simp only [Functor.obj.μ_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    exact e

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- The image of a connected étale algebra under a fully faithful braided linear functor is
connected étale. -/
theorem isCondensable_map [BraidedCategory C] [BraidedCategory D] (G : C ⥤ D) [G.Braided]
    [G.Additive] [G.Linear k] [G.Full] [G.Faithful] (h : IsCondensable k A) :
    IsCondensable k (G.obj A) := by
  have := h.1
  refine ⟨Gauging.isCommMonObj_map G, isSeparableAlgebra_obj G A h.2.1, ?_⟩
  let l : (𝟙_ C ⟶ A) →ₗ[k] (G.obj (𝟙_ C) ⟶ G.obj A) := G.mapLinearMap k
  have hb : Function.Bijective l := ⟨fun f g hfg => G.map_injective hfg, G.map_surjective⟩
  rw [← h.2.2, (LinearEquiv.ofBijective l hb).finrank_eq]
  exact (Linear.homCongr k (Functor.Monoidal.εIso G) (Iso.refl _)).finrank_eq

end Map

section Cancellation

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B] [IsFusion k B]

/-- **Cancellation of a Drinfeld centre.**  Let `A` and `B` be fusion categories over an
algebraically closed field of characteristic zero, `i : Z(B) ⥤ Z(A)` a braided linear functor
and `X` a braided fusion category with trivial Müger centre with a braided linear functor `j` to
`Z(A)` whose values centralize those of `i`.  If `FPdim X * (FPdim B)² = (FPdim A)²`, then `X`
is braided equivalent to the Drinfeld centre of a fusion category. -/
theorem exists_isBraidedEquivalent_drinfeldCenter_of_centralize
    (i : DrinfeldCenter B ⥤ DrinfeldCenter A) [i.Braided] [i.Additive] [i.Linear k]
    {X : Type u₁} [Category.{v₁} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
    [BraidedCategory X] [IsFusion k X] (hX : HasTrivialMugerCenter X)
    (j : X ⥤ DrinfeldCenter A) [j.Braided] [j.Additive] [j.Linear k]
    (hij : ∀ (x : X) (z : DrinfeldCenter B), Centralize (j.obj x) (i.obj z))
    (hdim : FPdimCat k X * FPdimCat k B ^ 2 = FPdimCat k A ^ 2) :
    ∃ (A' : Type (max u v)) (_ : Category.{v} A') (_ : Preadditive A') (_ : Linear k A')
      (_ : MonoidalCategory A') (_ : MonoidalPreadditive A') (_ : MonoidalLinear k A'),
      IsFusion k A' ∧ IsBraidedEquivalent k X (DrinfeldCenter A') := by
  have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZB : IsFusion k (DrinfeldCenter B) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ := IsMultitensor.rigidCategory k B
  have hMB : HasTrivialMugerCenter (DrinfeldCenter B) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  have : i.Full := full_of_hasTrivialMugerCenter k i hMB hZA.unit_end.2
  have : i.Faithful := faithful_of_monoidal k i fun h => by
    have := IsFusion.simple_unit k (DrinfeldCenter A)
    exact id_nonzero _ h
  obtain ⟨L, mL, hL, hd⟩ := exists_condensable_FPdim_sq_eq_of_center k
    (IsBraidedEquivalent.refl k (DrinfeldCenter B))
  have hiL : IsCondensable k (i.obj L) := isCondensable_map L k i hL
  have := hiL.1
  refine CentralMod.exists_isBraidedEquivalent_drinfeldCenter k (i.obj L) hiL hX j
    (fun x => hij x L) ?_
  let _ := IsLocallyFinite.toAbelian k (DrinfeldCenter A)
  have := preservesFiniteLimits_of_isSemisimple k i
  have := preservesFiniteColimits_of_isSemisimple k i
  rw [FrobeniusPerron.FPdim_map_obj k k i L, hd, DrinfeldCenter.FPdimCat_eq_sq k, hdim]

end Cancellation

end TensorCat

end
