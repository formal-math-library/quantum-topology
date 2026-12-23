/-
Schur families of module categories: connected graphs and transport along module equivalences.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.Lemmas.Semisimple.Completeness
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Schur families of semisimple module categories

Let `L : I → M` be a Hom-orthogonal family of non-zero objects with scalar endomorphisms in a
module category `M` of which every object is a finite direct sum, and let `X` act on `M`.

* `TensorCat.Ostrik.isIndecomposableModuleCategory_of_connected`: if the graph of `X` on `L` is
  connected then `M` is indecomposable.
* `TensorCat.Ostrik.exists_equiv_iso_of_isEquivalence`: an equivalence of linear categories
  carries one such family to the other, up to a bijection of the indices.
* `TensorCat.Ostrik.exists_equiv_finrank_eq`: if the equivalence is a module functor, the bijection
  keeps the graph of `X`.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ t t'

open CategoryTheory CategoryTheory.Semisimple CategoryTheory.Limits MonoidalCategory
  MonoidalLeftAction

namespace TensorCat.Ostrik

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]

open ZeroObject in
/-- A module category whose Schur family has a connected graph of `X` is indecomposable. -/
theorem isIndecomposableModuleCategory_of_connected [Preadditive C] [Linear k C]
    [MonoidalLeftAction C M] [ActionLinear k C M] [HasZeroObject M] {I : Type t} [Nonempty I]
    {L : I → M} (sL : ∀ i (f : L i ⟶ L i), ∃ r : k, f = r • 𝟙 (L i)) (nL : ∀ i, 𝟙 (L i) ≠ 0)
    (dL : ∀ Z : M, Nonempty (Decomposition L Z)) (X : C)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a b => Module.finrank k (X ⊙ₗ L a ⟶ L b) ≠ 0) i j) :
    IsIndecomposableModuleCategory C M := by
  refine CategoryTheory.MonoidalCategory.isIndecomposableModuleCategory_of_connected L (0 : M)
    (isZero_zero M) nL (fun i p hp => ?_) (fun m hm => ?_) (fun c => ?_) fun i j =>
      Relation.ReflTransGen.mono (fun a b hab => ⟨X, ?_⟩) _ _ (hconn i j)
  · obtain ⟨r, rfl⟩ := sL i p
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← sub_eq_zero,
      ← sub_smul, smul_eq_zero] at hp
    rcases mul_eq_zero.1 (show r * (r - 1) = 0 by linear_combination hp.resolve_right (nL i))
      with h | h
    · exact .inl (by rw [h, zero_smul])
    · exact .inr (by rw [sub_eq_zero.1 h, one_smul])
  · obtain ⟨D⟩ := dL m
    rw [IsZero.iff_id_eq_zero, ← D.total]
    exact Finset.sum_eq_zero fun a _ => by rw [hm _ (D.ι a), comp_zero]
  · rw [IsZero.iff_id_eq_zero, ← actionHomRight_id,
      (IsZero.iff_id_eq_zero _).1 (isZero_zero M)]
    have h := ActionLinear.actionHomRight_smul (0 : k) c (0 : (0 : M) ⟶ 0)
    rwa [zero_smul, zero_smul] at h
  · by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : Subsingleton (X ⊙ₗ L a ⟶ L b) := ⟨fun f g => (hcon f).trans (hcon g).symm⟩
    exact hab Module.finrank_zero_of_subsingleton

variable {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  {I : Type t} {L : I → M} {J : Type t'} {P : J → N}
  (oL : HomOrthogonal L) (sL : ∀ i (f : L i ⟶ L i), ∃ r : k, f = r • 𝟙 (L i))
  (nL : ∀ i, 𝟙 (L i) ≠ 0) (dL : ∀ Z : M, Nonempty (Decomposition L Z))
  (oP : HomOrthogonal P) (sP : ∀ j (f : P j ⟶ P j), ∃ r : k, f = r • 𝟙 (P j))
  (nP : ∀ j, 𝟙 (P j) ≠ 0) (dP : ∀ Z : N, Nonempty (Decomposition P Z))
  (F : M ⥤ N) [F.Additive] [F.Linear k] [F.IsEquivalence]
include oL sL nL dL oP sP nP dP

/-- A linear equivalence carries one Schur family to the other. -/
theorem exists_equiv_iso_of_isEquivalence :
    ∃ e : I ≃ J, ∀ i, Nonempty (F.obj (L i) ≅ P (e i)) := by
  have hne : ∀ i, 𝟙 (F.obj (L i)) ≠ 0 := fun i h =>
    nL i (F.map_injective (by rw [F.map_id, h, F.map_zero]))
  have hend : ∀ i (g : F.obj (L i) ⟶ F.obj (L i)), ∃ r : k, g = r • 𝟙 (F.obj (L i)) := fun i g => by
    obtain ⟨r, hr⟩ := sL i (F.preimage g)
    exact ⟨r, by rw [← F.map_preimage g, hr, F.map_smul, F.map_id]⟩
  choose e he using fun i => (dP (F.obj (L i))).some.exists_iso_of_scalarEnd (hend i) (hne i) nP
  have hinj : Function.Injective e := fun a b hab => by
    by_contra hne'
    let ψ : F.obj (L a) ≅ F.obj (L b) := (he a).some ≪≫ eqToIso (by rw [hab]) ≪≫ (he b).some.symm
    refine nL a ?_
    have := oL hne'
    rw [← (F.preimageIso ψ).hom_inv_id, Subsingleton.elim (F.preimageIso ψ).hom 0, zero_comp]
  have hsurj : Function.Surjective e := fun j => by
    let m := F.objPreimage (P j)
    let ψ : F.obj m ≅ P j := F.objObjPreimageIso (P j)
    have hm : ∀ f : m ⟶ m, ∃ r : k, f = r • 𝟙 m := fun f => by
      obtain ⟨r, hr⟩ := sP j (ψ.inv ≫ F.map f ≫ ψ.hom)
      refine ⟨r, F.map_injective ?_⟩
      rw [F.map_smul, F.map_id, ← cancel_epi ψ.inv, ← cancel_mono ψ.hom, Category.assoc, hr,
        Linear.comp_smul, Category.comp_id, Linear.smul_comp, ψ.inv_hom_id]
    have hm0 : 𝟙 m ≠ 0 := fun h => nP j (by
      rw [← ψ.inv_hom_id, ← Category.id_comp ψ.hom, ← F.map_id, h, F.map_zero, zero_comp,
        comp_zero])
    obtain ⟨i, ⟨φ⟩⟩ := (dL m).some.exists_iso_of_scalarEnd hm hm0 nL
    refine ⟨i, by_contra fun hij => nP j ?_⟩
    let χ : P (e i) ≅ P j := (he i).some.symm ≪≫ F.mapIso φ.symm ≪≫ ψ
    have := oP hij
    rw [← χ.inv_hom_id, Subsingleton.elim χ.hom 0, comp_zero]
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, he⟩

/-- A linear module equivalence carries the graph of `X` on one Schur family to that on the
other. -/
theorem exists_equiv_finrank_eq [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [F.LeftLinear C] (X : C) :
    ∃ e : I ≃ J, ∀ a b, Module.finrank k (X ⊙ₗ P (e a) ⟶ P (e b)) =
      Module.finrank k (X ⊙ₗ L a ⟶ L b) := by
  obtain ⟨e, he⟩ := exists_equiv_iso_of_isEquivalence oL sL nL dL oP sP nP dP F
  refine ⟨e, fun a b => ?_⟩
  let Φ : F.obj (X ⊙ₗ L a) ≅ X ⊙ₗ P (e a) :=
    (Functor.LeftLinear.μₗIso F X (L a)).symm ≪≫ (actionLeft N X).mapIso (he a).some
  rw [← (Linear.homCongr k Φ (he b).some).finrank_eq]
  exact (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

end TensorCat.Ostrik
