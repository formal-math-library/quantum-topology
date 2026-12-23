import Canon.Lemmas.ModularExtension.LineAlgModule
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.VecG.Colimits
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# Local modules of the diagonal algebra in the Deligne square of super vector spaces

In the matrix model, the Deligne square of super vector spaces is the category of
`ℤ/2 × ℤ/2`-graded vector spaces, and the diagonal algebra is `A = δ_(0, 0) ⊕ δ_(1, 1)`.  The
first factor `{(a, 0)}` of the grading group meets each coset of `{(0, 0), (1, 1)}` once, so
every local `A`-module is free on an object of the first factor, and the free module functor
`c ↦ (c ⊠ 𝟙) ⊗ A` is an equivalence from super vector spaces to the local `A`-modules.
-/

universe u

open CategoryTheory MonoidalCategory CategoryTheory.Limits groupCohomology

open scoped MonObj

namespace TensorCat

namespace VecG

/-- The first factor of `ℤ/2 × ℤ/2` consists of the elements with second coordinate zero. -/
theorem mem_range_sVecSqFst_iff (g : Multiplicative (ZMod 2 × ZMod 2)) :
    g ∈ Set.range sVecSqFst.toMonoidHom ↔ g.toAdd.2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨Multiplicative.ofAdd g.toAdd.1, congrArg Multiplicative.ofAdd (Prod.ext rfl h.symm)⟩

/-- The first factor of `ℤ/2 × ℤ/2` meets each coset of the diagonal subgroup once. -/
theorem mul_sVecSqDiag_mem_range_sVecSqFst_iff (g : Multiplicative (ZMod 2 × ZMod 2)) :
    g * sVecSqDiag ∈ Set.range sVecSqFst.toMonoidHom ↔
      g ∉ Set.range sVecSqFst.toMonoidHom := by
  rw [mem_range_sVecSqFst_iff, mem_range_sVecSqFst_iff]
  have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
  exact h g.toAdd.2

/-- The embedding of the first factor of `ℤ/2 × ℤ/2` is injective. -/
theorem sVecSqFst_injective : Function.Injective sVecSqFst.toMonoidHom := fun _ _ h =>
  congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => Multiplicative.ofAdd p.toAdd.1) h

/-- The free module functor on the first factor of the Deligne square of super vector spaces
is an equivalence onto the local modules of the diagonal algebra. -/
theorem isEquivalence_freeFunctor_sVecSqFst :
    (LocalMod.freeFunctor (A := sVecSqAlg) (pushforward sVecSqFst.toCocycleHom)
      (fun _ => centralize_sVecSq _ _)).IsEquivalence := by
  have hFF := LocalMod.freeFunctor_full_and_faithful (A := sVecSqAlg)
    (pushforward sVecSqFst.toCocycleHom) (fun _ => centralize_sVecSq _ _)
    (existsUnique_pushforward_map_comp_unit (ζ := sVecSqCocycle) (x := sVecSqDiag)
      sVecSqFst.toCocycleHom (fun _ _ _ => rfl) rfl sVecSqFst_injective
      (fun h hmem => (mul_sVecSqDiag_mem_range_sVecSqFst_iff _).1 hmem ⟨h, rfl⟩))
  have hE := LocalMod.freeFunctor_essSurj (A := sVecSqAlg)
    (pushforward sVecSqFst.toCocycleHom) (fun _ => centralize_sVecSq _ _)
    (exists_isIso_pushforward_whiskerRight_comp_act (ζ := sVecSqCocycle) (x := sVecSqDiag)
      sVecSqFst.toCocycleHom (fun _ _ _ => rfl) sVecSqDiag_mul_self rfl rfl
      mul_sVecSqDiag_mem_range_sVecSqFst_iff)
  exact { faithful := hFF.2, full := hFF.1, essSurj := hE }

/-- The free module functor `c ↦ (c ⊠ 𝟙) ⊗ A` is an equivalence from super vector spaces onto
the local modules of the diagonal algebra `A` of their Deligne square. -/
theorem isEquivalence_freeFunctor_sVecSqT :
    (LocalMod.freeFunctor (A := sVecSqAlg)
      (Functor.prod' (𝟭 SVecModel) ((Functor.const SVecModel).obj (𝟙_ SVecModel)) ⋙ sVecSqT)
      (fun _ => centralize_sVecSq _ _)).IsEquivalence := by
  have := isEquivalence_freeFunctor_sVecSqFst
  have e := LocalMod.freeFunctorMapIso (A := sVecSqAlg)
    (G := pushforward sVecSqFst.toCocycleHom)
    (G' := Functor.prod' (𝟭 SVecModel) ((Functor.const SVecModel).obj (𝟙_ SVecModel)) ⋙
      sVecSqT)
    (fun _ => centralize_sVecSq _ _) (fun _ => centralize_sVecSq _ _) sVecSqTUnitIso.symm
  exact Functor.isEquivalence_of_iso e

/-- The inverse of the equivalence from the matrix model to super vector spaces sends the
fermion to the odd line. -/
theorem nonempty_inv_toSVec_fermion_iso :
    Nonempty ((toSVec (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).inv.obj SVec.fermion ≅
      single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 1)) := by
  obtain ⟨e⟩ := nonempty_toSVec_single_iso_fermion
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
  exact ⟨(toSVec (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).inv.mapIso e.symm ≪≫
    ((toSVec (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).asEquivalence.unitIso.app _).symm⟩

/-- The diagonal algebra is a direct sum of the unit object and the external product of the
odd line with the image of the fermion. -/
theorem exists_binaryBicone_sVecSqAlg_fermion :
    ∃ b : BinaryBicone (𝟙_ SVecSq) (sVecSqT.obj
        (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 1),
          (toSVec (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).inv.obj SVec.fermion)),
      Nonempty b.IsBilimit ∧ Nonempty (sVecSqAlg ≅ b.pt) := by
  obtain ⟨e⟩ := nonempty_inv_toSVec_fermion_iso
  exact exists_binaryBicone_sVecSqAlg
    (sVecSqT.mapIso (Iso.prod (Iso.refl _) e) ≪≫ sVecSqTSingleIso 1 1)

end VecG

end TensorCat
