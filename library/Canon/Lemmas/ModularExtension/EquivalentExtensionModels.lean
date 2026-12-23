import Canon.Lemmas.TensorCat.VecG.Cyclic
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.Unitary

/-!
# Pointed extensions that are close to equivalent

Two pairs of pointed extensions for the tests of equivalence of extensions.

* The toric code and the three fermion category have the same objects, tensor product and
  associator.  The identity of `ℤ/2 × ℤ/2` gives a linear monoidal equivalence between them,
  `TensorCat.VecG.toricToThreeFermion`, which carries the diagonal embedding of super vector
  spaces in the first to the diagonal embedding in the second
  (`TensorCat.VecG.toricToThreeFermionIso`, a monoidal natural isomorphism).  It is not
  braided.
* In the pointed modular category of the cyclic group of order `25`, the embeddings
  `j ↦ 5 j` and `j ↦ 10 j` of the cyclic group of order `5` have the same image
  (`TensorCat.VecG.essImage_rep5To25_two_obj_rep5To25_one`).
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology

/-- The identity of `ℤ/2 × ℤ/2`, compatible with the trivial associators of the toric code
and of the three fermion category, but not with their braidings. -/
def toricToThreeFermion :
    CocycleHom (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
      (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)) where
  toMonoidHom := MonoidHom.id _
  map_cocycle _ _ _ := rfl

/-- The change of group functor along the identity of `ℤ/2 × ℤ/2`, from the toric code to
the three fermion category, is an equivalence of categories. -/
theorem pushforward_toricToThreeFermion_isEquivalence :
    (pushforward toricToThreeFermion).IsEquivalence :=
  pushforward_isEquivalence _ Function.bijective_id

/-- The diagonal embedding of super vector spaces in the toric code, followed by the identity
of `ℤ/2 × ℤ/2`, is the diagonal embedding in the three fermion category. -/
def toricToThreeFermionIso :
    pushforward (sVecToToric ℂ).toCocycleHom ⋙ pushforward toricToThreeFermion ≅
      pushforward (sVecToThreeFermion ℂ).toCocycleHom :=
  Iso.refl _

/-- The isomorphism `toricToThreeFermionIso` is a monoidal natural transformation. -/
theorem isMonoidal_toricToThreeFermionIso :
    NatTrans.IsMonoidal toricToThreeFermionIso.hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε]
    change ((pushε toricToThreeFermion).hom ≫
      pushMap _ toricToThreeFermion.toMonoidHom (pushε (sVecToToric ℂ).toCocycleHom).hom) ≫
        𝟙 _ = (pushε (sVecToThreeFermion ℂ).toCocycleHom).hom
    rw [Category.comp_id, pushε_hom_eq, pushε_hom_eq, pushε_hom_eq, pushMap_mono,
      mono_comp_mono]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ]
    change ((pushμ toricToThreeFermion _ _).hom ≫
      pushMap _ toricToThreeFermion.toMonoidHom
        (pushμ (sVecToToric ℂ).toCocycleHom X Y).hom) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (pushμ (sVecToThreeFermion ℂ).toCocycleHom X Y).hom
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, pushμ_hom_eq,
      pushμ_hom_eq, pushμ_hom_eq, pushMap_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- In the pointed modular category of the cyclic group of order `25`, the image of every
object under the embedding `j ↦ 5 j` of the cyclic group of order `5` lies in the image of
the embedding `j ↦ 10 j`: the two embeddings have the same image. -/
theorem essImage_rep5To25_two_obj_rep5To25_one
    (X : VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ))) :
    (pushforward (rep5To25 2).toCocycleHom).essImage
      ((pushforward (rep5To25 1).toCocycleHom).obj X) := by
  have key : ∀ j : ZMod 5, (2 : ZMod 25) * fiveHom (3 * j) = 1 * fiveHom j := by decide
  exact (essImage_pushforward_iff (rep5To25 2).toCocycleHom _).2 fun i =>
    ⟨Multiplicative.ofAdd (3 * (X.deg i).toAdd), congrArg Multiplicative.ofAdd (key _)⟩

end VecG

end TensorCat
