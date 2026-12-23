/-
Pointed models for minimal modular extensions of unitary pre-modular categories.
-/
import Canon.Lemmas.ModularExtension.MinimalModular
import Canon.Lemmas.TensorCat.MugerCenterDim
import Canon.Lemmas.TensorCat.VecG.Cyclic

/-!
# Pointed models: dimensions of Müger centres

* `TensorCat.VecG.globalDim_mugerCenter_eq_card`: for an abelian 3-cocycle on a finite abelian
  group all of whose lines are transparent, the Müger centre has the order of the group as
  global dimension; `TensorCat.VecG.globalDim_mugerCenter_sVec`,
  `TensorCat.VecG.globalDim_mugerCenter_one`: the cases of super vector spaces and of the
  trivial cocycle.
* `TensorCat.VecG.globalDim_cyclic25`, `TensorCat.VecG.globalDim_five`,
  `TensorCat.VecG.globalDim_sVecRep`: the values `25`, `5` and `4`.
* `TensorCat.VecG.sVecToSVecRep`: the embedding of super vector spaces as the first factor of
  the product of super vector spaces and the representations of `ℤ/2`; the change of group
  functor along it is full, and its target does not have trivial Müger centre.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

/-- If every object of the category `Vec_G^(ω,c)` of a finite abelian group over the complex
numbers is transparent, its Müger centre has the order of the group as global dimension. -/
theorem globalDim_mugerCenter_eq_card {G : Type} [CommGroup G] [Fintype G]
    (ζ : mulAbelianCocycles₃ G ℂˣ)
    (h : mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) = ⊤) :
    globalDim ℂ (mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))).FullSubcategory =
      (Fintype.card G : ℂ) := by
  rw [globalDim_mugerCenter_of_eq_top ℂ h, globalDim_eq_card]

/-- The Müger centre of the model of super vector spaces has global dimension `2`. -/
theorem globalDim_mugerCenter_sVec :
    globalDim ℂ (mugerCenter
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))).FullSubcategory = 2 := by
  rw [globalDim_mugerCenter_eq_card _ (mugerCenter_sVec ℂ)]
  simp

/-- For the trivial abelian 3-cocycle on a finite abelian group, the Müger centre has the
order of the group as global dimension. -/
theorem globalDim_mugerCenter_one (G : Type) [CommGroup G] [Fintype G] :
    globalDim ℂ (mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ G ℂˣ)))).FullSubcategory = (Fintype.card G : ℂ) :=
  globalDim_mugerCenter_eq_card _ mugerCenter_one

/-- The pointed modular category of the cyclic group of order `25` has global dimension
`25`. -/
theorem globalDim_cyclic25 :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclic25Cocycle)) = 25 := by
  rw [globalDim_eq_card]
  simp

/-- The trivially braided category of the cyclic group of order `5` has global dimension
`5`. -/
theorem globalDim_five :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ))) = 5 := by
  rw [globalDim_eq_card]
  simp

/-- The product of super vector spaces and the representations of `ℤ/2` has global dimension
`4`. -/
theorem globalDim_sVecRep :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) = 4 := by
  rw [globalDim_eq_card]
  simp

/-- The embedding of the model of super vector spaces as the first factor of the product of
super vector spaces and the representations of `ℤ/2`. -/
def sVecToSVecRep (k : Type*) [CommRing k] :
    AbelianCocycleHom (sVecCocycle k) (sVecRepCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2))
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

/-- The embedding of super vector spaces as the first factor is injective on degrees. -/
theorem sVecToSVecRep_injective (k : Type*) [CommRing k] :
    Function.Injective (sVecToSVecRep k).toMonoidHom := fun _ _ h =>
  Multiplicative.toAdd.injective (congrArg (fun p => (Multiplicative.toAdd p).1) h)

/-- The product of super vector spaces and the representations of `ℤ/2` does not have
trivial Müger centre: the line of degree `(1, 0)` is transparent. -/
theorem not_hasTrivialMugerCenter_sVecRep :
    ¬ HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) := by
  rw [hasTrivialMugerCenter_iff]
  intro h
  have h1 := h (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
    (fun _ => sVecRepCocycle_pairing _ _)
  exact absurd (congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) h1)
    (by decide)

end VecG

end TensorCat
