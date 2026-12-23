/-
Global dimensions of the pointed models, and the pointed functors used to test minimal modular
extensions by their dimension.
-/
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided

/-!
# Dimensions of the pointed models

* `TensorCat.VecG.globalDim_eq_card`: the global dimension of the category of graded vector
  spaces of a finite abelian group with an abelian 3-cocycle is the order of the group.
* `TensorCat.VecG.globalDim_sVec`, `TensorCat.VecG.globalDim_toric`,
  `TensorCat.VecG.globalDim_threeFermion`, `TensorCat.VecG.globalDim_unit`: the values `2`, `4`,
  `4`, `1` for super vector spaces, the toric code, the three fermion category and vector spaces.
* `TensorCat.VecG.twoToToric`: the trivial homomorphism from the group with two elements to
  `ℤ/2 × ℤ/2`, compatible with the trivial cocycle and the cocycle of the toric code; the
  change of group functor along it is faithful and not full
  (`TensorCat.VecG.not_full_pushforward_twoToToric`).
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

/-- The global dimension of the category `Vec_G^(ω,c)` of a finite abelian group over an
algebraically closed field of characteristic zero is the order of the group. -/
theorem globalDim_eq_card {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v}
    [CommGroup G] [Fintype G] (ζ : mulAbelianCocycles₃ G kˣ) :
    globalDim k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) = (Fintype.card G : k) := by
  rw [(isPremodular_twist ζ).2.globalDim_eq_premodularDim k, premodularDim_twist,
    Nat.card_eq_fintype_card]

/-- The model of super vector spaces has global dimension `2`. -/
theorem globalDim_sVec :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) = 2 := by
  rw [globalDim_eq_card]
  simp

/-- The toric code has global dimension `4`. -/
theorem globalDim_toric :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) = 4 := by
  rw [globalDim_eq_card]
  simp

/-- The three fermion category has global dimension `4`. -/
theorem globalDim_threeFermion :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))) = 4 := by
  rw [globalDim_eq_card]
  simp

/-- Vector spaces, the graded vector spaces of the trivial group, have global dimension `1`. -/
theorem globalDim_unit :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ Unit ℂˣ))) = 1 := by
  rw [globalDim_eq_card]
  simp

/-- The `ℤ/2`-graded vector spaces with trivial braiding have global dimension `2`. -/
theorem globalDim_two :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) = 2 := by
  rw [globalDim_eq_card]
  simp

/-- The trivial homomorphism from the group with two elements to `ℤ/2 × ℤ/2`; it is compatible
with the trivial abelian 3-cocycle and the cocycle of the toric code. -/
def twoToToric :
    AbelianCocycleHom (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) (toricCocycle ℂ) where
  toMonoidHom := 1
  map_cocycle _ _ _ := (toricCocycle ℂ).2.1.map_one_one_one
  map_braid _ _ := (toricCocycle ℂ).2.quad_one

/-- Sending both lines of the `ℤ/2`-graded vector spaces to the unit object of the toric code
is not a full functor: the two lines have no non-zero morphism between them, and their images
are equal. -/
theorem not_full_pushforward_twoToToric : ¬ (pushforward twoToToric.toCocycleHom).Full := by
  intro h
  obtain ⟨f, hf⟩ := (pushforward twoToToric.toCocycleHom).map_surjective
    (X := single ℂ _ (Multiplicative.ofAdd (0 : ZMod 2)))
    (Y := single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) (𝟙 (single ℂ _ 1))
  rw [single_hom_eq_zero (by decide) f, Functor.map_zero] at hf
  exact id_single_ne_zero _ hf.symm

end VecG

end TensorCat
