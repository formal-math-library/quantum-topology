import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries
import Canon.Lemmas.StableHomotopy.BasedSetModel
import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule

/-!
# The integers as a module over themselves, in the model of based sets

Lemmas for the tests of the relative smash product of modules over an S-algebra.

* `CoordinateFree.LSmashStructure.SAlgebra.selfRightMod`: an S-algebra as a right module over
  itself.
* `CoordinateFree.LSmashStructure.SAlgebra.isSModule_relSmash_rightMod`: the coequalizer
  `relSmash M N` of `𝕃`-spectra is an S-module.
* `BasedSetModel.existsUnique_intMul_comp_eq`: in the model of based sets the product `ℤ ∧ ℤ → ℤ`
  is a coequalizer of the two maps `ℤ ∧ ℤ ∧ ℤ ⇉ ℤ ∧ ℤ` that multiply the first two and the last two
  factors.
-/

universe u v

open CategoryTheory Limits

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

namespace LSmashStructure

namespace SAlgebra

/-- An S-algebra `R` as a right module over itself, acting by its product. -/
def selfRightMod (R : L.SAlgebra) : R.RightMod where
  carrier := R.carrier.obj
  ract := R.mul
  ract_assoc := R.mul_assoc
  ract_unit := R.mul_unit
  isSModule := R.carrier.property

/-- The coequalizer `relSmash M N`, formed among `𝕃`-spectra, is an S-module. -/
theorem isSModule_relSmash_rightMod [HasCoequalizers 𝕃.Algebra] {R : L.SAlgebra}
    (M : R.RightMod) (N : R.Mod) : L.IsSModule (relSmash M N) :=
  isSModule_of_isColimit_cofork (colimit.cocone (parallelPair _ _)) (colimit.isColimit _)
    (L.isSModule_smash (L.isSModule_smash M.isSModule _) _) (L.isSModule_smash M.isSModule _)

end SAlgebra

end LSmashStructure

end CoordinateFree

namespace BasedSetModel

open CoordinateFree

/-- The integers as a right module over themselves, in the model of based sets. -/
noncomputable abbrev intRight : intSAlgebra.RightMod := intSAlgebra.selfRightMod

/-- The integers as a left module over themselves, in the model of based sets. -/
noncomputable abbrev intLeft : intSAlgebra.Mod := pointedSmash.selfRModule intSAlgebra

/-- In the model of based sets, a map out of `ℤ ∧ ℤ` that has the same composite with the product
of the first two and with the product of the last two factors of `ℤ ∧ ℤ ∧ ℤ` takes `(a, b)` to its
value at `(1, ab)`. -/
theorem fn_eq_fn_one_mul {W : Alg} (k : smObj intAlg intAlg ⟶ W)
    (hk : (pointedSmash.smash.map intMul).app intAlg ≫ k =
      (pointedSmash.assoc intAlg intAlg intAlg).hom ≫
        (pointedSmash.smash.obj intAlg).map intMul ≫ k) (a b : Pt intAlg) :
    fn k (some (a, b)) = fn k (some (intOne, ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩)) := by
  have h := congrArg
    (fun φ => fn φ (some (⟨some (intOne, a), Option.some_ne_none _⟩, b))) hk
  change fn k (pair (ofCar (M := intAlg) (intOne.1 * a.1)) (ofCar (M := intAlg) b.1)) =
    fn k (pair (ofCar (M := intAlg) intOne.1) (ofCar (M := intAlg) (a.1 * b.1))) at h
  rw [ofCar_int _ (mul_ne_zero intOne.2 a.2), ofCar_int _ (mul_ne_zero a.2 b.2), ofCar_val,
    ofCar_val, pair_some, pair_some] at h
  rw [← h]
  exact congrArg (fun x : Pt intAlg => fn k (some (x, b))) (Subtype.ext (one_mul a.1).symm)

/-- In the model of based sets the product `ℤ ∧ ℤ → ℤ` is a coequalizer of the two maps
`ℤ ∧ ℤ ∧ ℤ ⇉ ℤ ∧ ℤ` multiplying the first two and the last two factors: a map out of `ℤ ∧ ℤ` with
the same composite with both factors through the product in exactly one way. -/
theorem existsUnique_intMul_comp_eq {W : Alg} (k : smObj intAlg intAlg ⟶ W)
    (hk : (pointedSmash.smash.map intMul).app intAlg ≫ k =
      (pointedSmash.assoc intAlg intAlg intAlg).hom ≫
        (pointedSmash.smash.obj intAlg).map intMul ≫ k) :
    ∃! g : intAlg ⟶ W, intMul ≫ g = k := by
  refine ⟨ofMk W (fun n : ℤ => if h : n = 0 then pt W else fn k (some (intOne, ⟨n, h⟩)))
    (dif_pos rfl), hom_ext' fun x => ?_, fun g hg => hom_ext' fun n => ?_⟩
  · rcases x with _ | ⟨a, b⟩
    · change (if h : (0 : ℤ) = 0 then pt W else fn k (some (intOne, ⟨0, h⟩))) = fn k none
      rw [dif_pos rfl]
      exact (fn_base k).symm
    · change (if h : a.1 * b.1 = 0 then pt W else fn k (some (intOne, ⟨a.1 * b.1, h⟩))) =
        fn k (some (a, b))
      rw [dif_neg (mul_ne_zero a.2 b.2)]
      exact (fn_eq_fn_one_mul k hk a b).symm
  · change fn g n = if h : n = 0 then pt W else fn k (some (intOne, ⟨n, h⟩))
    by_cases h : n = 0
    · rw [dif_pos h, h]
      exact fn_base g
    · rw [dif_neg h, ← hg]
      exact congrArg (fn g) (one_mul n).symm

end BasedSetModel
