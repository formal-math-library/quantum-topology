import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Lemmas.TensorCat.VecG.MatrixConjugate
import Canon.Lemmas.TensorTower.Lattice
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The tower of `ℂⁿ` in the matrix model and the infinite tensor power of `M_n(ℂ)`

The `j`-fold product `selfObj (std n) (std n) j` of the object `ℂⁿ` of the matrix model of
Hilbert spaces has the configurations of the sites `0, …, j - 1` as a basis, so its
endomorphisms are the local algebra of these sites in the infinite tensor power of `M_n(ℂ)`.

* `TensorCat.MatHilb.objIdx n j`: the basis of the `j`-fold product, as configurations.
* `TensorCat.MatHilb.towerHom n j`: the resulting embedding of the endomorphism algebra of the
  `j`-fold product into `TensorTower n`.
-/

namespace TensorCat

namespace MatHilb

open CategoryTheory MonoidalCategory TensorTower

/-- The matrix of an endomorphism, transposed, as a homomorphism of algebras: composition of
morphisms `f ≫ g` is the product of matrices `mat f * mat g`, while the product of
endomorphisms is composition in the other order. -/
def endMatrix (P : MatHilb) : End P →ₐ[ℂ] Matrix P.ι P.ι ℂ where
  toFun f := (VecG.mat f).transpose
  map_one' := by
    change (VecG.mat (𝟙 P)).transpose = 1
    rw [VecG.mat_id, Matrix.transpose_one]
  map_mul' f g := by
    change (VecG.mat (g ≫ f)).transpose = (VecG.mat f).transpose * (VecG.mat g).transpose
    rw [VecG.mat_comp, Matrix.transpose_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    change (VecG.mat (c • 𝟙 P)).transpose = algebraMap ℂ (Matrix P.ι P.ι ℂ) c
    rw [VecG.mat_smul, VecG.mat_id, Matrix.transpose_smul, Matrix.transpose_one,
      Algebra.algebraMap_eq_smul_one]

/-- The basis of each factor of the alternating product is `Fin n`. -/
def factorIdx (n : ℕ) : (j : ℕ) → ((selfFactor (std n) (std n) j).ι ≃ Fin n)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | j + 2 => factorIdx n j

/-- A configuration of the sites `0, …, j` is a configuration of the sites `0, …, j - 1` and a
value at the site `j`. -/
def snocEquiv (n j : ℕ) : Config n (Finset.range j) × Fin n ≃ Config n (Finset.range (j + 1)) where
  toFun p m := if h : m.1 < j then p.1 ⟨m.1, Finset.mem_range.2 h⟩ else p.2
  invFun q := (fun m => q ⟨m.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 m.2))⟩,
    q ⟨j, Finset.self_mem_range_succ j⟩)
  left_inv p := by
    refine Prod.ext (funext fun m => ?_) ?_
    · simp [Finset.mem_range.1 m.2]
    · simp
  right_inv q := by
    funext m
    by_cases h : m.1 < j
    · simp [h]
    · have hm : m.1 = j := by
        have := Finset.mem_range.1 m.2
        omega
      have : m = ⟨j, Finset.self_mem_range_succ j⟩ := Subtype.ext hm
      subst this
      simp

/-- The basis of the `j`-fold product of `ℂⁿ`: the configurations of the sites `0, …, j - 1`,
the factor in position `i + 1` giving the value at the site `i`. -/
def objIdx (n : ℕ) : (j : ℕ) → ((selfObj (std n) (std n) j).ι ≃ Config n (Finset.range j))
  | 0 =>
    { toFun := fun _ m => absurd m.2 (by simp)
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun m => absurd m.2 (by simp) }
  | j + 1 => ((objIdx n j).prodCongr (factorIdx n j)).trans (snocEquiv n j)

/-- The embedding of the endomorphisms of the `j`-fold product of `ℂⁿ` into the infinite tensor
power of `M_n(ℂ)`, as the local algebra of the sites `0, …, j - 1`. -/
noncomputable def towerHom (n j : ℕ) : End (selfObj (std n) (std n) j) →ₐ[ℂ] TensorTower n :=
  ((TensorTower.of (Finset.range j)).toAlgHom.comp
    (Matrix.reindexAlgEquiv ℂ ℂ (objIdx n j)).toAlgHom).comp (endMatrix _)

/-- The embedding `towerHom n j` sends an endomorphism `f` of the `j`-fold product of `ℂⁿ` to the
transpose of the matrix of `f`, indexed by the configurations of the sites `0, …, j - 1`, in the
local algebra of these sites. -/
theorem towerHom_apply (n j : ℕ) (f : End (selfObj (std n) (std n) j)) :
    towerHom n j f = TensorTower.of (Finset.range j)
      (Matrix.reindex (objIdx n j) (objIdx n j) (VecG.mat f).transpose) :=
  rfl

end MatHilb

end TensorCat
