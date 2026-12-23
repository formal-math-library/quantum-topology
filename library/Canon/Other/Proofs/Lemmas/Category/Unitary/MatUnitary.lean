import Canon.Other.Proofs.Lemmas.Category.Mat.Braided
import Canon.Other.Proofs.Lemmas.Category.Unitary.Comap
import Canon.Other.Proofs.Lemmas.Category.Unitary.PositiveDefinite

/-!
# Unitary additive completions

A dagger whose sums `∑ fᵢ ≫ fᵢ†` are definite gives a unitary structure on formal direct sums:
the adjoint of a matrix is its transpose of adjoints.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure A)

/-- The transpose of adjoints of a matrix. -/
def conjTranspose {M N : Mat_ A} (f : M ⟶ N) : N ⟶ M :=
  fun j i => U.dagger (f i j)

/-- The transpose of adjoints reverses composition. -/
theorem conjTranspose_comp {M N K : Mat_ A} (f : M ⟶ N) (g : N ⟶ K) :
    U.conjTranspose (f ≫ g) = U.conjTranspose g ≫ U.conjTranspose f := by
  refine Mat_.hom_ext _ _ fun k i => ?_
  show U.dagger ((f ≫ g) i k) = _
  rw [Mat_.comp_apply, Mat_.comp_apply]
  exact (map_sum (AddMonoidHom.mk' U.dagger U.dagger_add) _ _).trans
    (Finset.sum_congr rfl fun j _ => U.dagger_comp (f i j) (g j k))

/-- A reindexing by unitary isomorphisms is unitary. -/
theorem conjTranspose_reindexIso {M N : Mat_ A} (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i))
    (hφ : ∀ i, U.dagger (φ i).hom = (φ i).inv) :
    U.conjTranspose (Mat_.reindexIso e φ).hom = (Mat_.reindexIso e φ).inv := by
  refine Mat_.hom_ext _ _ fun j i => ?_
  show U.dagger (Mat_.reindex e (fun i => (φ i).hom) i j) = Mat_.reindex e.symm (fun j =>
    eqToHom (congrArg N.X (e.apply_symm_apply j).symm) ≫ (φ (e.symm j)).inv) j i
  by_cases h : e i = j
  · subst h
    rw [Mat_.reindex_self, hφ]
    unfold Mat_.reindex
    rw [dif_pos (e.symm_apply_apply i)]
    have key : ∀ (k : M.ι) (hk : k = i), (φ i).inv =
        (eqToHom (congrArg N.X (congrArg e hk).symm) ≫ (φ k).inv) ≫
          eqToHom (congrArg M.X hk) := by
      rintro k rfl; simp
    exact key _ (e.symm_apply_apply i)
  · rw [Mat_.reindex_of_ne e _ h, Mat_.reindex_of_ne e.symm _ fun h' => h (by
      rw [← h', e.apply_symm_apply])]
    exact map_zero (AddMonoidHom.mk' U.dagger U.dagger_add)

variable [MonoidalPreadditive A]

attribute [local instance] Mat_.linear Mat_.monoidal

/-- The unitary structure on formal direct sums of a dagger with definite sums. -/
def mat (hU : U.IsSumPositive) : MonoidalUnitaryStructure (Mat_ A) where
  dagger := U.conjTranspose
  dagger_comp := U.conjTranspose_comp
  dagger_dagger f := Mat_.hom_ext _ _ fun i j => U.dagger_dagger (f i j)
  dagger_add f g := Mat_.hom_ext _ _ fun j i => U.dagger_add (f i j) (g i j)
  dagger_smul z f := Mat_.hom_ext _ _ fun j i => U.dagger_smul z (f i j)
  eq_zero_of_dagger_comp_self {M N} f h := Mat_.hom_ext _ _ fun i j => by
    have e := congrFun (congrFun h j) j
    rw [Mat_.comp_apply] at e
    have := hU (N.X j) M.ι M.X (fun i => U.dagger (f i j))
      ((Finset.sum_congr rfl fun i _ => congrArg (_ ≫ ·) (U.dagger_dagger (f i j))).trans e) i
    rw [← U.dagger_dagger (f i j), this]
    exact map_zero (AddMonoidHom.mk' U.dagger U.dagger_add)
  dagger_tensorHom f g := Mat_.hom_ext _ _ fun p q => U.dagger_tensorHom (f q.1 p.1) (g q.2 p.2)
  dagger_associator X Y Z := U.conjTranspose_reindexIso _ _ fun _ => U.dagger_associator ..
  dagger_leftUnitor X := U.conjTranspose_reindexIso _ _ fun _ => U.dagger_leftUnitor _
  dagger_rightUnitor X := U.conjTranspose_reindexIso _ _ fun _ => U.dagger_rightUnitor _

end MonoidalUnitaryStructure

attribute [local instance] Mat_.linear Mat_.monoidal Mat_.braided

/-- The unitary structure on formal direct sums of a braided category. -/
def UnitaryStructure.mat [MonoidalPreadditive A] [BraidedCategory A] (U : UnitaryStructure A)
    (hU : U.toMonoidalUnitaryStructure.IsSumPositive) : UnitaryStructure (Mat_ A) where
  toMonoidalUnitaryStructure := U.toMonoidalUnitaryStructure.mat hU
  dagger_braiding X Y :=
    U.toMonoidalUnitaryStructure.conjTranspose_reindexIso _ _ fun _ => U.dagger_braiding ..

end Canon

end
