import Canon.Other.Proofs.HigherCategory.Morita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.MonoidalSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.GoodUnderlying
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Gamma

/-!
# Models of the Morita category of a good symmetric monoidal quasicategory

In a good symmetric monoidal quasicategory every map of finite pointed sets keeps bar colimits, so
in every dimension, zero included, the spaces of composite algebras form levelwise Segal spaces
with invertible Segal maps, and a model of the Morita category exists.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon.SymmetricMonoidalQuasicategory.IsGood

open MultiSimplex

variable {S : SymmetricMonoidalQuasicategory.{u + 1}}

/-- In a good symmetric monoidal quasicategory composite algebras stay composite along maps of
finite pointed sets. -/
theorem hasStableFamilies_gridDiagram (hS : S.IsGood) (n : ℕ) (a : SegalGamma) :
    HasStableFamilies (S.gridDiagram n) a := by
  refine hasStableFamilies_of_segal (F := S.gridDiagram n) (I := fun r ↦ Fin r.card)
    (b := SegalGamma.mk 1) (fun r β ↦ SegalGamma.proj r.card β) (fun _ ↦ S.isQuasicategory _)
    (fun r ↦ S.segal_gridDiagram r.card _) (fun {r k} t _ hcell φ x hx g ↦ ?_) a
  have : ∀ r, SSet.Quasicategory (((S.gridDiagram n).obj r).obj (op (one n))) :=
    fun _ ↦ S.isQuasicategory _
  have hcopy : ∀ _ : Fin r.card, SSet.Quasicategory
      (((S.gridDiagram n).obj (SegalGamma.mk 1)).obj (op (one n))) := fun _ ↦ this _
  have hc : SSet.IsColimitCylinder (barMap t φ) x :=
    (SSet.isColimitCylinder_iff_pi (S.segal_gridDiagram r.card _) hx).2 fun β ↦ by
      have hy := (isCompositeAlgebra_iff_cylinder _).1 (hcell β) φ
        (x := ((S.gridDiagram n).map (SegalGamma.proj r.card β)).app _ |>.app _ x) (by
          rw [barMap_push, reassoc_of% hx, SSet.const_comp])
      rwa [barMap_push] at hy
  obtain ⟨H, hH, hη⟩ := hc.exists_homotopy
  rw [← hH]
  exact (SSet.isColimitCylinder_comp_iff H _).2 (hS.isColimitCocone_map (isSifted_barIndex φ)
    (isWeakEquivalence_terminalFrom_nerve_barIndex φ) _ _ hη)

/-- Over a good symmetric monoidal quasicategory the levels of the diagram of composite algebras
are `(n + 1)`-uple Segal spaces and its Segal maps are weak equivalences. -/
theorem segalSpace_moritaGamma (hS : S.IsGood) (n : ℕ) :
    (∀ k, ((S.moritaGamma n).level k).IsNUpleSegalSpace) ∧
      ∀ k v, IsWeakEquivalence ((S.moritaGamma n).segalMap k v) :=
  S.segalSpace_moritaGamma (hS.hasStableFamilies_gridDiagram n)
    (EnMonoidalQuasicategory.isNUpleSegalSpace_moritaUple (hS.hasGoodEnRelativeTensorProducts n))

/-- The levels of the diagram of composite algebras are `(n + 1)`-uple Segal spaces. -/
theorem isNUpleSegalSpace_moritaGamma (hS : S.IsGood) (n m : ℕ) :
    ((S.moritaGamma n).level m).IsNUpleSegalSpace :=
  (hS.segalSpace_moritaGamma n).1 m

/-- A good symmetric monoidal quasicategory has a model of its Morita category of `E_n`-algebras,
for every `n`. -/
theorem nonempty_moritaCategory (hS : S.IsGood) (n : ℕ) : Nonempty (MoritaCategory S n) := by
  obtain ⟨h, hs⟩ := hS.segalSpace_moritaGamma n
  obtain ⟨X, U, j, ι, hj, hι, hU⟩ := GammaSpace.exists_underlying (S.moritaGamma n) h hs
  obtain ⟨A, η, hη⟩ := GammaSpace.exists_isCompletion hU.isNFold
  obtain ⟨Z, r, -, hZ, hr⟩ :=
    InjectiveReplacement.exists_replacement (Y := A)
      fun p : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ ↦
        ((hη.isSymmetricMonoidalCompleteNFoldSegalSpace hU).isNFold p.1.card).isKan p.2
  exact ⟨{
    uple := X, fold := U, completion := A, category := Z
    toUple := j, fromFold := ι, toCompletion := η, toCategory := r
    toUple_equivalence := hj, fromFold_universal := hι, toCompletion_universal := hη
    toCategory_equivalence := hr, category_fibrant := hZ }⟩

end Canon.SymmetricMonoidalQuasicategory.IsGood
