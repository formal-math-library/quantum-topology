import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.HigherCategory.Morita.Model
import Canon.Other.Proofs.HigherCategory.Quasicategory.Good
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation
import Canon.Other.Proofs.HigherCategory.Bordism.Point.Proofs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FieldTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.RestrictionAdditivity

/-!
# Proof: topological chiral homology as a field theory
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

-- the theorem repeats the statement, whose instances are found with fewer imports in scope
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- Topological chiral homology extends to a framed field theory with values in the Morita
category.

Route: follows Lurie, *On the classification of topological field theories*, Theorem 4.1.24, whose
proof is sketched there. Models of the bordism and Morita categories:
`bordism_symmetricMonoidalCompleteNFoldSegalSpace_proved`,
`SymmetricMonoidalQuasicategory.IsGood.nonempty_moritaCategory`. Additivity, for the passage from
iterated algebras to algebras over little discs: `EnAlgebra.exists_restrictsTo`; conversely an algebra
over discs is pulled back along the additivity map: `DiscAlgebra.exists_restrictsTo`. Chiral
homology of all tame families of framed manifolds at once is one colimit over the discs in them:
`DiscsAndFamilies.exists_universalExtension`. Its values on the pieces of bordisms form a family
over framed bordisms through a space of choices, trivially fibred:
`DiscAlgebra.exists_chiralHomologyFamily_of_isGood`. Such a family gives a functor from the
completion, naturally homotopic to it: `MoritaCategory.exists_functor_of_family`. The point:
`DiscAlgebra.exists_object_of_isChiralHomologyOfBordism`. Departures: the colimits are over
nerves of discs in place of categories of open subsets, and composition is read off refinements
of boxes in place of excision. -/
theorem chiralHomology_framedFieldTheory_proved (n : ℕ)
    (S : SymmetricMonoidalQuasicategory.{u + 1}) (hS : S.IsGood) :
    (∃ (B : GammaSpace.{0} n) (η : PBordFr n ⟶ B), GammaSpace.IsCompletion η) ∧
    Nonempty (MoritaCategory S n) ∧
    (1 ≤ n → ∀ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)),
      ∃ D : DiscAlgebra n S, D.RestrictsTo A) ∧
    (n = 0 → ∀ D : DiscAlgebra n S,
      ∃ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)), D.RestrictsTo A) ∧
    ∀ (D : DiscAlgebra n S) (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))),
      D.RestrictsTo A →
      (∀ x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌)) _⦋0⦌,
        D.IsChiralHomologyOfBordism (fun _ ↦ ⦋0⦌) (PBordFr.point n) x →
          ∃ y, EnAlgebra.ofObject (F := S.gridDiagram n) y = A ∧
            SSet.π₀.mk x = SSet.π₀.mk y) ∧
      ∀ (M : MoritaCategory S n) (B : GammaSpace.{0} n) (η : PBordFr n ⟶ B),
        GammaSpace.IsCompletion η →
        ∃ F : B ⋙ SSet.uliftFunctor.{u + 1, 0} ⟶ M.category.truncate,
          M.IsObjectOf (GammaSpace.mapObject (GammaSpace.intoAmbient F)
            (ULift.up.{u + 1} (α := B.Object) (GammaSpace.mapObject η (PBordFr.point n)))) A ∧
          (∀ (v : MultiSimplex (n + 1))
            (b : ((PBordFr n).obj (SegalGamma.mk 1, op fun i ↦ v i.castSucc)) _⦋0⦌),
            ∃ x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op v)) _⦋0⦌,
              M.IsCellOf (((GammaSpace.intoAmbient F).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌)
                (ULift.up.{u + 1}
                  (α := (B.obj (SegalGamma.mk 1, op fun i ↦ v i.castSucc)) _⦋0⦌)
                  ((η.app (SegalGamma.mk 1, op fun i ↦ v i.castSucc)).app (op ⦋0⦌) b))) x ∧
                D.IsChiralHomologyOfBordism v b x) ∧
          ∃ (P : GammaSpace.{u + 1} n) (π : P ⟶ PBordFr n ⋙ SSet.uliftFunctor.{u + 1, 0})
            (T : P ⟶ (S.moritaGamma n).truncate)
            (ψ : Prod.sectR (SegalGamma.mk 1) (MultiSimplex (n + 1))ᵒᵖ ⋙ P.extend ⟶
              Prod.sectR (SegalGamma.mk 1) (MultiSimplex (n + 1))ᵒᵖ ⋙ M.fold),
            IsLevelwiseWeakEquivalence π ∧
            (∀ (v : MultiSimplex (n + 1))
              (p : (P.obj (SegalGamma.mk 1, op fun i ↦ v i.castSucc)) _⦋0⦌),
              D.IsChiralHomologyOfBordism v
                ((π.app (SegalGamma.mk 1, op fun i ↦ v i.castSucc)).app (op ⦋0⦌) p).down
                (((GammaSpace.intoAmbient T).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) p)) ∧
            SSet.π₀.mk (mapSpace.ofHom (ψ ≫ Functor.whiskerLeft _ M.fromFold)) =
              SSet.π₀.mk (mapSpace.ofHom
                (Functor.whiskerLeft _ (GammaSpace.intoAmbient T ≫ M.toUple))) ∧
            SSet.π₀.mk (mapSpace.ofHom (ψ ≫ Functor.whiskerLeft _
                (M.toCompletion ≫ M.toCategory))) =
              SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerLeft _ (GammaSpace.intoAmbient
                ((π ≫ Functor.whiskerRight η SSet.uliftFunctor.{u + 1, 0}) ≫ F)))) :=
  ⟨(bordism_symmetricMonoidalCompleteNFoldSegalSpace_proved n).1.2.1,
    SymmetricMonoidalQuasicategory.IsGood.nonempty_moritaCategory hS n,
    fun hn A ↦ EnAlgebra.exists_restrictsTo hn A,
    fun _ D ↦ D.exists_restrictsTo,
    fun D A hA ↦ ⟨fun x hx ↦ D.exists_object_of_isChiralHomologyOfBordism A hA x hx,
      fun M B η hη ↦ D.exists_framedFieldTheory hS A hA M B η hη⟩⟩

end Canon
