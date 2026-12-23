import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesOfGood
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FunctorOfFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Point
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ModelExistence

/-!
# The framed field theory of an algebra over little discs

In a good symmetric monoidal quasicategory an algebra over little discs gives a functor from a
completion of framed bordisms to the truncated Morita category, sending the point to the iterated
algebra to which it restricts and every bordism to its topological chiral homology.

## Main results

* `Canon.DiscAlgebra.exists_framedFieldTheory`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u + 1}}

/-- An algebra over little discs in a good target gives a field theory on any completion of framed
bordisms which sends the point to the algebra to which it restricts and each bordism to its
topological chiral homology. -/
theorem DiscAlgebra.exists_framedFieldTheory (hS : S.IsGood) (D : DiscAlgebra n S)
    (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) (hA : D.RestrictsTo A)
    (M : MoritaCategory S n) (B : GammaSpace.{0} n) (η : PBordFr n ⟶ B)
    (hη : GammaSpace.IsCompletion η) :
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
            ((π ≫ Functor.whiskerRight η SSet.uliftFunctor.{u + 1, 0}) ≫ F)))) := by
  obtain ⟨P, π, Φ, hπ, hsurj, hD⟩ := DiscAlgebra.exists_chiralHomologyFamily_of_isGood hS D
  obtain ⟨F, ⟨ψ, hψ, hψ'⟩, hF⟩ := M.exists_functor_of_family
    (SymmetricMonoidalQuasicategory.IsGood.isNUpleSegalSpace_moritaGamma hS n) hη π hπ Φ
  have key : ∀ (v : MultiSimplex (n + 1))
      (b : ((PBordFr n).obj (SegalGamma.mk 1, op fun i ↦ v i.castSucc)) _⦋0⦌),
      ∃ x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op v)) _⦋0⦌,
        M.IsCellOf (((GammaSpace.intoAmbient F).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌)
          (ULift.up.{u + 1}
            (α := (B.obj (SegalGamma.mk 1, op fun i ↦ v i.castSucc)) _⦋0⦌)
            ((η.app (SegalGamma.mk 1, op fun i ↦ v i.castSucc)).app (op ⦋0⦌) b))) x ∧
          D.IsChiralHomologyOfBordism v b x := by
    intro v b
    obtain ⟨p, hp⟩ := hsurj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v)) (ULift.up b)
    have hb := congrArg ULift.down hp
    refine ⟨_, ?_, hb ▸ hD v p⟩
    subst hb
    exact hF v p
  refine ⟨F, ?_, key, P, π, Φ, ψ, hπ, fun v p ↦ hD v p, hψ, hψ'⟩
  obtain ⟨x, ⟨z, hz, hz'⟩, hx'⟩ := key (fun _ ↦ ⦋0⦌) (PBordFr.point n)
  obtain ⟨y, hy, hxy⟩ := DiscAlgebra.exists_object_of_isChiralHomologyOfBordism D A hA x hx'
  exact ⟨y, hy, z, hz.trans (congrArg (SSet.mapπ₀ (M.toUple.app _)) hxy), hz'⟩

end Canon
