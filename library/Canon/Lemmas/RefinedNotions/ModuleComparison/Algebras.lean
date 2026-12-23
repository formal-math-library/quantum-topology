import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction

/-!
# Families of algebras from their values

A map to the commutative algebra objects of `q : C ⟶ N(Fin_*)` is given by its values at pointed
finite sets.

## Main results

* `RefinedNotions.exists_algebras`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

namespace RefinedNotions

variable {K C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- **Values at pointed finite sets that keep inert maps are a family of algebras.** -/
theorem exists_algebras (F : K ⊗ NFin.{u} ⟶ C) (hF : F ≫ q = snd _ _)
    (hi : ∀ (k : K _⦋0⦌) (e : NFin.{u} _⦋1⦌), NFin.IsInertEdge e →
      IsCoCartesianEdge q (F.app (op ⦋1⦌) (K.σ 0 k, e))) :
    ∃ a : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}), a ▷ NFin.{u} ≫ algebraEval q = F := by
  let G : NFin.{u} ⊗ K ⟶ C := lift (snd _ _) (fst _ _) ≫ F
  have hG : G ≫ q = fst _ _ := by rw [Category.assoc, hF, lift_snd]
  let a : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    Subcomplex.lift (curry G) (le_inf (range_le_fibre _ _ _ (by
      rw [← curry_natural_right, hG]
      exact (congrArg curry (Category.comp_id _).symm).trans
        (Monadicity.curry_fst_eq_const (𝟙 NFin.{u}))))
      (range_le_fullSubcomplex _ fun v => by
        change IsOperadMap _ _ ((homVertexEquiv _ _).symm ((curry G).app _ v))
        rw [Monadicity.homVertexEquiv_symm_curry_app]
        refine ⟨by rw [Category.assoc, hG, lift_fst], fun e he => ⟨?_, ?_⟩⟩
        · have h : ((lift (𝟙 NFin.{u}) (SSet.const v) ≫ G) ≫ q).app (op ⦋1⦌) e = e := by
            rw [Category.assoc, hG, lift_fst]
            rfl
          exact (congrArg NFin.IsInertEdge h).mpr he.1
        · exact (congrArg (fun z => IsCoCartesianEdge q (F.app (op ⦋1⦌) (z, e)))
            (InfinityCat.const_app_one v e)).mpr (hi v e he.1)))
  refine ⟨a, ?_⟩
  have ha : a ≫ (operadAlgebras (𝟙 NFin.{u}) q).ι = curry G := Subcomplex.lift_ι _ _
  have h : a ▷ NFin.{u} ≫ algebraEval q =
      lift (snd _ _) (fst _ _) ≫ NFin.{u} ◁ (a ≫ (operadAlgebras (𝟙 NFin.{u}) q).ι) ≫
        (ihom.ev NFin.{u}).app C := by
    rw [algebraEval, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (ihom.ev NFin.{u}).app C) (by cat_disch)
  rw [h, ha, ← uncurry_eq, uncurry_curry]
  simp [G, ← Category.assoc]

end RefinedNotions
