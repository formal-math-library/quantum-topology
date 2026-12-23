import Canon.InfinityCat.CutPullback
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams
import Canon.Lemmas.Supplements.MoritaObjects.Basic

/-!
# The first algebra of a cell

The cells of the `Γ`-object of composite algebras of a symmetric monoidal infinity-category `q` at
`⟨1⟩` are chains of maps of composite algebras in the first power of `q`.  At the identity of `⟨1⟩`
the first of these algebras is a composite algebra for the tensor products that come from `q`.

## Main definition and results

* `Supplements.firstAlgebra`
* `Supplements.IsAlgGammaEmbedding.exists_isComposite`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat InfinityFoundations

noncomputable section

namespace Supplements

/-- The first algebra of a chain of maps of algebras in the first power, at the identity of `⟨1⟩`.
-/
def firstAlgebra (V : SSet.{u}) (n : ℕ) (K : Fin (n + 1) → SimplexCategory) :
    ((gammaAmbient V n).obj (1 : ℕ)).obj (op K) ⟶
      (ihom (NDelta.over.{u} ((initFunctor n).obj K))).obj V :=
  SSet.evalAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) ≫
    (ihom _).map (fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))))

namespace IsAlgGammaEmbedding

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ gammaAmbient V n}

/-- The first algebra of a cell is the value at the identity of a composite algebra in the first
power. -/
theorem exists_isComposite_deltaPower (hι : IsAlgGammaEmbedding q ι)
    (K : Fin (n + 1) → SimplexCategory) (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ X : NDelta.over.{u} ((initFunctor n).obj K) ⟶ (deltaPower q n (1 : ℕ) : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) _ X ∧
        X ≫ (deltaPower q n (1 : ℕ)).ι ≫ fst _ _ ≫
          SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) =
            (homVertexEquiv _ _).symm
              ((firstAlgebra V n K).app _ (((ι.app (1 : ℕ)).app (op K)).app _ y)) := by
  obtain ⟨-, h⟩ := hι (1 : ℕ) K
  have hy : ((ι.app (1 : ℕ)).app (op K)).app _ y ∈
      (SSet.Subcomplex.range ((ι.app (1 : ℕ)).app (op K))).obj (op ⦋0⦌) := ⟨y, rfl⟩
  rw [h] at hy
  obtain ⟨w, ⟨c, hc⟩, hw⟩ := hy
  let v : (SSet.stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let A := compositeAlg (deltaPower.proj q n (1 : ℕ)) ((initFunctor n).obj K)
  let b : ((ihom (SSet.stdSimplex.{u}.obj (K (Fin.last n)))).obj (A : SSet.{u})) _⦋0⦌ := c.1
  let a := (SSet.evalAt _ v).app _ b
  let f := (deltaPower q n (1 : ℕ)).ι ≫ fst _ _ ≫
    SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))))
  have e₁ : (SSet.evalAt _ v).app _ w = a.1 := by
    rw [← hc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (map_comp_evalAt A.ι v) (op ⦋0⦌)) b
  have e₂ : ((algAmbient n).map (deltaPower q n (1 : ℕ)).ι).app (op K) ≫ firstAlgebra V n K =
      SSet.evalAt _ v ≫ (ihom _).map f := by
    rw [(ihom _).map_comp, ← Category.assoc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_comp_evalAt _ v))
  have e₃ := ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋0⦌)) w
  have e₄ := congrArg (((ihom (NDelta.over ((initFunctor n).obj K))).map f).app (op ⦋0⦌)) e₁
  exact ⟨(homVertexEquiv _ _).symm a.1, (vertex_mem_fullSubcomplex_iff _).1 a.2.2,
    (homVertexEquiv_symm_map_app _ _).symm.trans (congrArg _
      (e₄.symm.trans (e₃.symm.trans (congrArg ((firstAlgebra V n K).app _) hw))))⟩

/-- **The first algebra of a cell is composite**, for the tensor products that come from a symmetric
monoidal infinity-category with good relative tensor products. -/
theorem exists_isComposite (hι : IsAlgGammaEmbedding q ι) (hq : InfinityCat.IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V} (ht : IsCutPullback q p t)
    (K : Fin (n + 1) → SimplexCategory) (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ M : NDelta.over.{u} ((initFunctor n).obj K) ⟶ C, DeltaAlg.IsComposite p _ M ∧
      M ≫ t = (homVertexEquiv _ _).symm
        ((firstAlgebra V n K).app _ (((ι.app (1 : ℕ)).app (op K)).app _ y)) := by
  obtain ⟨X, hX, hX'⟩ := hι.exists_isComposite_deltaPower K y
  obtain ⟨e, he, het, hr⟩ :=
    ComparisonTheorems.TCPresentation.exists_evaluation_deltaPower_one hq.isCoCartesianFibration ht
  rw [← he] at hX
  refine ⟨X ≫ e, (DeltaAlg.isComposite_comp_iff_of_rlp_of_structure hr p ⟨hX.1, hX.2.1⟩
    ⟨isDeltaMonoidal_of_isPullback_cut ht hq, fun k D r h =>
      hg D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, ht⟩ h)⟩ _ X).1 hX, ?_⟩
  rw [← hX', Category.assoc, het, ← comp_evalAt, Category.assoc]
  rfl

end IsAlgGammaEmbedding

end Supplements

end
