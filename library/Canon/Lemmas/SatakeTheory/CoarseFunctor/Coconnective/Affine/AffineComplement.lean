import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints

/-!
# The complement of a rational point of a curve is affine

## Main results

* `SatakeTheory.CoarseFunctor.isAffine_graphsComplement`: as the complement of a graph.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory.CoarseFunctor

/-- **The complement of a rational point** of a smooth projective connected curve over an
algebraically closed field is affine. -/
theorem isAffine_graphsComplement {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    {ι : Type u} [Fintype ι] [Unique ι] (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    IsAffine (graphsComplement x).left := by
  have hk : IsIso (testScheme (CommAlgCat.of k k)).hom := by
    rw [PointFibre.testScheme_hom_self]
    exact IsIso.id _
  let z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
    Over.homMk (show Spec (CommRingCat.of k) ⟶ X.left from (x default).left)
      ((Over.w (x default)).trans PointFibre.testScheme_hom_self)
  obtain ⟨U, hU, -, hUz⟩ := LanglandsSpectral.RankOne.exists_isAffineOpen_compl_singleton X.hom
    ⟨ratPointImage z, isClosed_singleton_ratPointImage z⟩
  have hw (i : ι) : (x i).left ≫ X.hom = 𝟙 _ ≫ (testScheme (CommAlgCat.of k k)).hom :=
    (Over.w (x i)).trans (Category.id_comp _).symm
  have hq (i : ι) (q : (testScheme (CommAlgCat.of k k)).left) :
      pullback.fst X.hom (testScheme (CommAlgCat.of k k)).hom
        (pullback.lift (x i).left (𝟙 _) (hw i) q) = ratPointImage z := by
    obtain rfl : i = default := Subsingleton.elim _ _
    exact (congrArg (fun f => f q) (pullback.lift_fst _ _ (hw default))).trans
      (congrArg z.left (@Subsingleton.elim (PrimeSpectrum k) _ _ _))
  have h : graphsComplementOpens x =
      pullback.fst X.hom (testScheme (CommAlgCat.of k k)).hom ⁻¹ᵁ U := by
    refine TopologicalSpace.Opens.ext (Set.ext fun y => ?_)
    refine (mem_graphsComplementOpens x y).trans (Iff.trans ⟨fun h e => ?_, fun h i => ?_⟩
      (Set.ext_iff.1 hUz _).symm)
    · exact h default ⟨IsLocalRing.closedPoint k, (pullback.fst X.hom
        (testScheme (CommAlgCat.of k k)).hom).homeomorph.injective ((hq _ _).trans e.symm)⟩
    · rintro ⟨q, rfl⟩
      exact h (hq i q)
  show IsAffine (graphsComplementOpens x)
  rw [h]
  exact hU.preimage_of_isIso _

end SatakeTheory.CoarseFunctor
