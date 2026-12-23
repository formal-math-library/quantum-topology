import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Descent
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeIso

/-!
# Algebras given by chiral homology of pieces are composite

A section of the grids of a symmetric monoidal quasicategory at one label which on cut boxes is
equivalent to chiral homology of the pieces of a manifold, over `⟨1⟩ ∧ X = X`, is composite.

## Main results

* `Canon.DiscAlgebra.IsChiralHomologyExtension.isCompositeAlgebra`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- A section at one label which on cut boxes is equivalent to chiral homology of the pieces of a
manifold is composite, if chiral homology sends passages from disjoint open subsets to their
unions to equivalences. -/
theorem DiscAlgebra.IsChiralHomologyExtension.isCompositeAlgebra {k : MultiSimplex n}
    {I : IntervalGrid (fun i ↦ (k i).len) 0}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : FramedSubmanifold n (E × (Fin n → ℝ))} {A : DiscAlgebra n S}
    {H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}
    (hH : A.IsChiralHomologyExtension M H)
    {s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj (SegalGamma.mk 1))}
    (he : (H.pullback (nerveMap (CutBoxes.pieces M k I) ≫
        (DiscsAndOpens.ofOpens M).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (s.app (m := m) (c ⋙ CutBoxes.toOver k I)))
    (hs : ∀ e : ComposableArrows (OpenTuple M.carrier) 1,
      (∀ j, e.right.member j = ⨆ i : {i // e.hom.1.toFun i = some j}, e.left.member i.1) →
      (∀ i, e.hom.1.toFun i ≠ none) → e.right.index = SegalGamma.mk 1 →
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' ((DiscsAndOpens.opensSection H).app (m := op ⦋1⦌) e))) :
    IsCompositeAlgebra s := by
  let e := asIso (S.oneLabel n)
  obtain ⟨K, h₀, h₁, hK⟩ := he
  have h' := BarBoxes.isCompositeAlgebra_of_pieces (s := s.push e.hom) hH
    ⟨NerveSection.toComp (G₀ := SegalGamma.ofSimplices n) (F := S.diagram)
      (q := fst (nerve (CutBoxes k I)) (Δ[1] : SSet.{0}) ≫
        nerveMap (CutBoxes.toOver k I ⋙ (Over.forget k).op)) K, h₀, h₁, hK⟩ hs
  have h'' := h'.push_iso e.symm
  have hse : (s.push e.hom).push e.symm.hom = s := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congr_app e.hom_inv_id (NerveSection.chain (nerveMap (Over.forget k).op) x).right) m) _
  rwa [hse] at h''

end Canon
