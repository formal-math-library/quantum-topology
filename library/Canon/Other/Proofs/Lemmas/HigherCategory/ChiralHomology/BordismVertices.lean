import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction

/-!
# Chiral homology of a bordism at the vertices of the last index

A composite algebra given by chiral homology of a bordism is so at each vertex of the last index.
Conversely a composite algebra which does not depend on the last index is given by chiral homology
as soon as it is so at the first vertex.

## Main results

* `Canon.DiscAlgebra.IsChiralHomologyOfBordism.exists_atVertex`
* `Canon.DiscAlgebra.isChiralHomologyOfBordism_of_constant`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon.DiscAlgebra

open Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {A : DiscAlgebra n S}
  {v : MultiSimplex (n + 1)}
  {b : ((PBordFr n).obj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌}
  {x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op v)) _⦋0⦌}

/-- A composite algebra given by chiral homology of a bordism is so at every vertex of the last
index, for one chiral homology extension. -/
theorem IsChiralHomologyOfBordism.exists_atVertex (h : A.IsChiralHomologyOfBordism v b x) :
    let M := b.family.isBordismFamily_total.thickenedManifold b.str
    ∃ H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram,
      A.IsChiralHomologyExtension M H ∧
      ∀ r, (H.pullback (nerveMap (CutBoxes.pieces M ((MultiSimplex.firstIndices n).obj v)
          b.family.intervals) ≫ (DiscsAndOpens.ofOpens M).ofNerve)).IsEquivalentTo
        fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
          (((BimoduleFamily.ofCell x).toSection.atVertex r 0).app (m := m)
            (c ⋙ CutBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals)) := by
  obtain ⟨H, hH, hx⟩ := h
  exact ⟨H, hH, fun r ↦ hx.pullback (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm r)))⟩

/-- A composite algebra which does not depend on the last index is given by chiral homology of a
bordism as soon as it is so at the first vertex. -/
theorem isChiralHomologyOfBordism_of_constant
    {H : NerveSection (DiscsAndOpens.toGamma
      (b.family.isBordismFamily_total.thickenedManifold b.str)).toNerve S.diagram}
    (hH : A.IsChiralHomologyExtension (b.family.isBordismFamily_total.thickenedManifold b.str) H)
    (hconst : ∀ {m : SimplexCategoryᵒᵖ}
      (σ : (nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ).obj m)
      (u : (SSet.stdSimplex.obj (v (Fin.last n))).obj m),
      (BimoduleFamily.ofCell x).toSection.app (m := m) (σ, u, SSet.stdSimplex.const 0 0 m) =
        ((BimoduleFamily.ofCell x).toSection.atVertex 0 0).app (m := m) σ)
    (h : (H.pullback (nerveMap (CutBoxes.pieces
        (b.family.isBordismFamily_total.thickenedManifold b.str)
          ((MultiSimplex.firstIndices n).obj v) b.family.intervals) ≫
        (DiscsAndOpens.ofOpens
          (b.family.isBordismFamily_total.thickenedManifold b.str)).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (((BimoduleFamily.ofCell x).toSection.atVertex 0 0).app (m := m)
          (c ⋙ CutBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals))) :
    A.IsChiralHomologyOfBordism v b x := by
  refine ⟨H, hH, ?_⟩
  obtain ⟨K, h₀, h₁, he⟩ := h.pullback (fst _ (SSet.stdSimplex.obj (v (Fin.last n))))
  exact ⟨K, h₀, fun c ↦ (h₁ c).trans
    (congrArg ((S.diagram.map (SegalGamma.oneSmash _)).app _) (hconst _ c.2).symm), he⟩

end Canon.DiscAlgebra
