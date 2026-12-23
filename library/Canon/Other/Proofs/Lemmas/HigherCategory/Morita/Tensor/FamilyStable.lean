import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.GridStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.OuterStable

/-!
# Good relative tensor products make composite algebras stay composite

With good relative tensor products bar constructions have colimits in every direction, preserved
by tensoring, so the bar constructions of composite algebras are tensor stable and composite
algebras stay composite along maps of outer indices and along maps of finite pointed sets.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex EnMonoidalQuasicategory

variable {n : ℕ} (hn : 1 ≤ n)

include hn

/-- With good relative tensor products, bar constructions of composite algebras are tensor stable
colimits. -/
theorem IsCompositeAlgebra.exists_isTensorStable_barMap_of_good
    {C : EnMonoidalQuasicategory.{u} n} (hC : HasGoodEnRelativeTensorProducts C)
    {k : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) C.diagram} (hs : IsCompositeAlgebra s)
    (halg : s.PreservesCocartesian (MultiSimplex.inert n)) (φ : one n ⟶ k) :
    ∃ z, C.IsTensorStable (barMap s φ) z := by
  exact hs.exists_isTensorStable_barMap
    (hasStableLineColimits_of_hasBarColimits hn C hC)
    (fun _ h ξ hξ ↦ h.isTensorStable_activeCylinder ξ hξ) halg φ

/-- With good relative tensor products at the unit outer index, composite algebras stay composite
along outer maps. -/
theorem hasStableFamilies_outerDiagram_of_good {m : ℕ}
    (C : EnMonoidalQuasicategory.{u} (m + n)) (D : EnMonoidalQuasicategory.{u} n)
    (hD : D.diagram = C.outerDiagram.obj (op (one m)))
    (hgood : HasGoodEnRelativeTensorProducts D) (a : (MultiSimplex m)ᵒᵖ) :
    HasStableFamilies C.outerDiagram a :=
  hasStableFamilies_outerDiagram_of_isTensorStable hn C D hD
    (fun _ halg hs φ ↦ hs.exists_isTensorStable_barMap_of_good hn hgood halg φ) a

/-- With good relative tensor products in the underlying `E_n`-monoidal quasicategory, composite
algebras stay composite along maps of finite pointed sets. -/
theorem SymmetricMonoidalQuasicategory.hasStableFamilies_gridDiagram_of_good
    (S : SymmetricMonoidalQuasicategory.{u})
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn n))
    (a : SegalGamma) : HasStableFamilies (S.gridDiagram n) a :=
  S.hasStableFamilies_gridDiagram hn
    (fun _ halg hs φ ↦ hs.exists_isTensorStable_barMap_of_good hn hgood halg φ) a

end Canon
