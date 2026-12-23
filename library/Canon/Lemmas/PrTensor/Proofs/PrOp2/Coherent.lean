/-
The coherence of the products of the families of a diagram.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.DiagramTransport
import Canon.Lemmas.PrTensor.Proofs.PrOp2.TotalDiagrams

/-!
# The products of the families of a diagram form a coherent diagram
-/

universe w

open CategoryTheory Simplicial SSet Published2.DuskinNerve

namespace PrTensor

variable {k : Type w} [Field k]

/-- The transformation of an identification of 1-cells is an identification. -/
theorem natTrans_eqToHom_app {F G : PrOp2.{w} k} {f g : F ⟶ G} (h : f = g) (p : F.total) :
    (PrOp2.Hom₂.natTrans (eqToHom h)).app p = eqToHom (by rw [h]) := by
  subst h
  rfl

/-- The diagram of the products of families is normal and coherent. -/
theorem isCoherent_totalDiagram {K : SSet.{w + 2}} (X : Diagram K (PrOp2.{w} k)) :
    (totalDiagram X).IsCoherent where
  map_id x := congrArg PrOp2.Hom.functor (X.map_id x)
  comp_idComp e p := by
    have h : (X.comp (.idComp e)).hom.natTrans.app p = _ :=
      congrArg (fun α => NatTrans.app (PrOp2.Hom₂.natTrans α) p) (X.comp_idComp e)
    exact h.trans ((Category.comp_id _).trans (natTrans_eqToHom_app _ p))
  comp_compId e p := by
    have h : (X.comp (.compId e)).hom.natTrans.app p = _ :=
      congrArg (fun α => NatTrans.app (PrOp2.Hom₂.natTrans α) p) (X.comp_compId e)
    exact h.trans ((Category.comp_id _).trans (natTrans_eqToHom_app _ p))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ p :=
    (congrArg (fun α => NatTrans.app (PrOp2.Hom₂.natTrans α) p)
      (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)).trans (Category.id_comp _)

end PrTensor
