import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.StepRatios

/-!
# The root on discs of a ratio of roots on the curve

A map of chains with roots from the curve to discs takes a map between the roots at two cuts to the
root of the run between them.

## Main definitions and results

* `SatakeTheory.HeckeTransport.cutRoot`: the root on discs, with `square_cutRoot` for its square.
* `SatakeTheory.HeckeTransport.root_cutRoot`: it commutes with maps of chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {A A' : RootedGlobalChain.{u, u + 1} L} {B B' : RootedColourChain.{u, u + 1} k H X}
  {D : RootSet B.colourChain.chain.operation} {D' : RootSet B'.colourChain.chain.operation}
  {d c : GlobalCut A.chain.operation} {d' c' : GlobalCut A'.chain.operation}

/-- The root of a run on discs given by a map between the roots at the cuts around it. -/
def cutRoot (f : RootedCrossChain χ A B) (hb : f.chain.cutBefore D = d)
    (ha : f.chain.cutAfter D = c) :
    (A.rootModule d →ₗ[A.chain.algebra] A.rootModule c) →ₛₗ[f.chain.map.hom.toRingHom]
      B.rootModule D := by
  subst hb ha
  exact f.root D

/-- Its square is the ratio of the line. -/
theorem square_cutRoot (f : RootedCrossChain χ A B) (hb : f.chain.cutBefore D = d)
    (ha : f.chain.cutAfter D = c) {v v' : A.rootModule d →ₗ[A.chain.algebra] A.rootModule c}
    {w : cutValue A.chain L d →ₗ[A.chain.algebra] cutValue A.chain L c}
    (h : ∀ x y : A.rootModule d, w (A.square d x y) = A.square c (v x) (v' y)) :
    B.square D (cutRoot f hb ha v ⊗ₜ cutRoot f hb ha v') = χ f.chain D (toRatio hb ha w) := by
  subst hb ha
  exact f.root_square D v v' w h

/-- Equal maps of chains have equal roots at equal ratios. -/
theorem root_eq_of_eq {f f' : RootedCrossChain χ A B} (e : f = f') {u : f.chain.RootRatio D}
    {u' : f'.chain.RootRatio D}
    (h : ∀ (eb : f.chain.cutBefore D = f'.chain.cutBefore D)
      (ea : f.chain.cutAfter D = f'.chain.cutAfter D) x,
        u' (A.rootCast eb x) = A.rootCast ea (u x)) : f.root D u = f'.root D u' := by
  subst e
  exact congrArg (f.root D) (LinearMap.ext fun x => (h rfl rfl x).symm)

/-- **The roots on discs commute with maps of chains** on the curve and on discs. -/
theorem root_cutRoot (hχ : IsDetRatio χ) {f : RootedCrossChain χ A B}
    {f' : RootedCrossChain χ A' B'} {g : A ⟶ A'} {h : B ⟶ B'}
    (e : f.postcomp hχ h = f'.precomp g hχ)
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h).chain) D D')
    (hb : f.chain.cutBefore D = d) (ha : f.chain.cutAfter D = c)
    (hb' : f'.chain.cutBefore D' = d') (ha' : f'.chain.cutAfter D' = c')
    (ed : d = d'.lift g.chain.operation) (ec : c = c'.lift g.chain.operation)
    {v : A.rootModule d →ₗ[A.chain.algebra] A.rootModule c}
    {v' : A'.rootModule d' →ₗ[A'.chain.algebra] A'.rootModule c'}
    (hv : ∀ x, v' (g.rootMap ed x) = g.rootMap ec (v x)) :
    RootedChainPoint.Hom.root (RootedColourChain.Hom.point h) hD (cutRoot f hb ha v) =
      cutRoot f' hb' ha' v' := by
  subst hb ha hb' ha'
  obtain ⟨u, rfl⟩ := f.chain.surjective_pullRatio (RootedColourChain.Hom.colourChain h) hD v
  have eb : (f.postcomp hχ h).chain.cutBefore D' = (f'.precomp g hχ).chain.cutBefore D' :=
    congrArg (fun z => CrossChain.cutBefore (RootedCrossChain.chain z) D') e
  have ea : (f.postcomp hχ h).chain.cutAfter D' = (f'.precomp g hχ).chain.cutAfter D' :=
    congrArg (fun z => CrossChain.cutAfter (RootedCrossChain.chain z) D') e
  refine (f.postcomp_root hχ h hD u).symm.trans ((root_eq_of_eq e
    (u' := A.rootCast ea ∘ₗ u ∘ₗ A.rootCast eb.symm) fun _ _ x => ?_).trans
      ((f'.precomp_root g hχ D' _).trans (congrArg (f'.root D') (transfer_eq _ _ fun x => ?_))))
  · exact congrArg (A.rootCast ea) (congrArg u ((A.rootCast_rootCast _ _ x).trans
      (LinearMap.congr_fun (A.rootCast_rfl _) x)))
  · have h₁ := (f'.chain.cutBefore_precomp g D').trans ed.symm
    have h₂ := (f'.chain.cutAfter_precomp g D').trans ec.symm
    refine (congrArg v' (g.rootMap_rootCast h₁ rfl _ ed x)).trans ((hv _).trans
      (Eq.trans ?_ (g.rootMap_rootCast h₂ rfl _ ec _).symm))
    refine congrArg (g.rootMap ec) ?_
    rw [CrossChain.pullRatio_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      A.rootCast_rootCast, A.rootCast_rootCast]

end SatakeTheory.HeckeTransport

end
