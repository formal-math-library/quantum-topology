import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Existence.AgreementLocus
import Canon.Lemmas.SatakeTheory.Existence.Proofs.DecidedPoints
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StratumLift

/-!
# Crystals on the chains over a colour are detected on strata

A map of crystals on the chains over a colour is invertible as soon as its pullbacks to the chains
over the restrictions of the colour to strata are: where any two points are equal or have disjoint
graphs, the chains come from those over a stratum.

## Main results

* `SatakeTheory.LocalHecke.exists_edge_of_isMapOver`: dg points under images of dg points.
* `SatakeTheory.LocalHecke.isInvertibleEdge_of_strata`: the detection.
-/

noncomputable section

universe v u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap dmodPullback)
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp Label)

namespace SatakeTheory.LocalHecke

section Lift

variable {k : Type u} [Field k] [CharZero k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

/-- A dg point whose classical point receives a map over a map of operations receives a map from the
image of a dg point over the source. -/
theorem exists_edge_of_isMapOver {ρ σ : B} {f : ρ ⟶ σ}
    (y : (Prestack.dgPoints (operationFibre p hlift hfac σ).deRham : SSet.{u + 1}) _⦋0⦌) {a : C}
    {m : a ⟶ (classicalPointAt y).1} (hm : IsMapOver p f m) :
    ∃ q : (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) _⦋0⦌,
      Nonempty (Edge
        ((Prestack.dgPointsMap (deRhamMap (operationTransport p hlift hfac f))).app _ q) y) := by
  obtain ⟨ξ, hξ, -⟩ := (IsMapOver.existsUnique_factor hfac (g := 𝟙 σ)
    (isMapOver_transportHom hlift f (⟨a, hm.choose⟩ : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ))
    (hm.congr (Category.comp_id f).symm)).exists
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hξ
  let A : (operationFibre p hlift hfac ρ).obj := ⟨a, hm.choose⟩
  let T := operationTransport p hlift hfac f
  let W := operationFibre p hlift hfac σ
  let θ : T.obj A ⟶ classicalPointAt y := ⟨ξ, IsHomLift.of_fac' _ _ _ h₁ h₂
    ((congrArg Prod.fst h₄).trans (by simp; exact (eqToHom_trans _ _).symm))⟩
  have e : W.p.obj (T.obj A) = W.p.obj (classicalPointAt y) := h₃
  obtain ⟨x, hx, hxv⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints W).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show W.points _⦋0⦌ from nerveEquiv.symm (T.obj A))
    ((Prestack.dgPoints.algebra W.deRham).app _ y)
    (ComposableArrows.ext₀ (e.trans (ClassicalPrestack.obj_classicalPointAt rfl)))
  have hcx : classicalPointAt x = T.obj A := congrArg nerveEquiv hx
  obtain ⟨q, hq, -⟩ := exists_dgPoint_lift T x hcx.symm
  refine ⟨q, hq ▸ ⟨(exists_edge_of_vertical hxv (eqToHom hcx ≫ θ)
    ((congrArg W.p.obj hcx).trans e) ?_).choose⟩⟩
  rw [W.p.map_comp, eqToHom_map, show W.p.map θ = eqToHom e from congrArg Prod.snd h₄,
    eqToHom_trans]

end Lift

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}}

/-- The point with a label of an operation at a chain over it. -/
def labelPoint (i : Label ρ) (a : (localFibre hL ρ).obj) :
    testScheme ((localFibre hL ρ).p.obj a) ⟶ X :=
  a.1.chain.points (labelMap (eqToHom a.2) i)

/-- These points are natural in the chains. -/
theorem labelPoint_map (i : Label ρ) {a b : (localFibre hL ρ).obj} (φ : a ⟶ b) :
    testHom ((localFibre hL ρ).p.map φ) ≫ labelPoint hL i a = labelPoint hL i b := by
  refine Eq.trans ?_ ((RootedChainPoint.Hom.chain φ.1).points_eq _).symm
  refine congrArg (testHom (RootedChainPoint.Hom.chain φ.1).map ≫ a.1.chain.points ·) ?_
  refine Eq.trans ?_ (labelMap_comp _ i)
  rw [show (RootedChainPoint.Hom.chain φ.1).operation = _ from
    fiber_map_fst (RootedChainPoint.toBase k H X) φ]
  exact congrArg (labelMap · i) (eqToHom_trans _ _).symm

end Points

/-- **Maps of crystals on the chains over a colour are detected on strata**, for a connected
reductive group. -/
theorem isInvertibleEdge_of_strata {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hH : HopfAlgebra.IsReductive k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    {M N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : Edge M N) (he : ∀ {W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} (_ : IsStratumMap f)
      {s : Fin W.index.card} (h : positionMap FactorisationOperad.toFinPtd f r = some s),
        IsInvertibleEdge (e.map (dmodPullback (localTransport hL (toInputIdentity h))))) :
    IsInvertibleEdge e := by
  have hcut := fun i j : Label (colourIdentity Y r) =>
    cutOut_agree (labelPoint_map hL i) (labelPoint_map hL j)
  refine isInvertibleEdge_of_decided (W := localFibre hL (colourIdentity Y r))
    (ι := Label (colourIdentity Y r) × Label (colourIdentity Y r)) Finset.univ
    (fun i _ => hcut i.1 i.2) e fun y hy => ?_
  obtain ⟨W, f, s, h, hf, a, m, hm⟩ := exists_isMapOver_stratum hH (classicalPointAt y).1
    (classicalPointAt y).2 fun i j => hy (i, j) (Finset.mem_univ _)
  obtain ⟨q, hq⟩ := exists_edge_of_isMapOver (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) y hm
  exact ⟨_, localTransport hL (toInputIdentity h), q, hq, he hf h⟩

end SatakeTheory.LocalHecke

end
