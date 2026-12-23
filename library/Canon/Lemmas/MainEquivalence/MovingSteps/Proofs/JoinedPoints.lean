import Canon.Lemmas.MainEquivalence.MovingSteps.Proofs.PairPoints
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.JoinedGenerators
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootPairs

/-!
# The joins of two steps in both orders as points

Two steps at two images of a point of a curve are joined in both orders with one output.  With
generators of relative determinants these joins are chains with roots, so they form a point of the
fibre product of the chains over the two joins.  Maps of the joins between two charts are maps of
these points.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.joinPairs`: the fibre product.
* `SatakeTheory.SpacedSteps.JoinedGenerators.point`: the points, with
  `SatakeTheory.SpacedSteps.JoinedGenerators.pointMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad HopfAlgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack SSet
open SatakeTheory.LocalHecke (localFibre localTransport toOutputIdentity)
open LanglandsTheory (exists_isHomLift_of_leftFibrations existsUnique_factor_of_leftFibrations)
open LanglandsTheory.Hecke (OperationObjects IsMapOver)
open SatakeTheory.RunGenerators SatakeTheory.SpacedSteps

namespace SatakeTheory

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The joins of two steps in both orders with one output. -/
abbrev joinPairs : ClassicalPrestack k :=
  fiberProduct (localTransport hL (toOutputIdentity (0 : Fin 1) (join 0)))
    (localTransport hL (toOutputIdentity (0 : Fin 1) (join 1)))

/-- A chain with roots over its operation. -/
abbrev rootedAt {ρ : FactorisationOperation.{u + 1}} (C : RootedChainPoint.{u, u + 1} k H X)
    (h : C.chain.operation = ρ) : OperationObjects (RootedChainPoint.toBase k H X) ρ :=
  ⟨C, h⟩

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)

namespace RunGenerators

variable {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} {g : RunGenerators A}
  {g' : RunGenerators B} {f : ChainPoint.Hom A B} (s : Scalars g g' f)

/-- A map of chains with roots that fixes the algebra. -/
theorem isMapOver_hom (h : A.algebra = B.algebra) (e : f.map = eqToHom h) :
    IsMapOver (RootedChainPoint.toBase k H X) f.operation (hom hH s) :=
  ⟨rfl, rfl, h, Prod.ext ((Category.id_comp _).trans (Category.comp_id f.operation)).symm e⟩

/-- A map of chains with roots over the identity of their operation. -/
def mapAt {ρ : FactorisationOperation.{u + 1}} (hA : A.operation = ρ) (hB : B.operation = ρ)
    (h : f.operation = eqToHom (hA.trans hB.symm)) :
    rootedAt (g.rooted hH) hA ⟶ rootedAt (g'.rooted hH) hB :=
  ⟨hom hH s, IsHomLift.of_fac' _ _ _ hA hB (by
    refine (show _ = f.operation from rfl).trans (h.trans ?_)
    exact (eqToHom_trans _ _).symm.trans (congrArg _ (Category.id_comp _).symm))⟩

end RunGenerators

namespace SpacedSteps.JoinedGenerators

variable {K K' R R' : CommAlgCat.{u} k} {p : ChartedPoint K X} {q : ChartedPoint K' X}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  {τ : Fin 2 → (K ⟶ R)} {hτ : IsPair p.value τ} {τ' : Fin 2 → (K' ⟶ R')} {hτ' : IsPair q.value τ'}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

theorem isMapOver_toTwo (G : JoinedGenerators.{u, u + 1} p T l hτ) (i : Fin 2) :
    IsMapOver (RootedChainPoint.toBase k H X) (toOutputIdentity (0 : Fin 1) (SatakeTheory.join i))
      (RunGenerators.hom hH (G.isKept_toTwo i).scalars) :=
  isMapOver_hom hH (G.isKept_toTwo i).scalars rfl rfl

/-- **The joins of two steps in both orders.** -/
def point (G : JoinedGenerators.{u, u + 1} p T l hτ) : (joinPairs hL).obj :=
  MainEquivalence.pairPoint (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL)
    (a₀ := rootedAt ((G.join 0).rooted hH) rfl) (a₁ := rootedAt ((G.join 1).rooted hH) rfl)
    (b := rootedAt (G.two.rooted hH) rfl) (G.isMapOver_toTwo hH 0) (G.isMapOver_toTwo hH 1)

variable {G : JoinedGenerators.{u, u + 1} p T l hτ} {G' : JoinedGenerators.{u, u + 1} q T l hτ'}
  {fj : ∀ i, ChainPoint.Hom ((joinAt hτ i).chain p T l) ((joinAt hτ' i).chain q T l)}
  {ft : ChainPoint.Hom ((twoAt hτ).chain p T l) ((twoAt hτ').chain q T l)}
  (J : ∀ i, Scalars (G.join i) (G'.join i) (fj i)) (t : Scalars G.two G'.two ft)
  (hj : ∀ i, (fj i).operation = 𝟙 _) (ht : ft.operation = 𝟙 _)
  (h : ∀ i, RunGenerators.hom hH (J i) ≫ RunGenerators.hom hH (G'.isKept_toTwo i).scalars =
    RunGenerators.hom hH (G.isKept_toTwo i).scalars ≫ RunGenerators.hom hH t)

/-- **Maps of the joins of two steps in both orders.** -/
def pointMap : point hH hL G ⟶ point hH hL G' :=
  MainEquivalence.pairPointHom (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (G.isMapOver_toTwo hH 0)
    (G.isMapOver_toTwo hH 1) (G'.isMapOver_toTwo hH 0) (G'.isMapOver_toTwo hH 1)
    (mapAt hH (J 0) rfl rfl (hj 0)) (mapAt hH (J 1) rfl rfl (hj 1))
    (mapAt hH t rfl rfl ht) (h 0) (h 1)

end SpacedSteps.JoinedGenerators

end SatakeTheory

end
