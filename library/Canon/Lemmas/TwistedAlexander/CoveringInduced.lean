/-
Shapiro's lemma for covering spaces: the homology of the base twisted by an induced
representation is the twisted homology of the covering space.
-/
import Canon.Lemmas.TwistedAlexander.CoveringShapiro
import Canon.Lemmas.TwistedAlexander.Orbits

/-!
# Induced coefficients and covering spaces

Let `q : Y → X` be a covering map, `y : Y` and `W` a representation of the fundamental group of
`Y` at `y` over a commutative ring `k`.  The homomorphism `q_* : π₁(Y, y) → π₁(X, q y)` induces
the representation `Ind W = k[π₁(X)] ⊗_{k[π₁(Y)]} W` of the fundamental group of `X`.

* `Rep.twistedChainsMapIso A θ`: an isomorphism `θ` of simplicial sets with an action of a group
  induces an isomorphism of the chains twisted by a representation `A`.
* `AlgebraicTopology.liftedSimplicesPushIso cov y`: the lifted simplices of `(Y, y)` are those
  of `(X, q y)` with the action restricted along `q_*`.
* `AlgebraicTopology.coveringIndTwistedChainsIso cov y W`,
  `AlgebraicTopology.coveringIndTwistedHomologyIso cov y W n`: the chains and the homology of
  `X` twisted by `Ind W` are the chains and the homology of `Y` twisted by `W`.
* `AlgebraicTopology.coveringIndTrivialHomologyIso cov y V n`: for a path connected covering
  space `Y` and a module `V`, the homology of `X` twisted by the representation induced from the
  trivial one on `V` is the singular homology of `Y` with coefficients in `V`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- An isomorphism of simplicial sets with an action of the group `G` induces an isomorphism of
the chains twisted by a representation of `G`. -/
def twistedChainsMapIso {L M : SimplicialObject (Action (Type u) G)} (θ : L ≅ M) :
    twistedChains A L ≅ twistedChains A M :=
  (((coinvariantsTensor k G).obj A).mapHomologicalComplex _).mapIso
    ((AlgebraicTopology.alternatingFaceMapComplex _).mapIso
      (Functor.isoWhiskerRight θ (linearization k G)))

end Rep

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y : Y)

/-- For a covering map `q : Y → X`, pushing lifted simplices forward along `q` is an isomorphism
of simplicial sets with an action of the fundamental group of `Y`. -/
theorem isIso_liftedSimplicesPush_of_isCoveringMap :
    IsIso (liftedSimplicesPush (⟨q, cov.continuous⟩ : C(Y, X)) y) := by
  have : ∀ n, IsIso ((liftedSimplicesPush (⟨q, cov.continuous⟩ : C(Y, X)) y).app n) := fun n => by
    have : IsIso ((liftedSimplicesPush (⟨q, cov.continuous⟩ : C(Y, X)) y).app n).hom :=
      (isIso_iff_bijective _).2 ⟨LiftedSimplex.push_injective_of_isCoveringMap cov y n,
        LiftedSimplex.push_surjective_of_isCoveringMap cov y n⟩
    exact Action.isIso_of_hom_isIso _
  exact NatIso.isIso_of_isIso_app _

/-- **The universal cover of a covering space is the universal cover of the base.**  For a
covering map `q : Y → X`, the lifted simplices of `(Y, y)` are the lifted simplices of
`(X, q y)`, with the deck transformations restricted along `q_*`. -/
def liftedSimplicesPushIso :
    liftedSimplicesAction Y y ≅ liftedSimplicesAction X (q y) ⋙
      Action.res (Type u) (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y) :=
  haveI := isIso_liftedSimplicesPush_of_isCoveringMap cov y
  asIso (liftedSimplicesPush (⟨q, cov.continuous⟩ : C(Y, X)) y)

variable (k : Type u) [CommRing k]

/-- **Shapiro's lemma for covering spaces**, for the chains.  For a covering map `q : Y → X`
and a representation `W` of the fundamental group of `Y`, the chains of `X` twisted by the
representation induced from `W` along `q_*` are isomorphic to the chains of `Y` twisted by
`W`. -/
def coveringIndTwistedChainsIso (W : Rep.{u} k (FundamentalGroup Y y)) :
    (universalCoverChains k X (q y)).coinvariantsTensorObj
        (Rep.ind (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y) W) ≅
      (universalCoverChains k Y y).coinvariantsTensorObj W :=
  Rep.twistedChainsIndIso (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y) W
      (liftedSimplicesAction X (q y)) ≪≫
    (Rep.twistedChainsMapIso W (liftedSimplicesPushIso cov y)).symm

/-- **Shapiro's lemma for covering spaces.**  For a covering map `q : Y → X` and a
representation `W` of the fundamental group of `Y`, the homology of `X` twisted by the
representation induced from `W` along `q_*` is the homology of `Y` twisted by `W`, in every
degree. -/
def coveringIndTwistedHomologyIso (W : Rep.{u} k (FundamentalGroup Y y)) (n : ℕ) :
    ((universalCoverChains k X (q y)).coinvariantsTensorObj
        (Rep.ind (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y) W)).homology n ≅
      ((universalCoverChains k Y y).coinvariantsTensorObj W).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (coveringIndTwistedChainsIso cov y k W)

/-- **The homology of a covering space as twisted homology of the base.**  For a covering map
`q : Y → X` with `Y` path connected and a module `V`, the homology of `X` twisted by the
representation `k[π₁(X)] ⊗_{k[π₁(Y)]} V` induced from the trivial representation of the
fundamental group of `Y` on `V` is the singular homology of `Y` with coefficients in `V`. -/
def coveringIndTrivialHomologyIso [PathConnectedSpace Y] (V : Type u) [AddCommGroup V]
    [Module k V] (n : ℕ) :
    ((universalCoverChains k X (q y)).coinvariantsTensorObj
        (Rep.ind (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y)
          (Rep.trivial k (FundamentalGroup Y y) V))).homology n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj (TopCat.of Y) :=
  coveringIndTwistedHomologyIso cov y k (Rep.trivial k (FundamentalGroup Y y) V) n ≪≫
    trivialTwistedHomologyIso y k V n

end AlgebraicTopology
