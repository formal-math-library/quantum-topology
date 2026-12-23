/-
The cellular chain complex of a covering is that of the lifted CW structure.
-/
import Canon.Lemmas.SharedLemmasB.CoveringCW
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.CWComplex.SkeletonPairComparison
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The cellular chain complex of a covering

Let `p : E → X` be a regular covering with group `G` of a CW complex. With the action of `G`
forgotten, the complex `Topology.CWComplex.coveringCellularChainComplex` over the group ring is the
cellular chain complex `Topology.RelCWComplex.cellularChainComplex` of the space `E` with the CW
structure whose characteristic maps are the lifts of those of `X`.

## Main definitions and results

* `SharedLemmasB.CoveringCW.complexIso`: the isomorphism.
* `SharedLemmasB.CoveringCW.nonempty_restrictScalars_iso`: the two complexes are isomorphic.
-/

open CategoryTheory Set AlgebraicTopology Topology Topology.RelCWComplex

universe u u' v w

noncomputable section

namespace SharedLemmasB.CoveringCW

section Forget

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] {p : E → X} (C : Set X) {D : Set X} [RelCWComplex C D]
  (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The equivariant chains with the action of the group forgotten. -/
def forgetLinearEquiv (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap R (MonoidAlgebra R G))).obj
      (ModuleCat.of _ (deckRepresentation R C G hp n).asModule) ≃ₗ[R]
    cellularChainGroup R p C n where
  toFun x := (deckRepresentation R C G hp n).asModuleEquiv x
  invFun x := (deckRepresentation R C G hp n).asModuleEquiv.symm x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r _ :=
    ((deckRepresentation R C G hp n).asModuleEquiv_map_smul _ _).trans
      (LinearMap.congr_fun ((deckRepresentation R C G hp n).asAlgebraHom.commutes r) _)

/-- The equivariant cellular chain complex with the action of the group forgotten. -/
def forgetIso (hp : ∀ (g : G) (e : E), p (g • e) = p e) :
    ((ModuleCat.restrictScalars (algebraMap R (MonoidAlgebra R G))).mapHomologicalComplex _).obj
      (equivariantCellularComplex R C G hp) ≅ cellularChainComplexB R p C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (forgetLinearEquiv R C G hp n).toModuleIso)
    (fun i j hij => by
      have hij' : j + 1 = i := hij
      subst hij'
      have hd : (cellularChainComplexB R p C).d (j + 1) j = cellularDifferential R p C j :=
        ChainComplex.of_d _ _ j
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact (congrArg (fun f : cellularChainGroup R p C (j + 1) ⟶ cellularChainGroup R p C j =>
        f.hom x) hd).trans (equivariantCellularComplex_d_hom_apply R C G hp j x).symm)

end Forget

section Filtration

variable (R : Type v) [CommRing R] {E : Type u} [TopologicalSpace E]

/-- The cellular chain complex of a filtration. -/
def filtrationComplex (S : ℕ → Set E) (hS : ∀ n, S n ⊆ S (n + 1)) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => relativeHomology R (S (n + 1)) (S n) (hS n) n)
    (fun n => relativeHomology.boundary R (S (n + 2)) (S (n + 1)) (hS (n + 1)) n ≫
      relativeHomology.fromAbsolute R (S (n + 1)) (S n) (hS n) n)
    fun n => comp_comp_eq_zero_of_middle _ _ _ _
      (relativeHomology.fromAbsolute_comp_boundary R _ _ _ n)

/-- The cellular chain complex depends on the filtration alone. -/
theorem cellularChainComplexB_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {p : E → X} {q : E → Y} {C D : Set X} {C' D' : Set Y}
    [RelCWComplex C D] [RelCWComplex C' D']
    (h : liftedSkeletonLT p C = liftedSkeletonLT q C') :
    cellularChainComplexB R p C = cellularChainComplexB R q C' := by
  have key : ∀ (S T : ℕ → Set E) (hS : ∀ n, S n ⊆ S (n + 1)) (hT : ∀ n, T n ⊆ T (n + 1)),
      S = T → filtrationComplex R S hS = filtrationComplex R T hT := by
    rintro S _ hS hT rfl
    rfl
  exact key _ _ (liftedSkeletonLT_subset_succ p C) (liftedSkeletonLT_subset_succ q C') h

end Filtration

/-- **The cellular chain complex of a regular covering**, with the action of the group forgotten,
is the cellular chain complex of its total space with the lifted CW structure. -/
def complexIso {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]
    (hp : IsQuotientCoveringMap p G) :
    haveI := hp.isCoveringMap.t2Space
    letI := cwComplex hp.isCoveringMap
    ((ModuleCat.restrictScalars (algebraMap ℤ (MonoidAlgebra ℤ G))).mapHomologicalComplex _).obj
      (CWComplex.coveringCellularChainComplex hp) ≅ cellularChainComplex ℤ (univ : Set E) :=
  haveI := hp.isCoveringMap.t2Space
  letI := cwComplex hp.isCoveringMap
  haveI := hp.toContinuousConstSMul
  forgetIso ℤ univ G (fun g _ => hp.map_smul g) ≪≫
    eqToIso (cellularChainComplexB_congr ℤ (funext fun n =>
      (coe_skeletonLT hp.isCoveringMap n).symm)) ≪≫
    cellularChainComplexBIso ℤ (univ : Set E)

/-- **The cellular chain complex of a regular covering** is, as a complex of abelian groups, the
cellular chain complex of its total space with the lifted CW structure. -/
theorem nonempty_restrictScalars_iso {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]
    (hp : IsQuotientCoveringMap p G) :
    haveI := hp.isCoveringMap.t2Space
    letI := cwComplex hp.isCoveringMap
    Nonempty (((ModuleCat.restrictScalars
      (algebraMap ℤ (MonoidAlgebra ℤ G))).mapHomologicalComplex _).obj
        (CWComplex.coveringCellularChainComplex hp) ≅ cellularChainComplex ℤ (univ : Set E)) :=
  ⟨complexIso hp⟩

end SharedLemmasB.CoveringCW
