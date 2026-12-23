/-
Straightening the small simplices of a chain over a sphere, with the tracks.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FiniteGauge.CylinderPhase
import Canon.Lemmas.Knot.Blanchfield.Straighten

/-!
# The tracks of straightening

Let `q : X → V` be a locally injective map of a Hausdorff space into a normed space.  The
homotopies that straighten the simplices of a chain are natural, so their prisms bound the
straightened chain minus the chain, up to the prisms over the boundary.

## Main definitions

* `Links5.ChainIntersection.straightChain`: the straightened chain.
* `Links5.ChainIntersection.track`: the prisms of the homotopies.

## Main results

* `Links5.ChainIntersection.singularChainBoundary_track`: the boundary of the prisms.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSubdivision
  RadialStraightening

noncomputable section

namespace Links5.ChainIntersection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
  (q : X → V) (f : V → V) {n : ℕ}

/-- The straightened simplex. -/
def straightSimplex (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  SingularSimplex.ofMap (straighten q f (SingularSimplex.toMap σ))

variable (n) in
/-- The straightened chain. -/
def straightChain : singularChain X n →ₗ[ℤ] singularChain X n :=
  Finsupp.lmapDomain ℤ ℤ (straightSimplex q f)

variable (n) in
/-- The prisms of the homotopies from the simplices of a chain to the straightened ones. -/
def track : singularChain X n →ₗ[ℤ] singularChain X (n + 1) :=
  Finsupp.linearCombination ℤ fun σ =>
    prismOperator (straightenHomotopy q f (SingularSimplex.toMap σ)) n
      (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id (Splx n))) 1)

/-- The prisms over a simplex. -/
theorem track_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    track q f n (Finsupp.single σ 1) =
      prismOperator (straightenHomotopy q f (SingularSimplex.toMap σ)) n
        (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id (Splx n))) 1) := by
  rw [track, Finsupp.linearCombination_single, one_smul]

/-- The map of a face. -/
theorem toMap_δ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      (SingularSimplex.toMap σ).comp (face n i) := by
  conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap]
  exact SingularSimplex.toMap_ofMap _

variable {q f} [T2Space X] (hq : IsLocallyInjective q)
include hq

/-- A straightening is determined by its start. -/
theorem isStraightening_unique {τ : C(Splx n, X)} {H H' : C(unitInterval × Splx n, X)}
    (h : IsStraightening q f τ H) (h' : IsStraightening q f τ H') : H = H' := by
  refine ContinuousMap.ext fun z => ?_
  obtain ⟨s, x⟩ := z
  have hpath := (T2Space.isSeparatedMap q).eq_of_comp_eq hq (A := unitInterval)
    (g₁ := fun s => H (s, x)) (g₂ := fun s => H' (s, x))
    (H.continuous.comp (Continuous.prodMk_left x)) (H'.continuous.comp (Continuous.prodMk_left x))
    (funext fun s => (h.2 (s, x)).trans (h'.2 (s, x)).symm) 0 ((h.1 x).trans (h'.1 x).symm)
  exact congrFun hpath s

/-- The homotopies are natural in faces. -/
theorem straightenHomotopy_comp_face {τ : C(Splx (n + 1), X)}
    (h : ∃ H, IsStraightening q f τ H) (i : Fin (n + 2)) :
    straightenHomotopy q f (τ.comp (face n i)) =
      (straightenHomotopy q f τ).comp ((ContinuousMap.id unitInterval).prodMap (face n i)) := by
  have h' := (isStraightening_straightenHomotopy h).comp_map i.succAbove
  exact isStraightening_unique hq (isStraightening_straightenHomotopy ⟨_, h'⟩) h'

/-- The boundary of the prisms over a simplex. -/
theorem singularChainBoundary_track_single {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌}
    (h : ∃ H, IsStraightening q f (SingularSimplex.toMap σ) H) :
    singularChainBoundary X (n + 2) (track q f (n + 1) (Finsupp.single σ 1)) =
      straightChain q f (n + 1) (Finsupp.single σ 1) - Finsupp.single σ 1 -
        track q f n (singularChainBoundary X (n + 1) (Finsupp.single σ 1)) := by
  rw [track_single, singularChainBoundary_prismOperator_succ]
  congr 1
  · congr 1
    · rw [singularChainPush_single, straightChain, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      rfl
    · rw [singularChainPush_single]
      refine congrArg (fun s => Finsupp.single s 1) (SingularSimplex.ext_toMap fun x => ?_)
      exact (isStraightening_straightenHomotopy h).1 x
  · rw [singularChainBoundary_single_succ, singularChainBoundary_single_succ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, track_single]
    congr 1
    rw [toMap_δ, straightenHomotopy_comp_face hq h, ← prismOperator_singularChainPush,
      singularChainPush_single, SingularSimplex.δ_ofMap]
    rfl

/-- **The boundary of the prisms.**  It is the straightened chain minus the chain, up to the prisms
over the boundary. -/
theorem singularChainBoundary_track {z : singularChain X (n + 1)}
    (h : ∀ σ ∈ z.support, ∃ H, IsStraightening q f (SingularSimplex.toMap σ) H) :
    singularChainBoundary X (n + 2) (track q f (n + 1) z) =
      straightChain q f (n + 1) z - z - track q f n (singularChainBoundary X (n + 1) z) := by
  have hz : z = ∑ σ ∈ z.support, z σ • Finsupp.single σ 1 := by
    conv_lhs => rw [← z.sum_single]
    simp [Finsupp.sum]
  have key := Finset.sum_congr rfl fun σ (hσ : σ ∈ z.support) =>
    congrArg (z σ • ·) (singularChainBoundary_track_single hq (h σ hσ))
  simp only [smul_sub, ← map_smul, Finset.sum_sub_distrib, ← map_sum] at key
  rwa [← hz] at key

omit hq [T2Space X] in
/-- The prisms stay where the homotopies stay. -/
theorem track_mem {S : Set X} {z : singularChain X n}
    (h : ∀ σ ∈ z.support, ∀ x, straightenHomotopy q f (SingularSimplex.toMap σ) x ∈ S) :
    track q f n z ∈ singularChainsIn X S (n + 1) := by
  rw [track, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  refine prismOperator_mem_singularChainsIn (S := univ) _ n (fun x _ t => h σ hσ (t, x)) ?_
  exact single_mem_singularChainsIn_of_forall_mem _ (fun _ => mem_univ _) _

end Links5.ChainIntersection
