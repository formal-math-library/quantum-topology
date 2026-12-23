/-
Coefficients, non-vanishing and augmentation of the singular chains of oriented triangulations.
-/
import Canon.Lemmas.FiniteGauge.SectionsColouring
import Canon.Lemmas.FiniteGauge.TransgressionSphere
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.StateSum.ManifoldInvariant

/-!
# Values of the singular chain of an oriented triangulation

* `TriangulationB.Simplex.injective_toSSet`: distinct simplices of a triangulation are distinct
  singular simplices.
* `TriangulationB.Orientation.singularChain_apply_toSSet`: the coefficient of a simplex in the
  chain `∑ sign Δ • Δ` is its sign.
* `TriangulationB.Orientation.singularChain_ne_zero`: the chain is not zero when the
  triangulation has a simplex of that dimension.
* `AlgebraicTopology.mapDomain_map_injective`: the push-forward of singular chains along an
  injective continuous map is injective.
* `AlgebraicTopology.linearCombination_one_singularChainBoundary`: the sum of the coefficients
  of the boundary of a `1`-chain is zero.
* `TriangulationB.Orientation.linearCombination_one_mapDomain_singularChain`: the sum of the
  coefficients of the chain of an oriented triangulation, or of its image under a map, is the
  sum of the signs.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- Distinct simplices of a triangulation are distinct singular simplices: a simplex is
determined by the points of its vertices. -/
theorem Simplex.injective_toSSet : Function.Injective fun s : T.Simplex d => s.toSSet := by
  intro s s' h
  have hv : ∀ k, s.vertex k = s'.vertex k := fun k => by
    have h1 := FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex s k
    have h2 := FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex s' k
    have h3 : SingularSimplex.toMap s.toSSet (stdSimplex.vertex k) =
        SingularSimplex.toMap s'.toSSet (stdSimplex.vertex k) :=
      congrArg (fun σ => SingularSimplex.toMap σ (stdSimplex.vertex k)) h
    exact T.toHomeomorph_vertex_injective (h1.symm.trans (h3.trans h2))
  refine Subtype.ext (Finset.ext fun v => ?_)
  constructor
  · intro hvs
    obtain ⟨k, hk⟩ : v ∈ Set.range (s.1.orderEmbOfFin s.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hvs
    have h4 : s'.vertex k = v := (hv k).symm.trans hk
    rw [← h4]
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro hvs
    obtain ⟨k, hk⟩ : v ∈ Set.range (s'.1.orderEmbOfFin s'.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hvs
    have h4 : s.vertex k = v := (hv k).trans hk
    rw [← h4]
    exact Finset.orderEmbOfFin_mem _ _ _

/-- The coefficient of a simplex in the chain `∑ sign Δ • Δ` of an oriented triangulation is
its sign. -/
theorem Orientation.singularChain_apply_toSSet (o : T.Orientation d) (s : T.Simplex d) :
    o.singularChain s.toSSet = ((o.sign s : ℤˣ) : ℤ) := by
  classical
  rw [Orientation.singularChain, Finsupp.finsetSum_apply, Finset.sum_eq_single s]
  · rw [Finsupp.single_eq_same]
  · intro t _ hts
    rw [Finsupp.single_apply, if_neg fun h => hts (Simplex.injective_toSSet h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The chain of an oriented triangulation is not zero when the triangulation has a simplex of
that dimension. -/
theorem Orientation.singularChain_ne_zero (o : T.Orientation d) (s : T.Simplex d) :
    o.singularChain ≠ 0 := by
  intro h
  have h1 := o.singularChain_apply_toSSet s
  rw [h, Finsupp.zero_apply] at h1
  exact Units.ne_zero _ h1.symm

/-- The sum of the coefficients of the image, under a continuous map, of the chain of an
oriented triangulation is the sum of the signs of the simplices. -/
theorem Orientation.linearCombination_one_mapDomain_singularChain {Y : Type u}
    [TopologicalSpace Y] (o : T.Orientation d) (f : C(X, Y)) :
    Finsupp.linearCombination ℤ (fun _ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋d⦌ => (1 : ℤ))
        (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋d⦌))
          o.singularChain) =
      ∑ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) := by
  rw [Finsupp.linearCombination_mapDomain, Orientation.singularChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.linearCombination_single, Function.comp_apply, smul_eq_mul, mul_one]

end TriangulationB

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The push-forward of singular chains along an injective continuous map is injective. -/
theorem mapDomain_map_injective (f : C(Y, X)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective
      (Finsupp.mapDomain (M := ℤ) ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))) := by
  refine Finsupp.mapDomain_injective fun σ σ' h => ?_
  have h1 : SingularSimplex.toMap σ = SingularSimplex.toMap σ' := by
    ext z
    apply hf
    rw [← SingularSimplex.toMap_map f σ z, ← SingularSimplex.toMap_map f σ' z]
    exact congrArg (fun τ => SingularSimplex.toMap τ z) h
  rw [← SingularSimplex.ofMap_toMap σ, ← SingularSimplex.ofMap_toMap σ', h1]

/-- The sum of the coefficients of the boundary of a singular `1`-chain is zero. -/
theorem linearCombination_one_singularChainBoundary (c : singularChain X 1) :
    Finsupp.linearCombination ℤ (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ => (1 : ℤ))
        (singularChainBoundary X 1 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ a =>
    rw [singularChainBoundary_single_eq_sum_single, map_sum, Fin.sum_univ_two,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    simp
