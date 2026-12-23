import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Published5.StringNet.Legs

/-!
# The class of a graph with a boundary value

## Main results

* `Published5.StringNet.GraphWithLegs.ext_toGraphData`: graphs with the same data are equal.
* `Published5.StringNet.SpaceWithLegs.hom_ext`: linear maps on the classes of graphs.
* `Published5.StringNet.SpaceWithLegs.exists_sum`: the classes of graphs span the space.
* `Published5.StringNet.SpaceWithLegs.sum_smul_mk`: null combinations have the class zero.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U}

/-- Graphs with one boundary value and the same data are equal. -/
theorem GraphWithLegs.ext_toGraphData {G G' : GraphWithLegs σ U V}
    (h : G.toGraphData = G'.toGraphData) : G = G' := by
  obtain ⟨G, hG⟩ := G
  obtain ⟨G', hG'⟩ := G'
  obtain rfl := colouredGraph_ext h
  rfl

variable {k : Type w} [Field k] [Linear k C] [PivotalCategoryB C]

/-- Linear maps on a string-net space are equal if they are equal on the classes of graphs. -/
theorem SpaceWithLegs.hom_ext {N : Type*} [AddCommGroup N] [Module k N]
    {f g : SpaceWithLegs k σ U V →ₗ[k] N}
    (h : ∀ G, f (SpaceWithLegs.mk k G) = g (SpaceWithLegs.mk k G)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring (h G))

/-- Every element of a string-net space is a combination of classes of graphs. -/
theorem SpaceWithLegs.exists_sum (z : SpaceWithLegs k σ U V) :
    ∃ (n : ℕ) (x : Fin n → k) (G : Fin n → GraphWithLegs σ U V),
      ∑ i, x i • SpaceWithLegs.mk k (G i) = z := by
  have h : z ∈ Submodule.span k (range (SpaceWithLegs.mk k (σ := σ) (U := U) (V := V))) := by
    obtain ⟨l, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [← l.sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun G _ => ?_
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨G, rfl⟩)
  obtain ⟨n, x, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose G hG using fun i => (g i).2
  exact ⟨n, x, G, Finset.sum_congr rfl fun i _ => by rw [hG]⟩

/-- The class of a combination of graphs. -/
theorem SpaceWithLegs.mk_sum {n : ℕ} (x : Fin n → k) (G : Fin n → GraphWithLegs σ U V) :
    (Submodule.Quotient.mk (∑ i, Finsupp.single (G i) (x i)) : SpaceWithLegs k σ U V) =
      ∑ i, x i • SpaceWithLegs.mk k (G i) := by
  rw [← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SpaceWithLegs.mk, ← Submodule.mkQ_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul,
    mul_one]

variable (k) in
/-- The classes of the members of a null combination add up to zero. -/
theorem SpaceWithLegs.sum_smul_mk {n : ℕ} {x : Fin n → k} {G : Fin n → GraphWithLegs σ U V}
    {M : List (Leg C)} {h : ℂ → S} {y : Fin n → (𝟙_ C ⟶ legsObj M)} (hd : IsEmbeddedDisc σ U h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (G i) = 0 := by
  rw [← SpaceWithLegs.mk_sum, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩

end Published5.StringNet
