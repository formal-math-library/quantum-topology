/-
Constant maps of surfaces, and the components of one disc and of two.
-/
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Manifold.Integral

/-!
# Constant maps and discs

## Main results

* `SkeinsOnBranes.Disc.eulerCharacteristic_connectedComponent`: every component of two discs is a
  disc.
* `SkeinsOnBranes.Disc.ncard_gluing`: the points at which two discs are glued.
-/

open AlgebraicTopology Set Metric Topology
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

namespace SkeinsOnBranes

/-- A map which is constant near a point pulls all forms back to zero there. -/
theorem pullbackTwoForm_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → X}
    (α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) {x : X} {p : S}
    (h : f =ᶠ[𝓝 p] fun _ => x) : Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) f α p = 0 := by
  ext v
  have h : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p = 0 := h.mfderiv_eq.trans mfderiv_const
  refine (α (f p)).map_coord_zero (m := fun i => mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (v i)) 0 ?_
  rw [h]
  rfl

/-- The integral of zero is zero. -/
theorem integral_zero {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S) :
    Manifold.integral (𝓡∂ 2) o (fun p => (0 : TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ)) = 0 := by
  unfold Manifold.integral
  split_ifs
  · refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
    exact (MeasureTheory.integral_congr_ae (.of_forall fun y => smul_zero _)).trans
      (MeasureTheory.integral_zero _ _)
  · rfl

namespace Disc

theorem eulerCharacteristic_surface : eulerCharacteristic Surface = 1 := by
  have : ContractibleSpace Surface :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Surface

theorem eulerCharacteristic_connectedComponent_surface (p : Surface) :
    eulerCharacteristic (connectedComponent p) = 1 := by
  rw [PreconnectedSpace.connectedComponent_eq_univ p]
  exact (eulerCharacteristic_congr (Homeomorph.Set.univ Surface)).trans eulerCharacteristic_surface

/-- The component of a point of the first disc is this disc. -/
theorem connectedComponent_inl (p : Surface) :
    connectedComponent (Sum.inl p : Surface ⊕ Surface) = range Sum.inl :=
  (isClopen_range_inl.connectedComponent_subset (mem_range_self p)).antisymm
    ((isPreconnected_range continuous_inl).subset_connectedComponent (mem_range_self p))

/-- The component of a point of the second disc is this disc. -/
theorem connectedComponent_inr (p : Surface) :
    connectedComponent (Sum.inr p : Surface ⊕ Surface) = range Sum.inr :=
  (isClopen_range_inr.connectedComponent_subset (mem_range_self p)).antisymm
    ((isPreconnected_range continuous_inr).subset_connectedComponent (mem_range_self p))

/-- Every component of two discs has the Euler characteristic of a disc. -/
theorem eulerCharacteristic_connectedComponent (p : Surface ⊕ Surface) :
    eulerCharacteristic (connectedComponent p) = 1 := by
  rcases p with p | p
  · rw [connectedComponent_inl]
    exact (eulerCharacteristic_congr IsEmbedding.inl.toHomeomorph.symm).trans
      eulerCharacteristic_surface
  · rw [connectedComponent_inr]
    exact (eulerCharacteristic_congr IsEmbedding.inr.toHomeomorph.symm).trans
      eulerCharacteristic_surface

theorem inl_mem_boundary_iff {p : Surface} :
    (Sum.inl p : Surface ⊕ Surface) ∈ (𝓡∂ 2).boundary (Surface ⊕ Surface) ↔
      p ∈ (𝓡∂ 2).boundary Surface :=
  Manifold.Orientation.isBoundaryPoint_inl_iff p

theorem inr_mem_boundary_iff {p : Surface} :
    (Sum.inr p : Surface ⊕ Surface) ∈ (𝓡∂ 2).boundary (Surface ⊕ Surface) ↔
      p ∈ (𝓡∂ 2).boundary Surface :=
  Manifold.Orientation.isBoundaryPoint_inr_iff p

/-- The boundary has finite subsets of any size. -/
theorem exists_boundary_points (n : ℕ) :
    ∃ A : Finset Surface, (∀ a ∈ A, a ∈ (𝓡∂ 2).boundary Surface) ∧ A.card = n := by
  have : Infinite Circle := Circle.argEquiv.infinite_iff.2
    (infinite_coe_iff.2 (Ioc_infinite (by linarith [Real.pi_pos])))
  have h : ((𝓡∂ 2).boundary Surface).Infinite := infinite_of_injective_forall_mem
    (f := fun w : Circle => (⟨w, mem_closedBall_zero_iff.2 w.norm_coe.le⟩ : Surface))
    (fun v w h => Circle.ext (congrArg val h)) fun w => (mem_boundary_iff _).2 w.norm_coe
  exact h.exists_subset_card_eq n

/-- The pairs of a point of one disc with the same point of another. -/
def gluing : Surface ↪ Sym2 (Surface ⊕ Surface) :=
  ⟨fun a => s(Sum.inl a, Sum.inr a), fun a b h => by simpa using h⟩

/-- The pairs at boundary points are disjoint and consist of boundary points. -/
theorem gluing_spec {A : Finset Surface} (hA : ∀ a ∈ A, a ∈ (𝓡∂ 2).boundary Surface)
    {p q : Surface ⊕ Surface} (h : s(p, q) ∈ A.map gluing) :
    (p ∈ (𝓡∂ 2).interior (Surface ⊕ Surface) ↔ q ∈ (𝓡∂ 2).interior (Surface ⊕ Surface)) ∧
      (p = q → p ∈ (𝓡∂ 2).interior (Surface ⊕ Surface)) ∧
      ∀ q', s(p, q') ∈ A.map gluing → q' = q := by
  have hb : ∀ r ∈ (𝓡∂ 2).boundary (Surface ⊕ Surface), r ∉ (𝓡∂ 2).interior (Surface ⊕ Surface) :=
    fun r hr => Set.disjoint_right.1 (𝓡∂ 2).disjoint_interior_boundary hr
  obtain ⟨a, ha, e⟩ := Finset.mem_map.1 h
  have hl := hb _ (inl_mem_boundary_iff.2 (hA a ha))
  have hr := hb _ (inr_mem_boundary_iff.2 (hA a ha))
  have hu (q') (h' : s(p, q') ∈ A.map gluing) : q' = q := by
    obtain ⟨b, -, e'⟩ := Finset.mem_map.1 h'
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 e' with ⟨h1, rfl⟩ | ⟨h1, h2⟩ <;> simp_all
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨iff_of_false hl hr, fun h => absurd h Sum.inl_ne_inr, hu⟩,
    ⟨iff_of_false hr hl, fun h => absurd h Sum.inr_ne_inl, hu⟩]

/-- Each disc contains one point of every pair, on its boundary. -/
theorem ncard_gluing {A : Finset Surface} (hA : ∀ a ∈ A, a ∈ (𝓡∂ 2).boundary Surface)
    (p : Surface ⊕ Surface) :
    ({q ∈ connectedComponent p | ∃ n ∈ A.map gluing, q ∈ n} ∩
        (𝓡∂ 2).interior (Surface ⊕ Surface)).ncard = 0 ∧
      ({q ∈ connectedComponent p | ∃ n ∈ A.map gluing, q ∈ n} ∩
        (𝓡∂ 2).boundary (Surface ⊕ Surface)).ncard = A.card := by
  have key (i : Surface → Surface ⊕ Surface) (hi : Function.Injective i)
      (hb : ∀ a, i a ∈ (𝓡∂ 2).boundary (Surface ⊕ Surface) ↔ a ∈ (𝓡∂ 2).boundary Surface) :
      (i '' A ∩ (𝓡∂ 2).interior (Surface ⊕ Surface)).ncard = 0 ∧
        (i '' A ∩ (𝓡∂ 2).boundary (Surface ⊕ Surface)).ncard = A.card := by
    have h1 : i '' (A : Set Surface) ⊆ (𝓡∂ 2).boundary (Surface ⊕ Surface) := by
      rintro _ ⟨a, ha, rfl⟩
      exact (hb a).2 (hA a ha)
    have h2 : i '' (A : Set Surface) ∩ (𝓡∂ 2).interior (Surface ⊕ Surface) = ∅ :=
      (Set.disjoint_left.2 fun r hr => Set.disjoint_right.1
        (𝓡∂ 2).disjoint_interior_boundary (h1 hr)).inter_eq
    rw [h2, inter_eq_left.2 h1, ncard_image_of_injective _ hi, ncard_coe_finset]
    exact ⟨ncard_empty _, rfl⟩
  have hm (q : Surface ⊕ Surface) : (∃ n ∈ A.map gluing, q ∈ n) ↔
      ∃ a ∈ A, q = Sum.inl a ∨ q = Sum.inr a :=
    ⟨fun ⟨n, hn, hq⟩ => (Finset.mem_map.1 hn).elim fun a ha =>
        ⟨a, ha.1, Sym2.mem_iff.1 (show q ∈ gluing a from ha.2 ▸ hq)⟩,
      fun ⟨a, ha, hq⟩ => ⟨_, Finset.mem_map_of_mem _ ha, Sym2.mem_iff.2 hq⟩⟩
  simp only [hm]
  rcases p with p | p
  · convert key Sum.inl Sum.inl_injective fun _ => inl_mem_boundary_iff using 4 <;>
      (ext (q | q) <;> simp [connectedComponent_inl])
  · convert key Sum.inr Sum.inr_injective fun _ => inr_mem_boundary_iff using 4 <;>
      (ext (q | q) <;> simp [connectedComponent_inr])

end Disc

end SkeinsOnBranes
