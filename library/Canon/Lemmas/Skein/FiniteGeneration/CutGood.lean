/-
Core systems in general position with respect to a cut system of a surface, and their complexity.
-/
import Canon.Lemmas.Skein.FiniteGeneration.PlaneChart
import Canon.Lemmas.Skein.FiniteGeneration.LocalResolution
import Canon.Lemmas.Skein.FiniteGeneration.StackProduct
import Canon.Lemmas.Skein.Height

/-!
# Core systems in general position with respect to a cut system

Let `cs` be a cut system of the oriented surface `F` (`Skein.CutSystem`).  A core system of the
thickened surface `F × ℝ` is in general position with respect to `cs` when its shadows are
regular, cross every edge transversally, miss the end points of the edges and have no crossing on
an edge.  Its complexity is the number of its points over the edges.  These are the class of
core systems and the complexity of the induction which proves that the skein algebra of `F` is
finitely generated (`Skein.SkeinAlgebra.finiteType_of_complexity`).

Both notions depend only on the set of points of the core system over a neighbourhood of the
edges, so that they are kept when crossings of the shadows are resolved away from the edges.

## Main definitions

* `Skein.CutSystem.graph`: the union of the edges of a cut system.
* `Skein.CutSystem.hits cs c`: the points of the curves `c` over the edges.
* `Skein.CutSystem.complexity cs c`: their number.
* `Skein.CutSystem.IsGood cs o c`: the core system `c` is in general position with respect to
  the cut system.

## Main results

* `Skein.CutSystem.IsGood.single`: the single curves of a core system in general position.
* `Skein.CutSystem.IsGood.of_points`: a core system with regular shadows without crossings which
  has the points of a core system in general position over a neighbourhood of the edges is in
  general position, with the same points over the edges.
* `Skein.CutSystem.IsGood.coreSpan_le_of_forall`: a submodule of the skein algebra which
  contains the spans of the core systems in general position without crossings that have the
  points of `c` over the edges contains the span of `c`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.CutSystem

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The **graph** of a cut system: the union of its edges. -/
def graph (cs : CutSystem I F) : Set F :=
  ⋃ a, cs.edgeSet a

/-- A point of the graph lies on an edge. -/
theorem mem_graph_iff (cs : CutSystem I F) {z : F} : z ∈ cs.graph ↔ ∃ a, z ∈ cs.edgeSet a :=
  mem_iUnion

/-- The points of the curves `c` of the thickened surface which lie over the edges of the cut
system. -/
def hits (cs : CutSystem I F) {n : ℕ} (c : Fin n → ℝ → F × ℝ) : Set (F × ℝ) :=
  {x | (∃ i s, c i s = x) ∧ x.1 ∈ cs.graph}

/-- The **complexity** of a system of curves of the thickened surface with respect to a cut
system: the number of its points over the edges (zero if there are infinitely many). -/
def complexity (cs : CutSystem I F) {n : ℕ} (c : Fin n → ℝ → F × ℝ) : ℕ :=
  (cs.hits c).ncard

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The core system `c` of the thickened surface `F × ℝ` is **in general position** with respect
to the cut system: its shadows on `F` are regular; where a shadow meets an edge, its second
coordinate in the plane chart around the edge has nonzero derivative, so that the shadow crosses
the edge transversally; no shadow passes through an end point of an edge; and no crossing of the
shadows lies on an edge. -/
structure IsGood (cs : CutSystem I F) (o : Manifold.Orientation I F) {n : ℕ}
    (c : Fin n → ℝ → F × ℝ) : Prop where
  /-- The curves form a core system. -/
  isCoreSystem : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c
  /-- The shadows are regular. -/
  isRegularOver : IsRegularOver (thickenedOrientation o) Prod.fst c univ
  /-- The shadows cross the edges transversally. -/
  deriv_ne_zero : ∀ a i s, (c i s).1 ∈ cs.edgeSet a →
    deriv (fun t => (planeCoord (cs.edge a) (c i t).1).2) s ≠ 0
  /-- The shadows miss the end points of the edges. -/
  ne_end : ∀ a, ∀ x ∈ edgeEnds (cs.ray a), ∀ i s, (c i s).1 ≠ cs.edge a (x, 0)
  /-- No crossing of the shadows lies on an edge. -/
  disjoint_crossingSet : Disjoint (crossingSet Prod.fst c) cs.graph

end Skein.CutSystem

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The shadows of a subsystem of a system of curves with regular shadows are regular. -/
theorem IsRegularOver.reindex {o : Manifold.Orientation I M} {p : M → F} {n n' : ℕ}
    {c : Fin n → ℝ → M} {Q : Set F} (h : IsRegularOver o p c Q) {σ : Fin n' → Fin n}
    (hσ : Injective σ) : IsRegularOver o p (fun j => c (σ j)) Q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e ψ hψ j s hQ hs => h1 e ψ hψ (σ j) s hQ hs,
    fun e ψ hψ i j s s' hQ hs hss hne => h2 e ψ hψ (σ i) (σ j) s s' hQ hs hss
      fun hk => hne ⟨hσ hk.1, hk.2⟩, fun i j k s s' s'' hQ hss hss' => ?_⟩
  rcases h3 (σ i) (σ j) (σ k) s s' s'' hQ hss hss' with hk | hk | hk
  · exact Or.inl ⟨hσ hk.1, hk.2⟩
  · exact Or.inr (Or.inl ⟨hσ hk.1, hk.2⟩)
  · exact Or.inr (Or.inr ⟨hσ hk.1, hk.2⟩)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace F] in
/-- The crossings of the shadows of a subsystem are crossings of the shadows of the system. -/
theorem crossingSet_reindex_subset {p : M → F} {n n' : ℕ} (c : Fin n → ℝ → M)
    {σ : Fin n' → Fin n} (hσ : Injective σ) :
    crossingSet p (fun j => c (σ j)) ⊆ crossingSet p c := by
  rintro y ⟨i, j, s, s', hs, hs', hne⟩
  exact ⟨σ i, σ j, s, s', hs, hs', fun hk => hne ⟨hσ hk.1, hk.2⟩⟩

end Skein.Fibred

namespace Skein.CutSystem

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {cs : CutSystem I F} {o : Manifold.Orientation I F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The points over the edges of a subsystem are points over the edges of the system. -/
theorem hits_reindex_subset (cs : CutSystem I F) {n n' : ℕ} (c : Fin n → ℝ → F × ℝ)
    (σ : Fin n' → Fin n) : cs.hits (fun j => c (σ j)) ⊆ cs.hits c := by
  rintro x ⟨⟨j, s, rfl⟩, hx⟩
  exact ⟨⟨σ j, s, rfl⟩, hx⟩

/-- A subsystem of a core system in general position is in general position. -/
theorem IsGood.reindex {n n' : ℕ} {c : Fin n → ℝ → F × ℝ} (h : cs.IsGood o c)
    {σ : Fin n' → Fin n} (hσ : Injective σ) : cs.IsGood o fun j => c (σ j) where
  isCoreSystem := h.isCoreSystem.reindex hσ
  isRegularOver := h.isRegularOver.reindex hσ
  deriv_ne_zero a j s hs := h.deriv_ne_zero a (σ j) s hs
  ne_end a x hx j s := h.ne_end a x hx (σ j) s
  disjoint_crossingSet := h.disjoint_crossingSet.mono_left (crossingSet_reindex_subset c hσ)

/-- Every single curve of a core system in general position is in general position. -/
theorem IsGood.single {n : ℕ} {c : Fin n → ℝ → F × ℝ} (h : cs.IsGood o c) (i : Fin n) :
    cs.IsGood o fun _ : Fin 1 => c i :=
  h.reindex fun a b _ => Subsingleton.elim a b

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The shadows of a core system lie in the interior of the surface. -/
theorem _root_.Skein.Fibred.IsCoreSystem.fst_mem_interior {n : ℕ} {c : Fin n → ℝ → F × ℝ}
    (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) (i : Fin n) (s : ℝ) : (c i s).1 ∈ I.interior F :=
  Height.mem_interior_prod_real_iff.1 (hc.2.2.2.2 i s)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- An edge of a cut system lies in its graph. -/
theorem edgeSet_subset_graph (cs : CutSystem I F) (a : cs.Edge) : cs.edgeSet a ⊆ cs.graph :=
  subset_iUnion (fun a => cs.edgeSet a) a

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The closure of the graph of a cut system consists of the graph and of boundary points of the
surface. -/
theorem closure_graph_subset (cs : CutSystem I F) : closure cs.graph ⊆ cs.graph ∪ I.boundary F := by
  rw [graph, closure_iUnion_of_finite]
  refine iUnion_subset fun a => (cs.closure_edgeSet_subset a).trans ?_
  exact union_subset_union_left _ (cs.edgeSet_subset_graph a)

/-- **General position depends only on the points near the edges.**  Let `c` be a core system in
general position with respect to the cut system, and let `c'` be a core system with regular
shadows without crossings which has, over an open set `W` containing the edges, the same points
as `c`.  Then `c'` is in general position, and it has the same points over the edges as `c`. -/
theorem IsGood.of_points [T2Space F] {n n' : ℕ} {c : Fin n → ℝ → F × ℝ}
    {c' : Fin n' → ℝ → F × ℝ} (h : cs.IsGood o c) (hc' : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c')
    (hreg : IsRegularOver (thickenedOrientation o) Prod.fst c' univ)
    (hcross : crossingSet Prod.fst c' = ∅) {W : Set F} (hW : IsOpen W) (hGW : cs.graph ⊆ W)
    (hpts : ∀ x : F × ℝ, x.1 ∈ W → ((∃ i s, c' i s = x) ↔ ∃ i s, c i s = x)) :
    cs.IsGood o c' ∧ cs.hits c' = cs.hits c := by
  refine ⟨⟨hc', hreg, fun a j s₀ hs₀ => ?_, fun a x hx j s hjs => ?_, ?_⟩, ?_⟩
  · have hW' : IsOpen (Prod.fst ⁻¹' W : Set (F × ℝ)) := hW.preimage continuous_fst
    have hmem : c' j s₀ ∈ (Prod.fst ⁻¹' W : Set (F × ℝ)) :=
      hGW (cs.edgeSet_subset_graph a hs₀)
    refine h.isCoreSystem.deriv_comp_ne_zero_of_forall hc' hW'
      (fun x hx hx' => (hpts x hx).1 hx') hmem
      (f := fun x : F × ℝ => (planeCoord (cs.edge a) x.1).2) fun i s his => ?_
    exact h.deriv_ne_zero a i s (by rw [his]; exact hs₀)
  · have hmem : (c' j s).1 ∈ W := by
      rw [hjs]
      exact hGW (cs.edgeSet_subset_graph a
        (cs.mem_edgeSet_iff.2 ⟨x, edgeEnds_subset_edgeDom _ hx, rfl⟩))
    obtain ⟨i, s', his⟩ := (hpts _ hmem).1 ⟨j, s, rfl⟩
    exact h.ne_end a x hx i s' (by rw [his]; exact hjs)
  · rw [hcross]
    exact empty_disjoint _
  · ext x
    constructor
    · rintro ⟨hx, hxG⟩
      exact ⟨(hpts x (hGW hxG)).1 hx, hxG⟩
    · rintro ⟨hx, hxG⟩
      exact ⟨(hpts x (hGW hxG)).2 hx, hxG⟩

/-- **Resolving the crossings of a core system in general position.**  Let `c` be a core system
in general position with respect to the cut system, and let `T` be a submodule of the skein
algebra which contains the classes of the framed links on every core system in general position
whose shadows have no crossings and which has the same points over the edges as `c`.  Then `T`
contains the classes of the framed links with cores `c`: the crossings of the shadows of `c` are
resolved one at a time, away from the edges. -/
theorem IsGood.coreSpan_le_of_forall [T2Space F] (hE : Module.finrank ℝ E = 2) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {c : Fin n → ℝ → F × ℝ} (h : cs.IsGood o c)
    (T : Submodule R (SkeinModule (thickenedOrientation o) R A))
    (hT : ∀ (n' : ℕ) (c' : Fin n' → ℝ → F × ℝ), cs.IsGood o c' →
      crossingSet Prod.fst c' = ∅ → cs.hits c' = cs.hits c →
      coreSpan (thickenedOrientation o) R A c' ≤ T) :
    coreSpan (thickenedOrientation o) R A c ≤ T := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  refine coreSpan_le_of_forall_crossingSet_eq_empty (isFibred_fst hE o) hE3 R A
    (G := closure cs.graph) isClosed_closure T h.isCoreSystem h.isRegularOver ?_ ?_
  · refine disjoint_left.2 fun y hy hyG => ?_
    rcases cs.closure_graph_subset hyG with hyG | hyB
    · exact disjoint_left.1 h.disjoint_crossingSet hy hyG
    · obtain ⟨i, j, s, s', hs, -, -⟩ := hy
      have hint : y ∈ I.interior F := hs ▸ h.isCoreSystem.fst_mem_interior i s
      rw [← ModelWithCorners.compl_interior] at hyB
      exact hyB hint
  · rintro n' c' hc' hreg' hcross' ⟨W, hW, hGW, hpts⟩
    obtain ⟨hgood, hhits⟩ := h.of_points hc' hreg' hcross' hW (subset_closure.trans hGW) hpts
    exact hT n' c' hgood hcross' hhits

end Skein.CutSystem
