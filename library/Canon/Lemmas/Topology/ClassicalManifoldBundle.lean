/-
Manifolds in the sense of open neighbourhoods homeomorphic to Euclidean space or to the closed
half-space: charts, connectedness, and the dimension of the fibre of a bundle over the circle.
-/
import Canon.Geometry.Manifold.Topological
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Manifolds by open neighbourhoods, and bundles over the circle

`Topology.IsManifoldWithBoundary n X` asks a second countable Hausdorff space `X` for an open
neighbourhood of each point that is homeomorphic to `ℝⁿ` or to the closed upper half-space
(`Topology.upperHalfSpace n`).  This file relates that formulation to open partial
homeomorphisms (charts in Mathlib's sense) and draws the consequences that tests of fibred knots
need.

## Main results

* `OpenPartialHomeomorph.exists_isOpen_homeomorph_euclideanSpace`: a point in the domain of a
  chart to `ℝⁿ` has an open neighbourhood homeomorphic to the whole of `ℝⁿ`.
* `Topology.isManifoldWithBoundary_of_forall_exists_chart`: a Hausdorff space in which every
  point lies in the domain of a chart to `ℝⁿ` is a manifold in the above sense.
* `Topology.IsManifoldWithBoundary.exists_chart_nonempty_source`: a nonempty manifold has a chart
  to `ℝⁿ` with nonempty domain (around an interior point).
* `Topology.IsManifoldWithBoundary.pathConnectedSpace`: a connected manifold is path-connected.
* `Topology.IsManifoldWithBoundary.add_one_eq_of_trivialization`: if a space charted on `ℝᵐ`
  is the total space of a map to the circle that has a local trivialisation with fibre a nonempty
  `n`-dimensional manifold, then `n + 1 = m`.
* `Topology.IsManifoldWithBoundary.add_one_eq_of_isFiberBundle_compl`,
  `Topology.IsManifoldWithBoundary.eq_zero_of_isFiberBundle_range`: the same count for a bundle
  on the complement of a closed subset, and on an embedded circle.
* `Bundle.Trivialization.compactSpace_of_forall`: a bundle with compact Hausdorff base and compact
  fibre has a compact total space.
* `Bundle.Trivialization.not_compactSpace_of_forall_compl`: the fibre of a bundle over the circle
  on the complement of a compact proper nonempty subset of a connected Hausdorff space is not
  compact.
-/

open Set Metric Topology Bundle
open scoped Manifold

/-- **A chart gives a neighbourhood homeomorphic to the whole Euclidean space.**  A point `x` in
the domain of an open partial homeomorphism from a space `X` to `ℝⁿ` has an open neighbourhood
in `X` that is homeomorphic to `ℝⁿ`: the preimage of a small ball around the image of `x`. -/
theorem OpenPartialHomeomorph.exists_isOpen_homeomorph_euclideanSpace {X : Type*}
    [TopologicalSpace X] {n : ℕ} (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {x : X}
    (hx : x ∈ Φ.source) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
  let Ψ := Φ.trans (OpenPartialHomeomorph.univBall (Φ x) r).symm
  have hΨt : Ψ.target = univ := by
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.univBall_source, OpenPartialHomeomorph.symm_symm]
    refine eq_univ_of_forall fun y => ⟨mem_univ _, hball ?_⟩
    have hy : OpenPartialHomeomorph.univBall (Φ x) r y ∈
        (OpenPartialHomeomorph.univBall (Φ x) r).target :=
      (OpenPartialHomeomorph.univBall (Φ x) r).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ y)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at hy
  have hxΨ : x ∈ Ψ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hx, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.univBall_target _ hr]
    exact mem_ball_self hr
  exact ⟨Ψ.source, Ψ.open_source, hxΨ,
    ⟨Ψ.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr hΨt).trans (Homeomorph.Set.univ _))⟩⟩

namespace Topology

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A second countable Hausdorff space in which every point lies in the domain of an open partial
homeomorphism to `ℝⁿ` is an `n`-manifold (without boundary points) in the sense of
`Topology.IsManifoldWithBoundary`. -/
theorem isManifoldWithBoundary_of_forall_exists_chart [T2Space X] [SecondCountableTopology X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) :
    IsManifoldWithBoundary n X where
  t2Space := inferInstance
  secondCountableTopology := inferInstance
  exists_homeomorph x := by
    obtain ⟨Φ, hΦ⟩ := h x
    obtain ⟨U, hU, hxU, hUh⟩ := Φ.exists_isOpen_homeomorph_euclideanSpace hΦ
    exact ⟨U, hU, hxU, Or.inl hUh⟩

/-- The closed upper half-space is convex. -/
theorem upperHalfSpace_convex (n : ℕ) : Convex ℝ (upperHalfSpace n) := by
  intro x hx y hy a b ha hb _ i hi
  have h1 := hx i hi
  have h2 := hy i hi
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  positivity

/-- The origin lies in the closed upper half-space. -/
theorem zero_mem_upperHalfSpace (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ upperHalfSpace n :=
  fun _ _ => le_rfl

/-- The open upper half-space, the points whose last coordinate is positive, is open in `ℝⁿ`. -/
theorem isOpen_setOf_forall_pos (n : ℕ) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < y i} := by
  have h : {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < y i} =
      ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | (i : ℕ) + 1 = n → 0 < y i} := by
    ext y
    exact ⟨fun hy => mem_iInter.2 hy, fun hy => mem_iInter.1 hy⟩
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases hi : (i : ℕ) + 1 = n
  · have h2 : {y : EuclideanSpace ℝ (Fin n) | (i : ℕ) + 1 = n → 0 < y i} =
        {y : EuclideanSpace ℝ (Fin n) | 0 < y i} := by
      ext y
      exact ⟨fun hy => hy hi, fun hy _ => hy⟩
    rw [h2]
    exact isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  · have h2 : {y : EuclideanSpace ℝ (Fin n) | (i : ℕ) + 1 = n → 0 < y i} = univ := by
      ext y
      exact ⟨fun _ => mem_univ y, fun _ hi' => absurd hi' hi⟩
    rw [h2]
    exact isOpen_univ

/-- **A nonempty manifold has a chart around an interior point.**  If `X` is a nonempty
`n`-manifold in the sense of `Topology.IsManifoldWithBoundary`, some open partial homeomorphism
from `X` to `ℝⁿ` has a nonempty domain: a neighbourhood homeomorphic to `ℝⁿ` is such a domain,
and in a neighbourhood homeomorphic to the closed half-space the points that correspond to the
open half-space form one. -/
theorem IsManifoldWithBoundary.exists_chart_nonempty_source [Nonempty X]
    (h : IsManifoldWithBoundary n X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), Φ.source.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, hxU, hUh⟩ := h.exists_homeomorph x
  rcases hUh with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · have hne : Nonempty (⟨U, hU⟩ : TopologicalSpace.Opens X) := ⟨⟨x, hxU⟩⟩
    refine ⟨((⟨U, hU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe hne).symm.trans
      φ.toOpenPartialHomeomorph, x, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact ⟨hxU, mem_univ _⟩
  · have hne : Nonempty (⟨U, hU⟩ : TopologicalSpace.Opens X) := ⟨⟨x, hxU⟩⟩
    let V : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < y i}
    have hV : IsOpen V := isOpen_setOf_forall_pos n
    let W : Set ↥(upperHalfSpace n) := Subtype.val ⁻¹' V
    have hW : IsOpen W := hV.preimage continuous_subtype_val
    let y₀ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm fun _ => 1
    have hy₀V : y₀ ∈ V := fun i _ => by
      show (0 : ℝ) < (EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ => 1) i
      simp
    have hy₀ : y₀ ∈ upperHalfSpace n := fun i hi => (hy₀V i hi).le
    have hneW : Nonempty (⟨W, hW⟩ : TopologicalSpace.Opens ↥(upperHalfSpace n)) :=
      ⟨⟨⟨y₀, hy₀⟩, hy₀V⟩⟩
    let g : (⟨W, hW⟩ : TopologicalSpace.Opens ↥(upperHalfSpace n)) → EuclideanSpace ℝ (Fin n) :=
      fun w => ((w : ↥(upperHalfSpace n)) : EuclideanSpace ℝ (Fin n))
    have hg : IsOpenEmbedding g := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      have hr : range g = V := by
        ext y
        constructor
        · rintro ⟨w, rfl⟩
          exact w.2
        · intro hy
          exact ⟨⟨⟨y, fun i hi => (hy i hi).le⟩, hy⟩, rfl⟩
      rw [hr]
      exact hV
    let c : OpenPartialHomeomorph ↥(upperHalfSpace n) (EuclideanSpace ℝ (Fin n)) :=
      ((⟨W, hW⟩ : TopologicalSpace.Opens ↥(upperHalfSpace n)).openPartialHomeomorphSubtypeCoe
        hneW).symm.trans (hg.toOpenPartialHomeomorph g)
    have hc : (⟨y₀, hy₀⟩ : ↥(upperHalfSpace n)) ∈ c.source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      exact ⟨hy₀V, mem_univ _⟩
    let Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)) :=
      ((⟨U, hU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe hne).symm.trans
        (φ.toOpenPartialHomeomorph.trans c)
    refine ⟨Ψ, ((φ.symm ⟨y₀, hy₀⟩ : U) : X), ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    refine ⟨(φ.symm ⟨y₀, hy₀⟩).2, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_preimage]
    have h1 : ((⟨U, hU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe hne).symm
        ((φ.symm ⟨y₀, hy₀⟩ : U) : X) = φ.symm ⟨y₀, hy₀⟩ :=
      ((⟨U, hU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe hne).left_inv
        (mem_univ _)
    rw [h1]
    show φ (φ.symm ⟨y₀, hy₀⟩) ∈ c.source
    rw [Homeomorph.apply_symm_apply]
    exact hc

/-- **A connected manifold is path-connected.**  In a manifold in the sense of
`Topology.IsManifoldWithBoundary` every point has a path-connected open neighbourhood, so the
path components are open. -/
theorem IsManifoldWithBoundary.pathConnectedSpace [ConnectedSpace X]
    (h : IsManifoldWithBoundary n X) : PathConnectedSpace X := by
  have hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, Joined x u := by
    intro x
    obtain ⟨U, hU, hxU, hUh⟩ := h.exists_homeomorph x
    have hpc : PathConnectedSpace U := by
      rcases hUh with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · exact φ.symm.surjective.pathConnectedSpace φ.symm.continuous
      · have : PathConnectedSpace ↥(upperHalfSpace n) :=
          isPathConnected_iff_pathConnectedSpace.1
            ((upperHalfSpace_convex n).isPathConnected ⟨0, zero_mem_upperHalfSpace n⟩)
        exact φ.symm.surjective.pathConnectedSpace φ.symm.continuous
    refine ⟨U, hU, hxU, fun u hu => ?_⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x, hxU⟩ : U) ⟨u, hu⟩
    exact ⟨γ.map continuous_subtype_val⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hclopen : IsClopen {y : X | Joined x₀ y} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨U, hU, hyU, hUj⟩ := hloc y
      exact ⟨U, fun u hu hx₀u => hy (hx₀u.trans (hUj u hu).symm), hU, hyU⟩
    · rw [isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨U, hU, hyU, hUj⟩ := hloc y
      exact ⟨U, fun u hu => Joined.trans hy (hUj u hu), hU, hyU⟩
  have huniv := hclopen.eq_univ ⟨x₀, Joined.refl x₀⟩
  have hall : ∀ y : X, Joined x₀ y := fun y => by
    have : y ∈ {y : X | Joined x₀ y} := huniv ▸ mem_univ y
    exact this
  exact ⟨⟨x₀⟩, fun x y => (hall x).symm.trans (hall y)⟩

/-- **The dimension of the fibre of a bundle over the circle.**  Let `E` be a space charted on
`ℝᵐ` and `p : E → Circle` a map with a local trivialisation, over a nonempty open subset of the
circle, whose fibre `F` is a nonempty `n`-manifold in the sense of
`Topology.IsManifoldWithBoundary`.  Then `n + 1 = m`: an open subset of `E` is homeomorphic to
the product of an arc and an open subset of `ℝⁿ`, and dimension is invariant. -/
theorem IsManifoldWithBoundary.add_one_eq_of_trivialization {E : Type*} [TopologicalSpace E]
    {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin m)) E] {F : Type*} [TopologicalSpace F]
    [Nonempty F] (hF : IsManifoldWithBoundary n F) {p : E → Circle} (e : Trivialization F p)
    (hne : e.baseSet.Nonempty) : n + 1 = m := by
  obtain ⟨Φ, x₁, hx₁⟩ := hF.exists_chart_nonempty_source
  obtain ⟨z, hz⟩ := hne
  let c₁ : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)) :=
    chartAt (EuclideanSpace ℝ (Fin 1)) z
  let q : E := e.toOpenPartialHomeomorph.symm (z, x₁)
  have hzt : (z, x₁) ∈ e.target := e.mem_target.2 hz
  have hq : q ∈ e.source := e.toOpenPartialHomeomorph.map_target hzt
  let e₂ : OpenPartialHomeomorph E
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin n))) :=
    e.toOpenPartialHomeomorph.trans (c₁.prod Φ)
  have hq₂ : q ∈ e₂.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hq, ?_⟩
    rw [mem_preimage]
    have : e.toOpenPartialHomeomorph q = (z, x₁) := e.toOpenPartialHomeomorph.right_inv hzt
    rw [this, OpenPartialHomeomorph.prod_source]
    exact ⟨mem_chart_source (EuclideanSpace ℝ (Fin 1)) z, hx₁⟩
  have key := Brouwer.finrank_eq_of_mem_source (𝓡 m) ((𝓡 1).prod (𝓡 n))
    (chartAt (EuclideanSpace ℝ (Fin m)) q) e₂ (mem_chart_source _ q) hq₂
  simp only [finrank_euclideanSpace, Fintype.card_fin, Module.finrank_prod] at key
  omega

/-- **The fibre dimension of a bundle on the complement of a closed set.**  Let `M` be a space
charted on `ℝᵐ`, `s` a closed subset, and `p` a fibre bundle from the complement of `s` to the
circle whose fibre `F` is a nonempty `n`-manifold.  Then `n + 1 = m`: the complement is open in
`M`, hence itself charted on `ℝᵐ`. -/
theorem IsManifoldWithBoundary.add_one_eq_of_isFiberBundle_compl {M : Type*} [TopologicalSpace M]
    {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {s : Set M} (hs : IsClosed s)
    {F : Type*} [TopologicalSpace F] [Nonempty F] (hF : IsManifoldWithBoundary n F)
    {p : ↥sᶜ → Circle} (hp : ∀ z : Circle, ∃ e : Trivialization F p, z ∈ e.baseSet) :
    n + 1 = m := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ↥sᶜ :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin m))
      ↥(⟨sᶜ, hs.isOpen_compl⟩ : TopologicalSpace.Opens M))
  obtain ⟨e, he⟩ := hp 1
  exact hF.add_one_eq_of_trivialization e ⟨1, he⟩

/-- **No bundle with a manifold of positive dimension as fibre lives on a circle.**  Let `f` be
an embedding of the circle in a space and `p` a fibre bundle from the image of `f` to the circle
whose fibre `F` is a nonempty `n`-manifold.  Then `n = 0`: the image is a circle, of dimension
one. -/
theorem IsManifoldWithBoundary.eq_zero_of_isFiberBundle_range {X : Type*} [TopologicalSpace X]
    {f : Circle → X} (hf : IsEmbedding f) {F : Type*} [TopologicalSpace F] [Nonempty F]
    (hF : IsManifoldWithBoundary n F) {p : ↥(range f) → Circle}
    (hp : ∀ z : Circle, ∃ e : Trivialization F p, z ∈ e.baseSet) : n = 0 := by
  obtain ⟨e, he⟩ := hp 1
  have h := hF.add_one_eq_of_trivialization (m := 1) (e.compHomeomorph hf.toHomeomorph) ⟨1, he⟩
  omega

end Topology

/-- **A bundle with compact base and compact fibre has a compact total space.**  Let `p : Z → B`
be a map to a compact Hausdorff space every point of which lies in the base set of a local
trivialisation of `p` with fibre the compact space `F`.  Then `Z` is compact: `B` is covered by
finitely many compact sets, each inside a base set, and the preimage of each is the continuous
image of its product with `F`. -/
theorem Bundle.Trivialization.compactSpace_of_forall {B F Z : Type*} [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace Z] [CompactSpace B] [T2Space B] [CompactSpace F]
    {p : Z → B} (hp : ∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet) : CompactSpace Z := by
  choose e he using hp
  have hK : ∀ b : B, ∃ K : Set B, IsCompact K ∧ b ∈ interior K ∧ K ⊆ (e b).baseSet := fun b =>
    exists_compact_subset (e b).open_baseSet (he b)
  choose K hKc hKi hKs using hK
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun b => interior (K b))
    (fun b => isOpen_interior.mem_nhds (hKi b))
  have hcomp : ∀ b : B,
      IsCompact ((e b).toOpenPartialHomeomorph.symm '' (K b ×ˢ (univ : Set F))) :=
    fun b => ((hKc b).prod isCompact_univ).image_of_continuousOn
      ((e b).toOpenPartialHomeomorph.symm.continuousOn.mono (by
        rw [OpenPartialHomeomorph.symm_source]
        rintro ⟨c, x⟩ ⟨hc, -⟩
        exact (e b).mem_target.2 (hKs b hc)))
  refine ⟨(t.isCompact_biUnion fun b _ => hcomp b).of_isClosed_subset isClosed_univ fun z _ => ?_⟩
  have hz : p z ∈ ⋃ b ∈ t, interior (K b) := ht ▸ mem_univ (p z)
  obtain ⟨b, hbt, hb⟩ := mem_iUnion₂.1 hz
  have hzK : p z ∈ K b := interior_subset hb
  have hzs : z ∈ (e b).source := (e b).mem_source.2 (hKs b hzK)
  refine mem_iUnion₂.2
    ⟨b, hbt, (e b) z, ⟨?_, mem_univ _⟩, (e b).toOpenPartialHomeomorph.left_inv hzs⟩
  rw [(e b).coe_fst hzs]
  exact hzK

/-- **The fibre of a bundle on a proper open subset of a connected space is not compact.**  Let
`s` be a nonempty compact subset of a connected Hausdorff space, with nonempty complement, and
`p` a map from the complement of `s` to the circle every point of which lies in the base set of a
local trivialisation with fibre `F`.  Then `F` is not compact: otherwise the complement of `s`
would be compact, hence closed, and `s` would be open and closed. -/
theorem Bundle.Trivialization.not_compactSpace_of_forall_compl {X F : Type*} [TopologicalSpace X]
    [T2Space X] [PreconnectedSpace X] [TopologicalSpace F] {s : Set X} (hs : IsCompact s)
    (hne : s.Nonempty) (hc : sᶜ.Nonempty) {p : ↥sᶜ → Circle}
    (hp : ∀ z : Circle, ∃ e : Trivialization F p, z ∈ e.baseSet) : ¬ CompactSpace F := by
  intro hF
  have hE : CompactSpace ↥sᶜ := Bundle.Trivialization.compactSpace_of_forall hp
  have hcompl : IsCompact sᶜ := isCompact_iff_compactSpace.2 hE
  have hopen : IsOpen s := by
    have h := hcompl.isClosed.isOpen_compl
    rwa [compl_compl] at h
  rcases isClopen_iff.1 (⟨hs.isClosed, hopen⟩ : IsClopen s) with h | h
  · exact hne.ne_empty h
  · obtain ⟨x, hx⟩ := hc
    exact hx (h ▸ mem_univ x)
