/-
Open and closed pieces of proper submanifolds: full dimension, connected components.
-/
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Connected

/-!
# Open and closed pieces of proper submanifolds

A proper submanifold of dimension `n` of an `n`-manifold is a neighbourhood of each of its
points: in a chart adapted to it, it fills the whole chart.  So it is an open and closed subset,
and in a connected space it is empty or everything; a subset with empty interior, such as a slice
`X × {u}` of a product `X × S¹`, is not a proper submanifold of full dimension.  The whole space
is not bicollared in itself.  Together: a connected `n`-manifold contains no nonempty two-sided
proper submanifold of dimension `n`.

A proper submanifold of any dimension is locally connected, because charts carry it to pieces of
model planes.  So each of its connected components is open and closed in it, and is again a
proper submanifold; a bicollar of the submanifold restricts to each of them.

## Main results

* `TopManifold.IsProperSubmanifold.mem_nhds_of_full`,
  `TopManifold.IsProperSubmanifold.isOpen_of_full`: a proper submanifold of full dimension is a
  neighbourhood of each of its points, so it is open.
* `TopManifold.IsProperSubmanifold.eq_univ_of_full`: in a preconnected space it is everything as
  soon as it is nonempty.
* `TopManifold.not_isProperSubmanifold_full_univ_prod_singleton`: a slice `X × {u}` of `X × S¹` is
  not a proper submanifold of full dimension.
* `Topology.not_isBicollared_subtypeVal_univ`, `Topology.IsBicollared.ne_univ`: a nonempty space
  is not bicollared in itself.
* `TopManifold.IsProperSubmanifold.exists_isOpen_isPreconnected_inter`: a proper submanifold is
  locally connected.
* `TopManifold.IsProperSubmanifold.connectedComponentIn`: the connected components of a proper
  submanifold are proper submanifolds.
* `Topology.IsBicollared.subset`: a subset of a bicollared subset is bicollared.
-/

open Set Topology

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- A proper submanifold of full dimension is a neighbourhood of each of its points. -/
theorem IsProperSubmanifold.mem_nhds_of_full {n : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n n S) {x : M} (hx : x ∈ S) : S ∈ 𝓝 x := by
  rcases h.2.2 x hx with ⟨Φ, hxΦ, hΦ⟩ | ⟨-, Φ, hxΦ, -, hΦ⟩
  · rw [coordPlane_self, inter_univ] at hΦ
    refine Filter.mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ?_
    have hy' : Φ y ∈ Φ '' (Φ.source ∩ S) := by
      rw [hΦ]
      exact Φ.map_source hy
    obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := hy'
    rwa [← Φ.injOn hz hy hzy]
  · have huniv : {y : EuclideanHalfSpace n | y.1 ∈ coordPlane n n} = univ := by
      rw [coordPlane_self]
      rfl
    rw [huniv, inter_univ] at hΦ
    refine Filter.mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ?_
    have hy' : Φ y ∈ Φ '' (Φ.source ∩ S) := by
      rw [hΦ]
      exact Φ.map_source hy
    obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := hy'
    rwa [← Φ.injOn hz hy hzy]

/-- A proper submanifold of full dimension is an open subset. -/
theorem IsProperSubmanifold.isOpen_of_full {n : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n n S) : IsOpen S :=
  isOpen_iff_mem_nhds.2 fun _ hx => h.mem_nhds_of_full hx

/-- In a preconnected space a nonempty proper submanifold of full dimension is everything. -/
theorem IsProperSubmanifold.eq_univ_of_full [PreconnectedSpace M] {n : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n n S) (hS : S.Nonempty) : S = univ :=
  (isClopen_iff.1 ⟨h.2.1, h.isOpen_of_full⟩).resolve_left hS.ne_empty

/-- The circle has at least two points. -/
theorem nontrivial_circle : Nontrivial Circle := by
  refine ⟨⟨1, Circle.exp Real.pi, fun h => ?_⟩⟩
  have h1 : ((1 : Circle) : ℂ) = (Circle.exp Real.pi : ℂ) := congrArg _ h
  rw [Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- A slice `X × {u}` of a product with the circle is not a neighbourhood of any of its
points. -/
theorem univ_prod_singleton_notMem_nhds (X : Type*) [TopologicalSpace X] (u : Circle) (x : X) :
    ((univ : Set X) ×ˢ ({u} : Set Circle)) ∉ 𝓝 ((x, u) : X × Circle) := by
  intro h
  have hu : ({u} : Set Circle) ∈ 𝓝 u := (prod_mem_nhds_iff.1 h).2
  have := nontrivial_circle
  have hne : (𝓝[≠] u).NeBot := inferInstance
  have hbot : 𝓝[≠] u = ⊥ := by
    rw [← Filter.empty_mem_iff_bot]
    have h1 : ({u} : Set Circle) ∈ 𝓝[≠] u := mem_nhdsWithin_of_mem_nhds hu
    have h2 : ({u}ᶜ : Set Circle) ∈ 𝓝[≠] u := self_mem_nhdsWithin
    have h3 := Filter.inter_mem h1 h2
    rwa [inter_compl_self] at h3
  exact hne.ne hbot

/-- A slice `X × {u}` of a product with the circle is not a proper submanifold of full
dimension. -/
theorem not_isProperSubmanifold_full_univ_prod_singleton (X : Type*) [TopologicalSpace X]
    [Nonempty X] (u : Circle) {n : ℕ} [NeZero n] :
    ¬ IsProperSubmanifold n n ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  exact univ_prod_singleton_notMem_nhds X u x (h.mem_nhds_of_full ⟨mem_univ _, rfl⟩)

/-! ### Local connectedness and connected components -/

/-- The model plane is convex. -/
theorem convex_coordPlane (n k : ℕ) : Convex ℝ (coordPlane n k) := by
  intro y hy z hz a b _ _ _ i hi
  have h1 : y i = 0 := hy i hi
  have h2 : z i = 0 := hz i hi
  simp [h1, h2]

/-- If a chart `Φ` carries the part of `S` in its source onto the part of a model set `P` in its
target, and `V` is a part of the target that meets `P` in a preconnected set, then the preimage
of `V` meets `S` in a preconnected set. -/
theorem isPreconnected_inter_of_chart {E : Type*} [TopologicalSpace E]
    (Φ : OpenPartialHomeomorph M E) {S : Set M} {P V : Set E}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ P) (hVt : V ⊆ Φ.target)
    (hc : IsPreconnected (V ∩ P)) : IsPreconnected (S ∩ (Φ.source ∩ Φ ⁻¹' V)) := by
  have himg : S ∩ (Φ.source ∩ Φ ⁻¹' V) = Φ.symm '' (V ∩ P) := by
    ext x
    constructor
    · rintro ⟨hxS, hxs, hxV⟩
      exact ⟨Φ x, ⟨hxV, (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hxS⟩, Φ.left_inv hxs⟩
    · rintro ⟨y, ⟨hyV, hyP⟩, rfl⟩
      have hyt : y ∈ Φ.target := hVt hyV
      refine ⟨(mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hyt)).2 ?_, Φ.map_target hyt, ?_⟩
      · rwa [Φ.right_inv hyt]
      · change Φ (Φ.symm y) ∈ V
        rwa [Φ.right_inv hyt]
  rw [himg]
  exact hc.image _ (Φ.continuousOn_symm.mono fun y hy => hVt hy.1)

/-- A subset with a chart of type (α) at `x` is locally connected at `x`. -/
theorem HasFlatChartAt.exists_isOpen_isPreconnected_inter {n k : ℕ} {S : Set M} {x : M}
    (h : HasFlatChartAt n k S x) : ∃ W, IsOpen W ∧ x ∈ W ∧ IsPreconnected (S ∩ W) := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
  exact ⟨Φ.source ∩ Φ ⁻¹' Metric.ball (Φ x) ε, Φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hx, Metric.mem_ball_self hε⟩,
    isPreconnected_inter_of_chart Φ hΦ hball
      ((convex_ball (Φ x) ε).inter (convex_coordPlane n k)).isPreconnected⟩

/-- A subset with a chart of type (β) at `x` is locally connected at `x`. -/
theorem HasBoundaryChartAt.exists_isOpen_isPreconnected_inter {n k : ℕ} [NeZero n] {S : Set M}
    {x : M} (h : HasBoundaryChartAt n k S x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ IsPreconnected (S ∩ W) := by
  obtain ⟨-, Φ, hx, -, hΦ⟩ := h
  obtain ⟨t, ht, htΦ⟩ := isOpen_induced_iff.1 Φ.open_target
  have hxt : (Φ x).1 ∈ t := by
    have h1 : Φ x ∈ Subtype.val ⁻¹' t := htΦ ▸ Φ.map_source hx
    exact h1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht _ hxt
  set V : Set (EuclideanHalfSpace n) := Subtype.val ⁻¹' Metric.ball (Φ x).1 ε with hV
  have hVo : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
  have hVt : V ⊆ Φ.target := fun y hy => by
    rw [← htΦ]
    exact hball hy
  refine ⟨Φ.source ∩ Φ ⁻¹' V, Φ.isOpen_inter_preimage hVo, ⟨hx, Metric.mem_ball_self hε⟩,
    isPreconnected_inter_of_chart Φ hΦ hVt ?_⟩
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) :=
    IsInducing.subtypeVal
  rw [← hind.isPreconnected_image]
  have hhalf : Convex ℝ {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} := by
    intro y hy z hz a b ha hb _
    have h1 : (0 : ℝ) ≤ y 0 := hy
    have h2 : (0 : ℝ) ≤ z 0 := hz
    change (0 : ℝ) ≤ (a • y + b • z) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  have hpre : IsPreconnected ((Metric.ball (Φ x).1 ε ∩ coordPlane n k) ∩ {v | 0 ≤ v 0}) :=
    (((convex_ball _ ε).inter (convex_coordPlane n k)).inter hhalf).isPreconnected
  convert hpre using 1
  ext v
  constructor
  · rintro ⟨y, ⟨hy, hyP⟩, rfl⟩
    exact ⟨⟨hy, hyP⟩, y.2⟩
  · rintro ⟨⟨hv, hvP⟩, hv0⟩
    exact ⟨⟨v, hv0⟩, ⟨hv, hvP⟩, rfl⟩

/-- A proper submanifold is locally connected: each of its points has an open neighbourhood that
meets it in a preconnected set. -/
theorem IsProperSubmanifold.exists_isOpen_isPreconnected_inter {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) {x : M} (hx : x ∈ S) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ IsPreconnected (S ∩ W) := by
  rcases h.2.2 x hx with h1 | h1
  · exact h1.exists_isOpen_isPreconnected_inter
  · exact h1.exists_isOpen_isPreconnected_inter

/-- A chart of type (α) for `S` at `x` is one for every subset that agrees with `S` near `x`. -/
theorem HasFlatChartAt.of_inter_eq {n k : ℕ} {S T W : Set M} {x : M}
    (h : HasFlatChartAt n k S x) (hW : IsOpen W) (hx : x ∈ W) (hST : S ∩ W = T ∩ W) :
    HasFlatChartAt n k T x := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  refine ⟨Φ.restrOpen W hW, ⟨hxs, hx⟩, image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
  have hy' : y ∈ Φ.source ∧ y ∈ W := hy
  change y ∈ T ↔ Φ y ∈ coordPlane n k
  rw [← mem_iff_of_image_source_inter_eq Φ hΦ hy'.1]
  constructor
  · intro hyT
    have : y ∈ S ∩ W := hST ▸ ⟨hyT, hy'.2⟩
    exact this.1
  · intro hyS
    have : y ∈ T ∩ W := hST ▸ ⟨hyS, hy'.2⟩
    exact this.1

/-- A chart of type (β) for `S` at `x` is one for every subset that agrees with `S` near `x`. -/
theorem HasBoundaryChartAt.of_inter_eq {n k : ℕ} [NeZero n] {S T W : Set M} {x : M}
    (h : HasBoundaryChartAt n k S x) (hW : IsOpen W) (hx : x ∈ W) (hST : S ∩ W = T ∩ W) :
    HasBoundaryChartAt n k T x := by
  obtain ⟨hk, Φ, hxs, hx0, hΦ⟩ := h
  refine ⟨hk, Φ.restrOpen W hW, ⟨hxs, hx⟩, hx0,
    image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
  have hy' : y ∈ Φ.source ∧ y ∈ W := hy
  change y ∈ T ↔ Φ y ∈ {y : EuclideanHalfSpace n | y.1 ∈ coordPlane n k}
  rw [← mem_iff_of_image_source_inter_eq Φ hΦ hy'.1]
  constructor
  · intro hyT
    have : y ∈ S ∩ W := hST ▸ ⟨hyT, hy'.2⟩
    exact this.1
  · intro hyS
    have : y ∈ T ∩ W := hST ▸ ⟨hyS, hy'.2⟩
    exact this.1

/-- The connected components of a proper submanifold are proper submanifolds. -/
theorem IsProperSubmanifold.connectedComponentIn {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) (x : M) :
    IsProperSubmanifold n k (_root_.connectedComponentIn S x) := by
  refine ⟨h.1, ?_, fun y hy => ?_⟩
  · by_cases hx : x ∈ S
    · rw [connectedComponentIn_eq_image hx]
      exact h.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    · rw [connectedComponentIn_eq_empty hx]
      exact isClosed_empty
  · have hyS : y ∈ S := connectedComponentIn_subset S x hy
    obtain ⟨W, hW, hyW, hc⟩ := h.exists_isOpen_isPreconnected_inter hyS
    have hsub : S ∩ W ⊆ _root_.connectedComponentIn S x := by
      rw [connectedComponentIn_eq hy]
      exact hc.subset_connectedComponentIn ⟨hyS, hyW⟩ inter_subset_left
    have hST : S ∩ W = _root_.connectedComponentIn S x ∩ W :=
      Subset.antisymm (fun z hz => ⟨hsub hz, hz.2⟩)
        (fun z hz => ⟨connectedComponentIn_subset S x hz.1, hz.2⟩)
    rcases h.2.2 y hyS with h1 | h1
    · exact Or.inl (h1.of_inter_eq hW hyW hST)
    · exact Or.inr (h1.of_inter_eq hW hyW hST)

end TopManifold

namespace Topology

variable {M : Type*} [TopologicalSpace M]

/-- A nonempty space is not bicollared in itself: a bicollar of the whole space would send its
top level to points already taken by the middle level. -/
theorem not_isBicollared_subtypeVal_univ [Nonempty M] :
    ¬ IsBicollared (Subtype.val : ↥(univ : Set M) → M) := by
  rintro ⟨b, hb, hb0⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hy : b (⟨b (⟨x, mem_univ x⟩, ⟨1, h1⟩), mem_univ _⟩, ⟨0, h0⟩) =
      b (⟨x, mem_univ x⟩, ⟨1, h1⟩) := hb0 _ _ rfl
  have h := congrArg (fun p : ↥(univ : Set M) × Icc (-1 : ℝ) 1 => (p.2 : ℝ)) (hb.injective hy)
  norm_num at h

/-- A bicollared subset of a nonempty space is not the whole space. -/
theorem IsBicollared.ne_univ [Nonempty M] {S : Set M}
    (h : IsBicollared (Subtype.val : ↥S → M)) : S ≠ univ := by
  rintro rfl
  exact not_isBicollared_subtypeVal_univ h

/-- A subset of a bicollared subset is bicollared: restrict the bicollar. -/
theorem IsBicollared.subset {S T : Set M} (h : IsBicollared (Subtype.val : ↥S → M))
    (hTS : T ⊆ S) : IsBicollared (Subtype.val : ↥T → M) := by
  obtain ⟨b, hb, hb0⟩ := h
  exact ⟨fun p => b (inclusion hTS p.1, p.2),
    hb.comp ((IsEmbedding.inclusion hTS).prodMap IsEmbedding.id),
    fun t u hu => hb0 (inclusion hTS t) u hu⟩

end Topology
