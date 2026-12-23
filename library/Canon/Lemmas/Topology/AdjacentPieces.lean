/-
The frontier condition for the components of the fibres of a function.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The frontier condition from local adjacency

A function on a space cuts it into the components of its fibres.  If near every point `x` all
pieces reach all points that have the value of `x`, then a component that meets the closure of
another one lies in that closure.

## Main definitions and results

* `Topology.IsAdjacentAt f V x`: near `x` the pieces of the subspace `V` reach the fibre of `x`.
* `Topology.connectedComponentIn_subset_closure_of_isAdjacentAt`: the frontier condition.
* `Topology.finite_connectedComponentIn`: a criterion for finitely many components.
-/

open Set

namespace Topology

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Near the point `x` of the subspace `V` each point `b` is joined within its fibre of `f` to
points as near as wanted to any given point `y` with the value of `x`. -/
def IsAdjacentAt (f : X → ι) (V : Set X) (x : X) : Prop :=
  ∀ O ∈ 𝓝[V] x, ∃ U ∈ 𝓝[V] x, ∀ b ∈ U, ∀ y ∈ U, f y = f x →
    ∃ K ⊆ O, IsPreconnected K ∧ b ∈ K ∧ y ∈ closure K ∧ ∀ k ∈ K, f k = f b

/-- **The frontier condition.**  If the pieces of `V` reach the fibre of each of its points, then a
component of a fibre that meets the closure of another one lies in it. -/
theorem connectedComponentIn_subset_closure_of_isAdjacentAt {f : X → ι} {V : Set X}
    (h : ∀ x ∈ V, IsAdjacentAt f V x) {i j : ι} {x y : X}
    (hne : (connectedComponentIn (f ⁻¹' {i} ∩ V) x ∩
      closure (connectedComponentIn (f ⁻¹' {j} ∩ V) y)).Nonempty) :
    connectedComponentIn (f ⁻¹' {i} ∩ V) x ⊆ closure (connectedComponentIn (f ⁻¹' {j} ∩ V) y) := by
  set A := connectedComponentIn (f ⁻¹' {i} ∩ V) x
  set B := connectedComponentIn (f ⁻¹' {j} ∩ V) y
  have hA : A ⊆ f ⁻¹' {i} ∩ V := connectedComponentIn_subset _ _
  have hB : B ⊆ f ⁻¹' {j} ∩ V := connectedComponentIn_subset _ _
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1
    isPreconnected_connectedComponentIn
  have hclopen : IsClopen (Subtype.val ⁻¹' closure B : Set A) := by
    refine ⟨isClosed_closure.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, hp⟩ hpB
    obtain ⟨U, hU, hU'⟩ := h p (hA hp).2 V self_mem_nhdsWithin
    obtain ⟨b, hbU, hbB⟩ : (U ∩ B).Nonempty := by
      obtain ⟨N, hN, hNU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
      obtain ⟨b, hbN, hbB⟩ := mem_closure_iff_nhds.1 hpB N hN
      exact ⟨b, hNU ⟨hbN, (hB hbB).2⟩, hbB⟩
    have hUA : (Subtype.val ⁻¹' U : Set A) ∈ 𝓝 (⟨p, hp⟩ : A) := by
      rw [nhds_subtype_eq_comap_nhdsWithin]
      exact Filter.preimage_mem_comap (nhdsWithin_mono p (fun a ha => (hA ha).2) hU)
    refine Filter.mem_of_superset hUA fun q hq => ?_
    obtain ⟨K, hKV, hK, hbK, hqK, hKb⟩ := hU' b hbU q hq ((hA q.2).1.trans (hA hp).1.symm)
    have hKB : K ⊆ B := by
      have hbB' := connectedComponentIn_eq hbB
      rw [show B = connectedComponentIn (f ⁻¹' {j} ∩ V) b from hbB']
      exact hK.subset_connectedComponentIn hbK fun k hk =>
        ⟨(hKb k hk).trans (hB hbB).1, hKV hk⟩
    exact closure_mono hKB hqK
  obtain ⟨p, hpA, hpB⟩ := hne
  have huniv := hclopen.eq_univ ⟨⟨p, hpA⟩, hpB⟩
  exact fun q hq => (huniv ▸ mem_univ (⟨q, hq⟩ : A) : (⟨q, hq⟩ : A) ∈ Subtype.val ⁻¹' closure B)

/-- Adjacency depends on the neighbourhoods of the point in the subspace alone. -/
theorem IsAdjacentAt.congr {f : X → ι} {V W : Set X} {x : X} (h : IsAdjacentAt f V x)
    (hVW : 𝓝[V] x = 𝓝[W] x) : IsAdjacentAt f W x := by
  rwa [IsAdjacentAt, ← hVW]

/-- Adjacency is carried along maps that carry neighbourhoods to neighbourhoods. -/
theorem IsAdjacentAt.map {e : Y → X} (he : Continuous e) {f : X → ι} {W : Set Y} {V : Set X}
    {y : Y} (h : IsAdjacentAt (f ∘ e) W y) (hWV : Filter.map e (𝓝[W] y) = 𝓝[V] (e y)) :
    IsAdjacentAt f V (e y) := by
  intro O hO
  rw [← hWV] at hO
  obtain ⟨U, hU, hU'⟩ := h _ hO
  refine ⟨e '' U, hWV ▸ Filter.image_mem_map hU, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ _ ⟨q, hq, rfl⟩ hqy
  obtain ⟨K, hKO, hK, hbK, hqK, hKb⟩ := hU' b hb q hq hqy
  exact ⟨e '' K, image_subset_iff.2 hKO, hK.image e he.continuousOn, mem_image_of_mem e hbK,
    image_closure_subset_closure_image he (mem_image_of_mem e hqK), forall_mem_image.2 hKb⟩

/-- Adjacency passes to products with a locally connected space. -/
theorem IsAdjacentAt.prod [LocallyConnectedSpace Y] {f : X → ι} {x : X}
    (h : IsAdjacentAt f univ x) (t : Y) : IsAdjacentAt (fun q : Y × X => f q.2) univ (t, x) := by
  intro O hO
  rw [nhdsWithin_univ, nhds_prod_eq] at hO
  obtain ⟨J₀, hJ₀, O', hO', hJO⟩ := Filter.mem_prod_iff.1 hO
  obtain ⟨J, ⟨hJ, htJ, hJc⟩, hJJ⟩ :=
    (LocallyConnectedSpace.open_connected_basis t).mem_iff.1 hJ₀
  obtain ⟨U, hU, hU'⟩ := h O' (by rwa [nhdsWithin_univ])
  rw [nhdsWithin_univ] at hU ⊢
  refine ⟨J ×ˢ U, prod_mem_nhds (hJ.mem_nhds htJ) hU, fun b hb y hy hyx => ?_⟩
  obtain ⟨K, hKO, hK, hbK, hyK, hKb⟩ := hU' b.2 hb.2 y.2 hy.2 hyx
  refine ⟨J ×ˢ K, (prod_mono hJJ hKO).trans hJO, hJc.isPreconnected.prod hK, ⟨hb.1, hbK⟩, ?_,
    fun k hk => hKb k.2 hk.2⟩
  rw [closure_prod_eq]
  exact ⟨subset_closure hy.1, hyK⟩

/-- There are finitely many components if each is determined by a mark of its points, and finitely
many marks. -/
theorem finite_connectedComponentIn {κ : Type*} {f : X → ι} {V : Set X} {s : X → κ}
    (hs : (s '' V).Finite) (h : ∀ x ∈ V, ∀ y ∈ V, s x = s y →
      y ∈ connectedComponentIn (f ⁻¹' {f x} ∩ V) x) :
    {T | ∃ x ∈ V, T = connectedComponentIn (f ⁻¹' {f x} ∩ V) x}.Finite := by
  classical
  have hf : ∀ x ∈ V, ∀ y ∈ V, s x = s y → connectedComponentIn (f ⁻¹' {f x} ∩ V) x =
      connectedComponentIn (f ⁻¹' {f y} ∩ V) y := fun x hx y hy hxy => by
    have h1 := h x hx y hy hxy
    rw [connectedComponentIn_eq h1, (connectedComponentIn_subset _ _ h1).1]
  let F : κ → Set X := fun k =>
    if hk : k ∈ s '' V then connectedComponentIn (f ⁻¹' {f hk.choose} ∩ V) hk.choose else ∅
  refine (hs.image F).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hk : s x ∈ s '' V := mem_image_of_mem s hx
  refine ⟨s x, hk, ?_⟩
  simp only [F, dif_pos hk]
  exact hf _ hk.choose_spec.1 x hx hk.choose_spec.2

end Topology
