/-
Counting the points of an unordered tuple in an open set, and images under converging maps.
-/
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Counts of points and images of unordered tuples

The number of points of an unordered tuple in an open set is locally constant where the others
are in an open set disjoint from it, and the images of nearby tuples under maps converging near
their points converge.

## Main results

* `SymmetricProductSpace.eventually_countP_eq`: the count is locally constant.
* `SymmetricProductSpace.tendsto_map`: images under converging maps.
-/

open Filter Set Topology

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Near a tuple whose points lie in two disjoint open sets every tuple has as many points in the
first as it has. -/
theorem eventually_countP_eq {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    [DecidablePred (· ∈ U)] {M : SymmetricProductSpace S d} (hM : ∀ x ∈ points M, x ∈ U ∪ V) :
    ∀ᶠ M' in 𝓝 M, (points M').countP (· ∈ U) = (points M).countP (· ∈ U) := by
  obtain ⟨p, rfl⟩ := mk_surjective M
  rw [← isOpenQuotientMap_mk.isOpenMap.map_nhds_eq mk.continuous.continuousAt, eventually_map]
  have h : ∀ᶠ p' in 𝓝 p, ∀ k, p' k ∈ U ↔ p k ∈ U := eventually_all.2 fun k => by
    rcases hM (p k) (mem_points_mk.2 ⟨k, rfl⟩) with hk | hk
    · filter_upwards [(continuous_apply k).continuousAt.eventually (hU.mem_nhds hk)] with p' hp'
      exact iff_of_true hp' hk
    · filter_upwards [(continuous_apply k).continuousAt.eventually (hV.mem_nhds hk)] with p' hp'
      exact iff_of_false (fun hh => disjoint_left.1 hUV hh hp') fun hh =>
        disjoint_left.1 hUV hh hk
  filter_upwards [h] with p' hp'
  simp only [points_mk, ← Fin.univ_val_map, Multiset.countP_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun k _ => hp' k)

/-- Images of nearby tuples under maps that converge near their points converge. -/
theorem tendsto_map {T α : Type*} [TopologicalSpace T] {l : Filter α} {f : α → S → T} {g : S → T}
    {M : SymmetricProductSpace S d}
    (hf : ∀ x ∈ points M, Tendsto (fun a : α × S => f a.1 a.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun a : α × SymmetricProductSpace S d => map (f a.1) a.2) (l ×ˢ 𝓝 M)
      (𝓝 (map g M)) := by
  obtain ⟨p, rfl⟩ := mk_surjective M
  rw [← isOpenQuotientMap_mk.isOpenMap.map_nhds_eq mk.continuous.continuousAt,
    ← map_id (f := l), prod_map_map_eq, tendsto_map'_iff, map_mk]
  refine ((mk.continuous.tendsto (g ∘ p)).comp (tendsto_pi_nhds.2 fun k => ?_)).congr
    fun a => (map_mk (f a.1) a.2).symm
  exact (hf (p k) (mem_points_mk.2 ⟨k, rfl⟩)).comp
    (tendsto_fst.prodMk (((continuous_apply k).tendsto p).comp tendsto_snd))

end SymmetricProductSpace
