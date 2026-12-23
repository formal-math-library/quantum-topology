/-
The corners of a standard simplex.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Separation.Connected

/-!
# The corners of a simplex

The points of a standard simplex other than its vertices are those with all coordinates less than
one. They form an open connected set, and near a vertex the points other than the vertex do so too.

## Main results

* `stdSimplex.ne_vertex_iff`: the points other than the vertices.
* `stdSimplex.isPreconnected_ne_vertex`: they form a connected set.
* `stdSimplex.exists_isPreconnected_punctured`: so do small punctured neighbourhoods of a vertex.
-/

open Set Topology

namespace stdSimplex

variable {n : ℕ} {x : stdSimplex ℝ (Fin n)}

/-- A coordinate is at most the difference of another one from one. -/
theorem apply_le_one_sub {i j : Fin n} (h : j ≠ i) : x j ≤ 1 - x i := by
  rw [le_sub_iff_add_le, ← sum_eq_one x, ← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => zero_le x k

/-- A point is a vertex exactly when the coordinate at the vertex is one. -/
theorem eq_vertex_iff {i : Fin n} : x = vertex i ↔ x i = 1 := by
  refine ⟨fun h => by simp [h], fun h => stdSimplex.ext (funext fun j => ?_)⟩
  obtain rfl | hj := eq_or_ne j i
  · simp [h]
  · simpa [hj] using le_antisymm ((apply_le_one_sub hj).trans (by simp [h])) (zero_le x j)

/-- A point is no vertex exactly when all its coordinates are less than one. -/
theorem ne_vertex_iff : (∀ i, x ≠ vertex i) ↔ ∀ i, x i < 1 :=
  forall_congr' fun i => eq_vertex_iff.not.trans (le_one x i).lt_iff_ne.symm

/-- A point with two nonzero coordinates is not a vertex. -/
theorem ne_vertex_of_ne_zero {c d : Fin n} (hcd : c ≠ d) (hc : x c ≠ 0) (hd : x d ≠ 0) (i : Fin n) :
    x ≠ vertex i := by
  rintro rfl
  obtain rfl | h := eq_or_ne c i
  · exact hd (by simp [hcd.symm])
  · exact hc (by simp [h])

/-- A point other than a vertex has two nonzero coordinates. -/
theorem exists_ne_zero_pair (hx : ∀ i, x ≠ vertex i) : ∃ c d, c ≠ d ∧ x c ≠ 0 ∧ x d ≠ 0 := by
  by_contra! h
  obtain ⟨c, hc⟩ : ∃ c, x c ≠ 0 := by
    by_contra! h0
    simpa [h0] using sum_eq_one x
  refine hx c (eq_vertex_iff.2 ?_)
  rw [← sum_eq_one x, Finset.sum_eq_single c (fun d _ hd => h c d hd.symm hc) (by simp)]

/-- The inclusion of a face sends points other than vertices to such points. -/
theorem map_ne_vertex {m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    (hx : ∀ i, x ≠ vertex i) (k : Fin m) : map f x ≠ vertex k := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_ne_zero_pair hx
  have h (i : Fin n) : map f x (f i) = x i := by
    simp [FunOnFinite.linearMap_apply_apply, hf.eq_iff, Finset.sum_filter]
  exact ne_vertex_of_ne_zero (hf.ne hcd) (by rwa [h]) (by rwa [h]) k

/-- The points other than the vertices form an open set. -/
theorem isOpen_ne_vertex : IsOpen {x : stdSimplex ℝ (Fin n) | ∀ i, x ≠ vertex i} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne

/-- Near a vertex no other point is a vertex. -/
theorem eventually_ne_vertex (i : Fin n) :
    ∀ᶠ x in 𝓝[≠] (vertex i : stdSimplex ℝ (Fin n)), ∀ j, x ≠ vertex j := by
  refine Filter.eventually_all.2 fun j => ?_
  obtain rfl | h := eq_or_ne i j
  · exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (vertex_injective.ne h))

/-- The points other than the vertices are dense. -/
theorem dense_ne_vertex (n : ℕ) : Dense {x : stdSimplex ℝ (Fin (n + 2)) | ∀ i, x ≠ vertex i} := by
  convert dense_univ.sdiff_finite (finite_range (vertex (S := ℝ) (X := Fin (n + 2)))) using 1
  ext x
  simp [eq_comm]

/-- **A map with limits at the vertices extends to them.** -/
theorem exists_continuousMap_eq {E : Type*} [TopologicalSpace E] {f : stdSimplex ℝ (Fin n) → E}
    (hf : ContinuousOn f {x | ∀ i, x ≠ vertex i}) {z : Fin n → E}
    (hz : ∀ i, Filter.Tendsto f (𝓝[≠] vertex i) (𝓝 (z i))) :
    ∃ F : C(stdSimplex ℝ (Fin n), E),
      (∀ x, (∀ i, x ≠ vertex i) → F x = f x) ∧ ∀ i, F (vertex i) = z i := by
  classical
  let F (x : stdSimplex ℝ (Fin n)) : E := if h : ∃ i, x = vertex i then z h.choose else f x
  have hF (x : stdSimplex ℝ (Fin n)) (hx : ∀ i, x ≠ vertex i) : F x = f x :=
    dif_neg fun ⟨i, hi⟩ => hx i hi
  have hFv (i : Fin n) : F (vertex i) = z i := by
    have h : ∃ j, (vertex i : stdSimplex ℝ (Fin n)) = vertex j := ⟨i, rfl⟩
    exact (dif_pos h).trans (congrArg z (vertex_injective h.choose_spec).symm)
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun x => ?_⟩, hF, hFv⟩
  by_cases hx : ∀ i, x ≠ vertex i
  · have hU := isOpen_ne_vertex.mem_nhds hx
    exact (hf.continuousAt hU).congr (Filter.eventually_of_mem hU fun y hy => (hF y hy).symm)
  · push Not at hx
    obtain ⟨i, rfl⟩ := hx
    refine continuousAt_iff_punctured_nhds.2 ((hFv i).symm ▸ (hz i).congr' ?_)
    exact (eventually_ne_vertex i).mono fun y hy => (hF y hy).symm

/-- The points of a simplex in a convex set form a connected set. -/
theorem isPreconnected_setOf_mem {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) :
    IsPreconnected {x : stdSimplex ℝ (Fin n) | (x : Fin n → ℝ) ∈ C} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have e : Subtype.val '' {x : stdSimplex ℝ (Fin n) | (x : Fin n → ℝ) ∈ C} =
      stdSimplex ℝ (Fin n) ∩ C := Subtype.image_preimage_val _ _
  exact e ▸ ((convex_stdSimplex ℝ _).inter hC).isPreconnected

/-- The simplex without its vertices is connected. -/
theorem isPreconnected_ne_vertex (n : ℕ) :
    IsPreconnected {x : stdSimplex ℝ (Fin n) | ∀ i, x ≠ vertex i} := by
  simp only [ne_vertex_iff]
  have h : Convex ℝ {f : Fin n → ℝ | ∀ i, f i < 1} := by
    simp only [ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_lt (LinearMap.proj i).isLinear 1
  exact isPreconnected_setOf_mem h

/-- **A vertex has arbitrarily small punctured neighbourhoods that are connected.** -/
theorem exists_isPreconnected_punctured {i : Fin n} {A : Set (stdSimplex ℝ (Fin n))}
    (hA : A ∈ 𝓝[≠] vertex i) : ∃ C ∈ 𝓝[≠] vertex i, C ⊆ A ∧ IsPreconnected C := by
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhdsWithin_iff.1 hA
  have hC : Convex ℝ {f : Fin n → ℝ | 1 - r < f i ∧ f i < 1} :=
    (convex_halfSpace_gt (LinearMap.proj i).isLinear _).inter
      (convex_halfSpace_lt (LinearMap.proj i).isLinear _)
  refine ⟨_, ?_, fun x hx => hrA ⟨?_, fun h => ?_⟩, isPreconnected_setOf_mem hC⟩
  · have ho : IsOpen {x : stdSimplex ℝ (Fin n) | 1 - r < x i} :=
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds (by simpa using hr)), self_mem_nhdsWithin]
      with x h₁ h₂
    exact ⟨h₁, (le_one x i).lt_of_ne fun h => h₂ (eq_vertex_iff.2 h)⟩
  · have h : 1 - x i < r := sub_lt_comm.1 hx.1
    refine (dist_pi_lt_iff hr).2 fun j => ?_
    show |x j - (Pi.single i 1 : Fin n → ℝ) j| < r
    obtain rfl | hj := eq_or_ne j i
    · rwa [Pi.single_eq_same, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le_one x j))]
    · rw [Pi.single_eq_of_ne hj, sub_zero, abs_of_nonneg (zero_le x j)]
      exact (apply_le_one_sub hj).trans_lt h
  · exact hx.2.ne (eq_vertex_iff.1 h)

end stdSimplex
