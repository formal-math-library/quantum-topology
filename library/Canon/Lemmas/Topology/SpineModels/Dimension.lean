/-
Simple polyhedra have dimension two.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The dimension of simple polyhedra

The three models of the points of a simple polyhedron lie in finitely many planes of space.  So by
invariance of domain no model contains an embedded piece of space, and a triangulated simple
polyhedron has no tetrahedron.

## Main results

* `SpineModels.card_le_three_of_isSimpleSpine`: a complex homeomorphic to a simple polyhedron has
  only vertices, edges and triangles.
-/

open Set Filter Topology Geometry SpineModel

namespace SpineModels

/-- A set in finitely many planes through the origin contains no open set. -/
theorem eq_empty_of_subset_planes {ι : Type*} [Finite ι] {ℓ : ι → (Fin 3 → ℝ) →ₗ[ℝ] ℝ}
    (hℓ : ∀ i, ℓ i ≠ 0) {V : Set (Fin 3 → ℝ)} (hV : IsOpen V)
    (h : ∀ x ∈ V, ∃ i, ℓ i x = 0) : V = ∅ := by
  refine hV.measure_eq_zero_iff (μ := MeasureTheory.volume) |>.1 (MeasureTheory.measure_mono_null
    (fun x hx => mem_iUnion.2 (h x hx)) (MeasureTheory.measure_iUnion_null fun i =>
      MeasureTheory.Measure.addHaar_submodule _ (LinearMap.ker (ℓ i)) ?_))
  exact fun he => hℓ i (LinearMap.ker_eq_top.1 he)

/-- The points of the models lie in eight planes. -/
theorem exists_planes : ∃ ℓ : Fin 8 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ i, ℓ i ≠ 0) ∧
    ∀ m : Set (Fin 3 → ℝ), m = disc ∨ m = tripleLine ∨ m = vertexCone →
      ∀ x ∈ m, ∃ i, ℓ i x = 0 := by
  let c : Fin 8 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 1, 0], ![0, 1, -1], ![1, 0, -1], ![1, -1, 0],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  let ℓ : Fin 8 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun i => ∑ k, c i k • LinearMap.proj k
  have hℓ : ∀ i x, ℓ i x = c i 0 * x 0 + c i 1 * x 1 + c i 2 * x 2 := fun i x => by
    simp [ℓ, Fin.sum_univ_three]
  refine ⟨ℓ, fun i h => ?_, ?_⟩
  · have h0 := LinearMap.congr_fun h (c i)
    rw [hℓ] at h0
    fin_cases i <;> simp [c] at h0
  rintro m (rfl | rfl | rfl) x hx
  · exact ⟨0, by rw [hℓ]; simp [c, hx.1]⟩
  · obtain ⟨t, k, s, -, -, -, rfl⟩ := hx
    refine ⟨![0, 1, 2] k, ?_⟩
    rw [hℓ]
    fin_cases k <;> simp [c, wingEnd]
  · simp only [vertexCone, mem_iUnion] at hx
    obtain ⟨i, j, hij, hx⟩ := hx
    let q : Fin 4 → Fin 4 → Fin 8 :=
      ![![0, 2, 3, 4], ![2, 0, 5, 6], ![3, 5, 0, 7], ![4, 6, 7, 0]]
    refine ⟨q i j, convexHull_min (t := LinearMap.ker (ℓ (q i j))) ?_
      (LinearMap.ker (ℓ (q i j))).convex hx⟩
    rintro y (rfl | rfl | rfl) <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, hℓ]
    · simp
    all_goals fin_cases i <;> fin_cases j <;> simp [c, q, tetrahedronCorner] at hij ⊢

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- **A triangulated simple polyhedron has no tetrahedron.** -/
theorem card_le_three_of_isSimpleSpine (hX : IsSimpleSpine X) {K : SimplicialComplex ℝ E}
    (φ : K.space ≃ₜ X) {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ 3 := by
  by_contra hcard
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (n := 4) (s := s) (by omega)
  have ht : t ∈ K.faces := K.down_closed hs hts (Finset.card_pos.1 (by omega))
  -- the tetrahedron in coordinates
  let v : Fin 4 → E := fun i => (t.equivFinOfCardEq htc).symm i
  have hv : AffineIndependent ℝ v :=
    (K.indep ht).comp_embedding (t.equivFinOfCardEq htc).symm.toEmbedding
  let W : (Fin 3 → ℝ) → Fin 4 → ℝ := fun u => Fin.cons (1 - ∑ i, u i) u
  have hW1 : ∀ u, ∑ i, W u i = 1 := fun u => by simp [W, Fin.sum_univ_succ]
  let ψ : (Fin 3 → ℝ) → E := fun u => ∑ i, W u i • v i
  have hWc : ∀ i, Continuous fun u => W u i := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [W, Fin.cons_zero]; fun_prop
    · simp only [W, Fin.cons_succ]; fun_prop
  have hψc : Continuous ψ := continuous_finsetSum _ fun i _ => (hWc i).smul continuous_const
  have hψi : Function.Injective ψ := fun u u' h => by
    have := hv.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := W u - W u')
      (by simp [Finset.sum_sub_distrib, hW1])
      (by simpa [sub_smul, Finset.sum_sub_distrib] using sub_eq_zero.2 h)
    funext i
    simpa [W, sub_eq_zero] using this i.succ (Finset.mem_univ _)
  have hin : ∀ᶠ u in 𝓝 fun _ => 1 / 4, ψ u ∈ K.space := by
    have hpos : ∀ᶠ u in 𝓝 fun _ => 1 / 4, ∀ i, 0 < W u i := eventually_all.2 fun i =>
      (hWc i).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [W]
        norm_num))
    filter_upwards [hpos] with u hu
    exact K.convexHull_subset_space ht ((convex_convexHull ℝ _).sum_mem (fun i _ => (hu i).le)
      (hW1 u) fun i _ => subset_convexHull ℝ _ ((t.equivFinOfCardEq htc).symm i).2)
  -- a piece of it goes into one of the models
  obtain ⟨m, hm, N, hN, -, h, -⟩ : ∃ m, (m = disc ∨ m = tripleLine ∨ m = vertexCone) ∧
      IsSpinePointOfKind X m (φ ⟨_, hin.self_of_nhds⟩) := by
    rcases hX.2.2.2 (φ ⟨_, hin.self_of_nhds⟩) with h | h | h
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr rfl), h⟩]
  have hev : ∀ᶠ u in 𝓝 fun _ => 1 / 4, ∃ hu : ψ u ∈ K.space, φ ⟨ψ u, hu⟩ ∈ N := by
    obtain ⟨O, hO, hON⟩ := mem_nhds_subtype _ _ _ |>.1 (φ.continuous.continuousAt hN)
    filter_upwards [hin, hψc.continuousAt.eventually_mem hO] with u hu huO
    exact ⟨hu, hON huO⟩
  obtain ⟨U, hUN, hU, hU0⟩ := mem_nhds_iff.1 hev
  classical
  let f : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u =>
    if hu : u ∈ U then h ⟨φ ⟨ψ u, (hUN hu).1⟩, (hUN hu).2⟩ else 0
  have hf : ∀ u (hu : u ∈ U), f u = h ⟨φ ⟨ψ u, (hUN hu).1⟩, (hUN hu).2⟩ := fun u hu => dif_pos hu
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 <| by
    have : U.domRestrict f = fun u : U => (h ⟨φ ⟨ψ u, (hUN u.2).1⟩, (hUN u.2).2⟩ : Fin 3 → ℝ) :=
      funext fun u => hf u u.2
    rw [this]
    fun_prop
  have hfi : InjOn f U := fun u hu u' hu' e => by
    rw [hf u hu, hf u' hu'] at e
    exact hψi (Subtype.ext_iff.1 (φ.injective (Subtype.ext_iff.1 (h.injective (Subtype.ext e)))))
  obtain ⟨ℓ, hℓ, hplane⟩ := exists_planes
  have := eq_empty_of_subset_planes hℓ (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hfc hfi)
    (by
      rintro _ ⟨u, hu, rfl⟩
      rw [hf u hu]
      exact hplane m hm _ (h _).2)
  exact (this ▸ mem_image_of_mem f hU0 : f _ ∈ (∅ : Set (Fin 3 → ℝ)))

end SpineModels
