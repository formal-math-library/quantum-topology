import Canon.Other.Proofs.Lemmas.Manifold.PL.Chart
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# Faces of a complex at a manifold point

At a point of a complex where its space has a chart in dimension `n`, the maximal faces have
`n + 1` vertices and a face on `n` vertices lies in one or two of them: in one exactly when the
point is on the boundary.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective affine map has an affine left inverse. -/
theorem exists_affine_leftInverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : V →ᴬ[ℝ] E) (hg : Function.Injective g) :
    ∃ r : E →ᴬ[ℝ] V, ∀ z, r (g z) = z := by
  have h : ∀ z, g z = g.contLinear z + g 0 := congrFun g.decomp
  have hl : Function.Injective g.contLinear.toLinearMap := fun a b hab ↦
    hg (by rw [h a, h b]; exact congrArg (· + g 0) hab)
  obtain ⟨L, hL⟩ := g.contLinear.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hl)
  refine ⟨L.toContinuousLinearMap.toContinuousAffineMap.comp
    (ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E (g 0)), fun z ↦ ?_⟩
  simpa [h z] using LinearMap.congr_fun hL z

omit [FiniteDimensional ℝ E] in
/-- A simplex on `m + 1` affinely independent points is parametrised by an open set of `ℝᵐ`. -/
theorem exists_openFace_param {t : Finset E} {m : ℕ} (ht : AffineIndependent ℝ ((↑) : t → E))
    (hcard : t.card = m + 1) :
    ∃ π : (Fin m → ℝ) →ᴬ[ℝ] E, Function.Injective π ∧
      ∃ Ω, IsOpen Ω ∧ π '' Ω = openFace t := by
  classical
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
  let e : Fin m ≃ t.erase y₀ :=
    (t.erase y₀).equivFinOfCardEq (by rw [Finset.card_erase_of_mem hy₀, hcard]; rfl) |>.symm
  let π : (Fin m → ℝ) →ᴬ[ℝ] E :=
    (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).smulRight
      ((e i : E) - y₀)).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ y₀
  let W : (Fin m → ℝ) → E → ℝ := fun z v ↦
    if h : v ∈ t.erase y₀ then z (e.symm ⟨v, h⟩) else 1 - ∑ i, z i
  have hWe : ∀ z i, W z (e i) = z i := fun z i ↦ by
    simp only [W, dif_pos (e i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hW0 : ∀ z, W z y₀ = 1 - ∑ i, z i := fun z ↦ by simp [W]
  have hs1 : ∀ z, ∑ v ∈ t, W z v = 1 := fun z ↦ by
    rw [← Finset.insert_erase hy₀, Finset.sum_insert (Finset.notMem_erase y₀ t), hW0,
      ← Finset.sum_coe_sort (t.erase y₀), ← Equiv.sum_comp e]
    simp [hWe]
  have hπ : ∀ z, π z = ∑ v ∈ t, W z v • v := fun z ↦ by
    rw [← Finset.insert_erase hy₀, Finset.sum_insert (Finset.notMem_erase y₀ t), hW0,
      ← Finset.sum_coe_sort (t.erase y₀), ← Equiv.sum_comp e]
    simp [π, hWe, smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul]
    abel
  refine ⟨π, fun z z' h ↦ funext fun i ↦ ?_, {z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}, ?_, ?_⟩
  · rw [hπ, hπ] at h
    simpa [hWe] using weights_unique ht (by rw [hs1, hs1]) h (e i)
      (Finset.mem_of_mem_erase (e i).2)
  · simp only [ofPred_and]
    refine IsOpen.inter ?_ (isOpen_lt (by fun_prop) continuous_const)
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  · ext x
    constructor
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      refine ⟨W z, fun v hv ↦ ?_, hs1 z, (hπ z).symm⟩
      simp only [W]
      split_ifs with h
      · exact hz _
      · linarith
    · rintro ⟨w, hw, hw1, rfl⟩
      have hsum : w y₀ + ∑ i, w (e i) = 1 := by
        rw [e.sum_comp (fun v : t.erase y₀ ↦ w v), Finset.sum_coe_sort,
          Finset.add_sum_erase t w hy₀, hw1]
      refine ⟨fun i ↦ w (e i), ⟨fun i ↦ hw _ (Finset.mem_of_mem_erase (e i).2),
        by linarith [hw y₀ hy₀]⟩, ?_⟩
      rw [hπ]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      congr 1
      simp only [W]
      split_ifs with h
      · simp
      · have : v = y₀ := by simpa [hv] using h
        subst this
        linarith

omit [FiniteDimensional ℝ E] in
/-- The points strictly between a point of a closed simplex and one of its open face lie in the
open face. -/
theorem combo_mem_openFace {t : Finset E} {x y : E} (hx : x ∈ convexHull ℝ (t : Set E))
    (hy : y ∈ openFace t) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    (1 - l) • x + l • y ∈ openFace t := by
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨u, hu, hu1, rfl⟩ := hy
  refine ⟨fun v ↦ (1 - l) * w v + l * u v, fun v hv ↦ ?_, ?_, ?_⟩
  · nlinarith [hw v hv, hu v hv, mul_pos hl (hu v hv)]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hu1]
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

omit [FiniteDimensional ℝ E] in
/-- An open set that meets a closed simplex meets its open face. -/
theorem exists_mem_openFace_inter {t : Finset E} {x : E} {V : Set E}
    (hx : x ∈ convexHull ℝ (t : Set E)) (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ y, y ∈ openFace t ∧ y ∈ V := by
  have hne : t.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩)
  obtain ⟨c, hc⟩ := openFace_nonempty hne
  have hcont : Continuous fun l : ℝ ↦ (1 - l) • x + l • c := by fun_prop
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (hV.preimage hcont) 0 (by simpa using hxV)
  refine ⟨_, combo_mem_openFace hx hc (l := min (ε / 2) 1) (by positivity) (min_le_right _ _),
    hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [min_le_left (ε / 2) 1]

omit [FiniteDimensional ℝ E] in
/-- An open face inside another gives the inclusion of the closed ones. -/
theorem convexHull_subset_of_openFace_subset {s t : Finset E} (h : openFace s ⊆ openFace t) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  intro y hy
  refine closure_minimal (h.trans (openFace_subset_convexHull t))
    (t.finite_toSet.isClosed_convexHull ℝ) (mem_closure_iff.2 fun V hV hyV ↦ ?_)
  obtain ⟨z, hz, hzV⟩ := exists_mem_openFace_inter hy hV hyV
  exact ⟨z, hzV, hz⟩

variable {K : Geometry.SimplicialComplex ℝ E} {s t : Finset E} {n : ℕ} [NeZero n]
  {U : Set E} {f : E → Fin n → ℝ} {x : E}

omit [FiniteDimensional ℝ E] in
/-- A face of a finite complex lies in a maximal one. -/
theorem exists_facet_superset (hK : K.faces.Finite) (hs : s ∈ K.faces) :
    ∃ t ∈ K.facets, s ⊆ t := by
  obtain ⟨t, hst, ht⟩ := hK.exists_le_maximal hs
  exact ⟨t, ⟨ht.prop, fun _ hu htu ↦ (ht.eq_of_le hu htu)⟩, hst⟩

/-- At a point with a chart the maximal faces around it have one vertex more than the
dimension. -/
theorem card_facet (hK : K.faces.Finite) (hf : IsPLChartOn n K.space U f)
    (hxs : x ∈ openFace s) (hxU : x ∈ U) (ht : t ∈ K.facets) (hst : s ⊆ t) :
    t.card = n + 1 := by
  have hxt : x ∈ convexHull ℝ (t : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs)
  obtain ⟨y, hyt, hyU⟩ := exists_mem_openFace_inter hxt hf.isOpen hxU
  obtain ⟨V, hV, hyV, hVt⟩ := exists_star_nhds hK ht.1 hyt
  have hVface : ∀ z ∈ K.space ∩ V, z ∈ openFace t := fun z hz ↦ by
    obtain ⟨r, hr, htr, hzr⟩ := hVt z hz
    rwa [ht.2 hr htr]
  obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 :=
    ⟨t.card - 1, by have := (K.nonempty_of_mem_faces ht.1).card_pos; omega⟩
  obtain ⟨π, hπ, Ω, hΩ, hΩt⟩ := exists_openFace_param (K.indep ht.1) hm
  obtain ⟨r, hr⟩ := exists_affine_leftInverse π hπ
  have hle : m ≤ n := by
    obtain ⟨z, hz, rfl⟩ := hΩt.superset hyt
    simpa using finrank_le_of_continuousOn_injOn (h := f ∘ π)
      (hΩ.inter (hf.isOpen.preimage π.continuous)) ⟨z, hz, hyU⟩
      (hf.continuousOn.comp π.continuous.continuousOn fun a ha ↦
        ⟨openFace_subset_space ht.1 (hΩt.subset ⟨a, ha.1, rfl⟩), ha.2⟩)
      fun a ha b hb hab ↦ hπ (hf.injOn ⟨openFace_subset_space ht.1 (hΩt.subset ⟨a, ha.1, rfl⟩),
        ha.2⟩ ⟨openFace_subset_space ht.1 (hΩt.subset ⟨b, hb.1, rfl⟩), hb.2⟩ hab)
  have hge : n ≤ m := by
    obtain ⟨y', hy', hpos⟩ :=
      hf.exists_pos_mem hV ⟨⟨openFace_subset_space ht.1 hyt, hyU⟩, hyV⟩
    obtain ⟨O, hO, hzO, -, h, hc, hi, hmap, -, -⟩ :=
      hf.exists_param hV hy' continuous_id Function.injective_id
        (isOpen_lt continuous_const (continuous_apply 0)) (z₀ := f y') hpos rfl
        fun z hz ↦ le_of_lt (show 0 < z 0 from hz)
    have hrange : ∀ a ∈ O, ∃ b, π b = h a := fun a ha ↦ by
      obtain ⟨b, -, hb⟩ := hΩt.superset (hVface _ ⟨(hmap ha).1.1, (hmap ha).2⟩)
      exact ⟨b, hb⟩
    simpa using finrank_le_of_continuousOn_injOn (h := r ∘ h) hO ⟨_, hzO⟩
      (r.continuous.comp_continuousOn hc) fun a ha b hb hab ↦ hi ha hb <| by
        obtain ⟨a', ha'⟩ := hrange a ha
        obtain ⟨b', hb'⟩ := hrange b hb
        simp only [Function.comp_apply, ← ha', ← hb', hr] at hab
        rw [← ha', ← hb', hab]
  omega

/-- At a point with a chart every face around it has at most one vertex more than the
dimension. -/
theorem card_le (hK : K.faces.Finite) (hf : IsPLChartOn n K.space U f)
    (hxs : x ∈ openFace s) (hxU : x ∈ U) (ht : t ∈ K.faces) (hst : s ⊆ t) :
    t.card ≤ n + 1 := by
  obtain ⟨u, hu, htu⟩ := exists_facet_superset hK ht
  exact card_facet hK hf hxs hxU hu (hst.trans htu) ▸ Finset.card_le_card htu

/-- At a point with a chart a face around it with one vertex more than the dimension is
maximal. -/
theorem mem_facets_of_card (hK : K.faces.Finite) (hf : IsPLChartOn n K.space U f)
    (hxs : x ∈ openFace s) (hxU : x ∈ U) (ht : t ∈ K.faces) (hst : s ⊆ t)
    (hcard : t.card = n + 1) : t ∈ K.facets :=
  ⟨ht, fun _ hu htu ↦
    Finset.eq_of_subset_of_card_le htu (hcard ▸ card_le hK hf hxs hxU hu (hst.trans htu))⟩

end Canon
