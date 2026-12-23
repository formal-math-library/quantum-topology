import Canon.Lemmas.StatementNotions.PLFields.Hypersurfaces.Basic
import Canon.Lemmas.StatementNotions.PLProducts.Intervals
import Canon.Lemmas.StatementNotions.PLProducts.Regions

/-!
# Products of points with an interval

The fibres of a pinched product over interior points of a curve are arcs that end on the boundary.
-/

open Set Function Filter Topology PLTopology PLBlob.PLProducts FurtherNotions.PinchedProducts

noncomputable section

namespace PLBlob

/-- A degeneracy map of a triangle identifies only two vertices. -/
theorem eq_or_eq_or_forall_eq : ∀ (s : Fin 3 → Fin 2) (v u : Fin 3), Surjective s → u ≠ v →
    s u = s v → ∀ r, r = v ∨ r = u ∨ ∀ r', s r' = s r → r' = r := by
  decide

/-- The fibres of a pinched product over interior points of a curve are arcs, and their ends are
the points on the boundary. -/
theorem IsProduct.exists_arc {Y : Manifold 1} {E : Manifold 2} {π : E → Y} (hπ : IsProduct π)
    {y : Y} (hy : y ∉ Y.rim) : ∃ m : cubeManifold 1 → E, IsPL m ∧ Injective m ∧
      range m = π ⁻¹' {y} ∧ ∀ t, m t ∈ E.rim ↔ t ∈ (cubeManifold 1).rim := by
  obtain ⟨s, b, hs, i, j, hi, hj, rfl, B, hB, hBc, hiB, hBy, hij⟩ := hπ.2 y
  obtain ⟨v, X, hv, hX, hXv, hXm, hXs⟩ := exists_fibreMap hs
  obtain ⟨u, huv, hu⟩ := ((hv _).2 rfl).exists_ne v
  have hr := eq_or_eq_or_forall_eq s v u hs hu huv
  have hb (a) : 0 < b a := (b.2.1 a).lt_of_ne' fun h =>
    hy ((mem_rim_iff_of_injOn (L := simplex 1) hi hB hBc hiB hBy).2 (mem_rim_simplex_iff.2 ⟨a, h⟩))
  let m (t : cubeManifold 1) : stdSimplex ℝ (Fin 3) := ⟨X (b.1, b (s v) * t.1 0), hXm _ b.2 _
    ⟨mul_nonneg (hb _).le (t.2.1 0), mul_le_of_le_one_right (hb _).le (t.2.2 0)⟩⟩
  have hm : IsPL m := by
    let a : (Fin 1 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ := X.toAffineMap.comp ((AffineMap.const ℝ _ b.1).prod
      (b (s v) • LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
    have ha := a.continuous_of_finiteDimensional
    exact isPL_of_affine ((ha.comp continuous_subtype_val).subtype_mk _) a fun _ => rfl
  have hmb (t) : stdSimplex.map s (m t) = b := Subtype.ext (hX _ _)
  have hbB := mem_of_mem_nhds hB
  refine ⟨j ∘ m, hj.comp hm, fun t t' h => ?_, ?_, fun t => ?_⟩
  · have h1 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 v)
      ((hij b hbB).injOn (hmb t) (hmb t') h)
    simp only [m, hXv] at h1
    refine Subtype.ext (funext fun r => ?_)
    rw [Subsingleton.elim r 0]
    exact mul_left_cancel₀ (hb _).ne' h1
  · refine Subset.antisymm ?_ fun e he => ?_
    · rintro _ ⟨t, rfl⟩
      exact (hij b hbB).mapsTo (hmb t)
    · obtain ⟨a, rfl, rfl⟩ := (hij b hbB).surjOn he
      refine ⟨⟨fun _ => a v / stdSimplex.map s a (s v), fun _ => div_nonneg (a.2.1 v) (hb _).le,
        fun _ => div_le_one_of_le₀ ((hXs a.1).2 a.2.1) (hb _).le⟩, congrArg j (Subtype.ext ?_)⟩
      refine (congrArg (fun μ => X (_, μ)) ?_).trans (hXs a.1).1
      exact mul_div_cancel₀ _ (hb _).ne'
  · have h1 : j (m t) ∈ E.rim ↔ ∃ r, m t r = 0 := by
      refine (mem_rim_iff_of_injOn (L := simplex 2) hj (B := stdSimplex.map s ⁻¹' B)
        ((stdSimplex.continuous_map s).continuousAt.preimage_mem_nhds ((hmb t).symm ▸ hB))
        (hBc.preimage (stdSimplex.continuous_map s)) (fun a ha a' ha' h => ?_) ?_).trans
          mem_rim_simplex_iff
      · have h1 : π (j a) = i (stdSimplex.map s a) := (hij _ ha).mapsTo rfl
        have h2 : π (j a') = i (stdSimplex.map s a') := (hij _ ha').mapsTo rfl
        have h3 := hiB ha ha' (h1.symm.trans ((congrArg π h).trans h2))
        exact (hij _ ha).injOn rfl h3.symm h
      · have h1 : π (j (m t)) = i b := (hij b hbB).mapsTo (hmb t)
        refine mem_of_superset (hπ.continuous.continuousAt.preimage_mem_nhds (h1 ▸ hBy)) ?_
        rintro e ⟨c, hc, hce⟩
        obtain ⟨a, rfl, rfl⟩ := (hij c hc).surjOn hce.symm
        exact ⟨a, hc, rfl⟩
    have h2 : t ∈ (cubeManifold 1).rim ↔ t.1 0 = 0 ∨ t.1 0 = 1 := by
      refine Manifold.mem_range_incl_iff.trans ((mem_boundarySet_iff _).symm.trans
        ((mem_boundarySet_Icc_iff (fun _ => zero_lt_one) t.2).trans ?_))
      simp
    have h3 : m t v = b (s v) * t.1 0 := hXv _ _
    have h4 : m t v + m t u = b (s v) := by
      rw [← hmb t, map_apply, show (Finset.univ.filter fun r => s r = s v) = {v, u} by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun h => ?_, by rintro (rfl | rfl); exacts [rfl, huv]⟩
        rcases hr r with h' | h' | h'
        exacts [.inl h', .inr h', .inl (h' v h.symm).symm], Finset.sum_pair hu.symm]
    rw [comp_apply, h1, h2]
    constructor
    · rintro ⟨r, hr0⟩
      rcases hr r with rfl | rfl | h
      · exact .inl ((mul_eq_zero.1 (h3.symm.trans hr0)).resolve_left (hb _).ne')
      · rw [hr0, add_zero, h3] at h4
        exact .inr (mul_eq_left₀ (hb _).ne' |>.1 h4)
      · have h5 := hmb t ▸ map_apply s (m t) (s r)
        rw [Finset.sum_eq_single r (fun r' hr' hne => (hne (h r' (Finset.mem_filter.1 hr').2)).elim)
          (fun h => (h (by simp)).elim), hr0] at h5
        exact ((hb _).ne' h5).elim
    · rintro (h | h)
      · exact ⟨v, by rw [h3, h, mul_zero]⟩
      · exact ⟨u, by rw [h3, h, mul_one] at h4; exact left_eq_add.1 h4.symm⟩

/-- **The points over finitely many interior points of a curve form arcs** that end on the
boundary. -/
theorem IsHypersurface.product {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y}
    (hπ : IsProduct π) (hl : l ≤ 2) {K : Set Y} (hK : IsHypersurface Y K) :
    IsHypersurface E (π ⁻¹' K) := by
  refine ⟨hK.1.preimage hπ.continuous, fun e he => ?_⟩
  obtain ⟨j, rfl, -⟩ := hK.2 _ he
  have := hπ.1
  obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 2 := by omega
  obtain ⟨hf, hr⟩ := isHypersurface_iff_finite.1 hK
  obtain ⟨m, hm, hmi, hmr, hmb⟩ := hπ.exists_arc (Set.disjoint_left.1 hr he)
  obtain ⟨t, rfl⟩ : e ∈ range m := hmr ▸ rfl
  have h : SameGerm (Subtype.val '' (π ⁻¹' K)) (m t).1 (Subtype.val '' range m) (m t).1 := by
    refine sameGerm_of_eventually ⟨_, he, rfl⟩ ?_
    have hn : π ⁻¹' (K \ {π (m t)})ᶜ ∈ 𝓝 (m t) := hπ.continuous.continuousAt.preimage_mem_nhds
      ((hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    filter_upwards [eventually_nhdsWithin_iff.1 (mem_nhds_subtype_iff_nhdsWithin.1 hn)] with z hz
    rw [hmr]
    constructor
    · rintro ⟨e, he', rfl⟩
      exact ⟨e, mem_preimage.2 (he'.symm ▸ he), rfl⟩
    · rintro ⟨e, he', rfl⟩
      obtain ⟨e', he'', h⟩ := hz e.2
      obtain rfl := Subtype.ext h
      exact ⟨e', by_contra fun h => he'' ⟨he', h⟩, rfl⟩
  refine ⟨1, rfl, isLocallyCube_of_sameGerm h (isLocallyCube_image hm hmi ⟨_, ⟨t, rfl⟩, rfl⟩), ?_⟩
  rw [mem_rimSet_iff_rimSet_of_sameGerm h, hmb]
  exact (mem_rimSet_image hm hmi).trans Manifold.mem_range_incl.symm

end PLBlob

end
