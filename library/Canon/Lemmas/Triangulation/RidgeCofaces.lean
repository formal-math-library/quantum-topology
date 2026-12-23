/-
The top simplices on an interior simplex of codimension one of a C1 triangulation.
-/
import Canon.Lemmas.Triangulation.Purity

/-!
# A simplex of codimension one inside a manifold lies on two top simplices

In a triangulation of class `C¹` of a manifold, possibly with boundary, a simplex of codimension one
with an inner point in the interior of the manifold lies on exactly two simplices of top dimension:
the differentials of three of them would fill half spaces with the same boundary, and two of these
would be on the same side.

## Main results

* `TriangulationB.IsOfClass.ncard_cofaces`: there are exactly two.
-/

open Set Filter Topology Module AbstractSimplicialComplex
open scoped Manifold

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}

/-- Two of three top simplices on a simplex of codimension one are equal, if this simplex has an
inner point in the interior of the manifold. -/
theorem IsOfClass.eq_of_ridge_subset (hT : T.IsOfClass I 1) {r : Finset (Fin T.numVertices)}
    (hr : r.card = finrank ℝ E) (x : T.complex.stdRealization)
    (hint : I.IsInteriorPoint (T.toHomeomorph x)) (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace r)
    (hpos : ∀ i ∈ r, 0 < (x : Fin T.numVertices → ℝ) i) {s t u : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) (ht : t ∈ T.complex.faces) (hu : u ∈ T.complex.faces)
    (hsc : s.card = finrank ℝ E + 1) (htc : t.card = finrank ℝ E + 1)
    (huc : u.card = finrank ℝ E + 1) (hrs : r ⊆ s) (hrt : r ⊆ t) (hru : r ⊆ u) (hst : s ≠ t)
    (hsu : s ≠ u) : t = u := by
  classical
  obtain ⟨L, hinj, hcomm, -, hdisj⟩ := hT.exists_linearisation x hint
  obtain ⟨X, hX⟩ := x
  dsimp only at hx hpos hinj hcomm hdisj
  have hmem {q : Finset (Fin T.numVertices)} (hq : r ⊆ q) : X ∈ closedFace q :=
    ⟨hx.1, fun i hi => hx.2 i fun h => hi (hq h)⟩
  -- on directions in the common simplex all differentials agree
  have hcomm' {q q' : Finset (Fin T.numVertices)} (hq : q ∈ T.complex.faces)
      (hq' : q' ∈ T.complex.faces) (hrq : r ⊆ q) (hrq' : r ⊆ q') {d : Fin T.numVertices → ℝ}
      (hd : ∀ i ∉ r, d i = 0) (hd0 : ∑ i, d i = 0) : L q d = L q' d := by
    have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ r, 0 ≤ X i + (ε • d) i :=
      (Finset.eventually_all r).2 fun i hi => ((((continuous_id.mul continuous_const).const_add
        (X i)).tendsto' (0 : ℝ) (X i) (by simp)).eventually_const_le (hpos i hi)).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨ε, hε, hε0⟩ := (h.and eventually_mem_nhdsWithin).exists
    have hr' := add_mem_closedFace hx (v := ε • d) (fun i hi => by simp [hd i hi])
      (by simp [← Finset.mul_sum, hd0]) hε
    have := hcomm q hq q' hq' (hmem hrq) (hmem hrq') (ε • d)
      ⟨hr'.1, fun i hi => hr'.2 i fun h => hi (hrq h)⟩
      ⟨hr'.1, fun i hi => hr'.2 i fun h => hi (hrq' h)⟩
    rw [map_smul, map_smul] at this
    exact smul_right_injective E (ne_of_gt hε0) this
  obtain ⟨a, har, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hrs, by omega⟩
  obtain ⟨b, hbr, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hrt, by omega⟩
  obtain ⟨c, hcr, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hru, by omega⟩
  -- top simplices on the same side are equal
  have hside {i j : Fin T.numVertices} (hi : insert i r ∈ T.complex.faces)
      (hj : insert j r ∈ T.complex.faces) (hir : i ∉ r) (hjr : j ∉ r) {d d' : Fin T.numVertices → ℝ}
      (hd : ∀ k ∉ insert i r, d k = 0) (hd0 : ∑ k, d k = 0) (hdi : 0 < d i)
      (hd' : ∀ k ∉ insert j r, d' k = 0) (hd0' : ∑ k, d' k = 0) (hdj : 0 < d' j)
      (h : L (insert i r) d = L (insert j r) d') : insert i r = insert j r := by
    refine hdisj _ hi _ hj (by rw [Finset.card_insert_of_notMem hir, hr])
      (by rw [Finset.card_insert_of_notMem hjr, hr]) (hmem (Finset.subset_insert _ _))
      (hmem (Finset.subset_insert _ _)) d d' hd hd0 (fun k hk hk0 => ?_) hd' hd0'
      (fun k hk hk0 => ?_) h
    · obtain rfl | hk := Finset.mem_insert.1 hk
      exacts [hdi, absurd hk0 (hpos k hk).ne']
    · obtain rfl | hk := Finset.mem_insert.1 hk
      exacts [hdj, absurd hk0 (hpos k hk).ne']
  -- the direction to the vertex opposite to the common simplex
  obtain ⟨e, he⟩ : ∃ e : Fin T.numVertices → Fin T.numVertices → ℝ, ∀ i ∉ r,
      (∀ k ∉ insert i r, e i k = 0) ∧ ∑ k, e i k = 0 ∧ e i i = 1 := by
    refine ⟨fun i => Pi.single i 1 - X, fun i hi =>
      ⟨fun k hk => ?_, by simp [hx.1.2], by simp [hx.2 i hi]⟩⟩
    rw [Finset.mem_insert, not_or] at hk
    simp [hk.1, hx.2 k hk.2]
  -- every vector is the image of a direction of the first simplex
  have hsurj (w : E) : ∃ v : Fin T.numVertices → ℝ, (∀ k ∉ insert a r, v k = 0) ∧ ∑ k, v k = 0 ∧
      L (insert a r) v = w := by
    obtain ⟨j, hjc, hj, -⟩ := exists_edgeParametrisation (Finset.mem_insert_self a r)
    have hji : Function.Injective ((L (insert a r)).toLinearMap ∘ₗ j.toLinearMap) :=
      (injective_iff_map_eq_zero _).2 fun f hf => funext fun i => (hjc f i).symm.trans
        (congrFun (hinj _ hs (hmem hrs) _ (hj f).1 (hj f).2 hf) i)
    obtain ⟨f, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Finset.erase_insert har, hr])).1 hji w
    exact ⟨j f, (hj f).1, (hj f).2, rfl⟩
  have hneg {i : Fin T.numVertices} (hi : insert i r ∈ T.complex.faces) (hir : i ∉ r)
      (hne : insert a r ≠ insert i r) : ∃ v : Fin T.numVertices → ℝ, (∀ k ∉ insert a r, v k = 0) ∧
        ∑ k, v k = 0 ∧ L (insert a r) v = L (insert i r) (e i) ∧ v a < 0 := by
    obtain ⟨v, hv, hv0, hvL⟩ := hsurj (L (insert i r) (e i))
    refine ⟨v, hv, hv0, hvL, lt_of_not_ge fun h => ?_⟩
    obtain ⟨he1, he2, he3⟩ := he i hir
    rcases h.eq_or_lt with h | h
    · have hvr : ∀ k ∉ r, v k = 0 := fun k hk => by
        rcases eq_or_ne k a with rfl | hka
        · exact h.symm
        · exact hv k (by simp [hka, hk])
      rw [hcomm' hs hi hrs (Finset.subset_insert _ _) hvr hv0, ← sub_eq_zero, ← map_sub] at hvL
      have := hinj _ hi (hmem (Finset.subset_insert _ _)) _
        (fun k hk => by simp [he1 k hk, hvr k fun h => hk (Finset.mem_insert_of_mem h)])
        (by simp [he2, hv0]) hvL
      have := congrFun this i
      simp [he3, hvr i hir] at this
    · exact hne (hside hs hi har hir hv hv0 h he1 he2 (he3 ▸ one_pos) hvL)
  obtain ⟨v, hv, hv0, hvL, hva⟩ := hneg ht hbr hst
  obtain ⟨w, hw, hw0, hwL, hwa⟩ := hneg hu hcr hsu
  obtain ⟨hb1, hb2, hb3⟩ := he b hbr
  obtain ⟨hc1, hc2, hc3⟩ := he c hcr
  have hd : ∀ k ∉ r, (w a • v - v a • w) k = 0 := fun k hk => by
    rcases eq_or_ne k a with rfl | hka
    · simp [mul_comm]
    · simp [hv k (by simp [hka, hk]), hw k (by simp [hka, hk])]
  have hd0 : ∑ k, (w a • v - v a • w) k = 0 := by simp [← Finset.mul_sum, hv0, hw0]
  refine hside ht hu hbr hcr (d := -(w a) • e b) (d' := -(v a) • e c - (w a • v - v a • w))
    (fun k hk => by simp [hb1 k hk]) (by simp [← Finset.mul_sum, hb2])
    (by simp [hb3, hwa]) (fun k hk => ?_) ?_ ?_ ?_
  · rw [Pi.sub_apply, hd k fun h => hk (Finset.mem_insert_of_mem h)]
    simp [hc1 k hk]
  · simp only [Pi.sub_apply _ (w a • v - v a • w), Finset.sum_sub_distrib, hd0]
    simp [← Finset.mul_sum, hc2]
  · rw [Pi.sub_apply, hd c hcr]
    simp [hc3, hva]
  · rw [map_sub, ← hcomm' hs hu hrs hru hd hd0, map_sub, map_smul, map_smul, map_smul, map_smul,
      hvL, hwL]
    module

/-- **A simplex of codimension one inside a manifold lies on two top simplices.** -/
theorem IsOfClass.ncard_cofaces (hT : T.IsOfClass I 1) {r : Finset (Fin T.numVertices)}
    (hr : r.card = finrank ℝ E) (x : T.complex.stdRealization)
    (hint : I.IsInteriorPoint (T.toHomeomorph x)) (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace r)
    (hpos : ∀ i ∈ r, 0 < (x : Fin T.numVertices → ℝ) i) :
    {s ∈ T.complex.faces | s.card = finrank ℝ E + 1 ∧ r ⊆ s}.ncard = 2 := by
  classical
  obtain ⟨s, hs, hsc, hxs⟩ := hT.exists_top_through x hint
  have hsub {t : Finset (Fin T.numVertices)} (ht : (x : Fin T.numVertices → ℝ) ∈ closedFace t) :
      r ⊆ t := fun i hi => by_contra fun h => (hpos i hi).ne' (ht.2 i h)
  obtain ⟨a, har, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hsub hxs, by omega⟩
  obtain ⟨t, ht, htc, hts, hrt⟩ := hT.exists_ridge_mate_of_isInteriorPoint hs hsc
    (Finset.mem_insert_self a r) x hint (by rwa [Finset.erase_insert har])
    (fun t ht => by rw [Finset.erase_insert har]; exact hsub ht)
  rw [Finset.erase_insert har] at hrt
  rw [← ncard_pair hts.symm]
  congr 1
  ext u
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hu, huc, hru⟩
    exact or_iff_not_imp_left.2 fun h => (hT.eq_of_ridge_subset hr x hint hx hpos hs ht hu hsc htc
      huc (hsub hxs) hrt hru hts.symm (Ne.symm h)).symm
  · rintro (rfl | rfl)
    exacts [⟨hs, hsc, hsub hxs⟩, ⟨ht, htc, hrt⟩]

end TriangulationB
