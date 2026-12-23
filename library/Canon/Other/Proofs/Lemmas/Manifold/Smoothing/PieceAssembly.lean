import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PieceBall

/-!
# Filling in the pieces of a subdivided space

A continuous injective map given near the frontiers of star-shaped pieces that fill the space
between two ends extends to a continuous injective map of the space: it extends over each piece,
and the images of two pieces do not overlap, as the frontier of one piece reaches the ends off the
frontier of the other.
-/

noncomputable section

open Metric Set Filter Topology

namespace Canon.Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous injective map given near the frontiers of a locally finite family of star-shaped
bodies with disjoint interiors and on the closed set `Ends`, which together with the bodies fills
the space, extends to a continuous injective map of the space, equal to it near the frontiers and
on the ends, if the inner sides of the frontiers go into a closed convex set whose interior the
ends avoid and every point of the frontiers off one body can be joined to the ends off the frontier
of that body. The image of each body lies in every closed convex set holding the image of its
frontier. -/
theorem exists_injective_extension_of_pieces (hrank : 1 < Module.rank ℝ E) {ι : Type*}
    {K : ι → Set E} {c : ι → E} (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, c i ∈ interior (K i))
    (hstar : ∀ i, ∀ x ∈ K i, ∀ s ∈ Ico (0 : ℝ) 1, c i + s • (x - c i) ∈ interior (K i))
    (hlf : LocallyFinite K) (hdisj : Pairwise fun i j => Disjoint (interior (K i)) (interior (K j)))
    {Ends : Set E} (hends : IsClosed Ends) (hcover : (⋃ i, K i) ∪ Ends = univ)
    {U : Set E} (hU : IsOpen U) (hFU : ∀ i, frontier (K i) ⊆ U) (hEU : Ends ⊆ U)
    {g : E → E} (hg : ContinuousOn g U) (hinj : InjOn g U)
    {C : Set E} (hC : Convex ℝ C) (hC' : IsClosed C) (hin : ∀ i, g '' (U ∩ K i) ⊆ C)
    (hout : ∀ y ∈ Ends, g y ∉ interior C)
    (htop : ∀ i, ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧
      ∃ p ∈ frontier (K i), ∀ x ∈ U ∩ K i, ℓ (g x) ≤ ℓ (g p))
    (hreach : ∀ i j, ∀ x ∈ frontier (K j), x ∉ K i → ∃ T,
      T ⊆ ((⋃ k, frontier (K k)) ∪ Ends) \ frontier (K i) ∧ IsPreconnected T ∧ x ∈ T ∧
        (T ∩ Ends).Nonempty) :
    ∃ G : E → E, Continuous G ∧ Function.Injective G ∧
      (∃ W, IsOpen W ∧ (⋃ i, frontier (K i)) ∪ Ends ⊆ W ∧ EqOn G g W) ∧
      ∀ i, ∀ C' : Set E, Convex ℝ C' → IsClosed C' → g '' frontier (K i) ⊆ C' →
        G '' K i ⊆ C' := by
  classical
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  have hpiece := fun i => (htop i).elim fun ℓ hℓ => hℓ.2.elim fun p hp =>
    exists_extension_of_starShaped hrank (hK i) (hc i) (hstar i) hU (hFU i) hg hinj hℓ.1 hp.1 hp.2
  choose Gi hGc hGi hGfr hGint hGpre hGcl V hV hKV hVU hVeq hVout using hpiece
  have hfrK : ∀ i, frontier (K i) ⊆ K i := fun i => (hK i).isClosed.frontier_subset
  have hclK : ∀ i, K i ⊆ closure (interior (K i)) := fun i x hx => by
    refine mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ))
      (f := fun s : ℝ => c i + s • (x - c i)) (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 1 x (by simp))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    exact hstar i x hx s ⟨hs.1.le, hs.2⟩
  have hsep : ∀ i j, i ≠ j → ∀ x ∈ K j, x ∉ interior (K i) := fun i j hij x hx hxi => by
    obtain ⟨z, hzi, hzj⟩ := mem_closure_iff.1 (hclK j hx) _ isOpen_interior hxi
    exact (hdisj hij).le_bot ⟨hzi, hzj⟩
  have hB : ∀ i, Gi i '' K i ⊆ C := fun i =>
    subset_of_frontier_subset ((hK i).image_of_continuousOn (hGc i)) hC hC' (by
      rw [hGfr]
      exact (image_mono (subset_inter (hFU i) (hfrK i))).trans (hin i))
  set S := (⋃ k, frontier (K k)) ∪ Ends
  have hSU : S ⊆ U := union_subset (iUnion_subset hFU) hEU
  have hSout : ∀ i, ∀ x ∈ S, x ∉ interior (K i) := by
    rintro i x (hx | hx) hxi
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      rcases eq_or_ne i j with rfl | hij
      · exact hj.2 hxi
      · exact hsep i j hij x (hfrK j hj) hxi
    · have hopen := isOpen_image_of_continuousOn_injOn
        (hU.inter (isOpen_interior (s := K i)))
        (hg.mono inter_subset_left) (hinj.mono inter_subset_left)
      exact hout x hx (interior_maximal ((image_mono (inter_subset_inter_right U
        interior_subset)).trans (hin i)) hopen (mem_image_of_mem g ⟨hEU hx, hxi⟩))
  have haway : ∀ i, ∀ x ∈ S, x ∉ K i → g x ∉ Gi i '' K i := by
    intro i x hx hxi
    obtain ⟨T, hTS, hT, hxT, y, hyT, hyE⟩ : ∃ T, T ⊆ S \ frontier (K i) ∧ IsPreconnected T ∧
        x ∈ T ∧ (T ∩ Ends).Nonempty := by
      rcases hx with hx | hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact hreach i j x hj hxi
      · exact ⟨{x}, singleton_subset_iff.2 ⟨Or.inr hx, fun h => hxi (hfrK i h)⟩,
          isPreconnected_singleton, rfl, x, rfl, hx⟩
    have hTU : T ⊆ U := fun z hz => hSU (hTS hz).1
    have hor := subset_interior_or_subset_compl (hT.image g (hg.mono hTU))
      ((hK i).image_of_continuousOn (hGc i)).isClosed (by
        rintro _ ⟨z, hz, rfl⟩ hzfr
        obtain ⟨w, hw, hwz⟩ := (hGfr i).le hzfr
        exact (hTS hz).2 (hinj (hFU i hw) (hTU hz) hwz ▸ hw))
    exact (hor.resolve_left fun h => hout y hyE (interior_mono (hB i)
      (h (mem_image_of_mem g hyT)))) (mem_image_of_mem g hxT)
  have hfr_out : ∀ i j, ∀ x ∈ frontier (K j), g x ∉ interior (Gi i '' K i) := by
    intro i j x hx hxi
    have hxS : x ∈ S := Or.inl (mem_iUnion.2 ⟨j, hx⟩)
    by_cases hxK : x ∈ K i
    · exact ((hGfr i).ge (mem_image_of_mem g ⟨subset_closure hxK, hSout i x hxS⟩)).2 hxi
    · exact haway i x hxS hxK (interior_subset hxi)
  have hsame : ∀ i j, (interior (Gi i '' K i) ∩ interior (Gi j '' K j)).Nonempty →
      interior (Gi i '' K i) ⊆ interior (Gi j '' K j) := by
    rintro i j ⟨z, hzi, hzj⟩
    exact (subset_interior_or_subset_compl (hGpre i)
      ((hK j).image_of_continuousOn (hGc j)).isClosed fun y hy hyfr => by
        obtain ⟨x, hx, rfl⟩ := (hGfr j).le hyfr
        exact hfr_out i j x hx hy).resolve_right fun h => h hzi (interior_subset hzj)
  have hint : ∀ i j, i ≠ j → Disjoint (interior (Gi i '' K i)) (interior (Gi j '' K j)) := by
    intro i j hij
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    have heq : interior (Gi i '' K i) = interior (Gi j '' K j) :=
      Subset.antisymm (hsame i j hne) (hsame j i (inter_comm _ _ ▸ hne))
    have hBB : Gi i '' K i = Gi j '' K j := by rw [← hGcl i, heq, hGcl j]
    obtain ⟨ℓ, -, x, hx, -⟩ := htop i
    have hxj : x ∈ frontier (K j) := by
      have h : g x ∈ g '' frontier (K j) := by
        rw [← hGfr j, ← hBB, hGfr i]
        exact mem_image_of_mem g hx
      obtain ⟨w, hw, hwx⟩ := h
      exact hinj (hFU j hw) (hFU i hx) hwx ▸ hw
    obtain ⟨y, ⟨hyi, hyj⟩, hy⟩ := mem_closure_iff.1 (hclK j (hfrK j hxj)) _
      ((hV i).inter (hV j)) ⟨hKV i hx, hKV j hxj⟩
    refine hVout i y ⟨hyi, fun h => hsep j i hij.symm y h hy⟩ ?_
    rw [hBB, ← hVeq j ⟨hyj, interior_subset hy⟩]
    exact mem_image_of_mem (Gi j) (interior_subset hy)
  let G : E → E := fun x => if h : ∃ i, x ∈ interior (K i) then Gi h.choose x else g x
  have hGS : ∀ x ∈ S, G x = g x := fun x hx => dif_neg fun ⟨i, hi⟩ => hSout i x hx hi
  have hGint' : ∀ i, ∀ x ∈ interior (K i), G x = Gi i x := fun i x hx => by
    have h : ∃ i, x ∈ interior (K i) := ⟨i, hx⟩
    have hi : h.choose = i := by_contra fun hne =>
      hsep h.choose i hne x (interior_subset hx) h.choose_spec
    simp only [G, dif_pos h, hi]
  have hGK : ∀ i, ∀ x ∈ K i, G x = Gi i x := fun i x hx => by
    by_cases hxi : x ∈ interior (K i)
    · exact hGint' i x hxi
    · have hxf : x ∈ frontier (K i) := ⟨subset_closure hx, hxi⟩
      rw [hGS x (Or.inl (mem_iUnion.2 ⟨i, hxf⟩)), hVeq i ⟨hKV i hxf, hx⟩]
  have hcase : ∀ x : E, x ∈ S ∨ ∃ i, x ∈ interior (K i) := fun x => by
    rcases hcover.ge (mem_univ x) with hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hxi : x ∈ interior (K i)
      · exact Or.inr ⟨i, hxi⟩
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, subset_closure hi, hxi⟩))
    · exact Or.inl (Or.inr hx)
  refine ⟨G, ?_, ?_, ⟨interior {x | G x = g x}, isOpen_interior, fun x hx => ?_,
    fun x hx => (interior_subset hx : x ∈ {x | G x = g x})⟩, fun i C' hC₁ hC₂ hsub => ?_⟩
  · rw [← continuousOn_univ, ← hcover]
    exact (hlf.continuousOn_iUnion (fun i => (hK i).isClosed) fun i =>
      (hGc i).congr (hGK i)).union_of_isClosed
      ((hg.mono hEU).congr fun x hx => hGS x (Or.inr hx))
      (hlf.isClosed_iUnion fun i => (hK i).isClosed) hends
  · intro x y h
    wlog hxy : x ∈ S → y ∈ S generalizing x y
    · exact (this h.symm fun _ => (Classical.not_imp.1 hxy).1).symm
    rcases hcase x with hx | ⟨i, hi⟩
    · rw [hGS x hx, hGS y (hxy hx)] at h
      exact hinj (hSU hx) (hSU (hxy hx)) h
    rw [hGint' i x hi] at h
    have hGx : Gi i x ∈ interior (Gi i '' K i) := hGint i ▸ mem_image_of_mem (Gi i) hi
    by_cases hy : y ∈ K i
    · rw [hGK i y hy] at h
      exact hGi i (interior_subset hi) hy h
    rcases hcase y with hyS | ⟨j, hj⟩
    · rw [hGS y hyS] at h
      exact absurd (h ▸ interior_subset hGx) (haway i y hyS hy)
    · rw [hGint' j y hj] at h
      have hGy : Gi j y ∈ interior (Gi j '' K j) := hGint j ▸ mem_image_of_mem (Gi j) hj
      have hij : i ≠ j := fun e => hy (e ▸ interior_subset hj)
      exact ((hint i j hij).le_bot ⟨hGx, h ▸ hGy⟩).elim
  · have hfin := hlf.point_finite x
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem
      ((biInter_mem hfin).2 fun i hi => (hV i).mem_nhds
        (hKV i ⟨subset_closure hi, hSout i x hx⟩))
      (hlf.iInter_compl_mem_nhds (fun i => (hK i).isClosed) x)) ?_)
    rintro y ⟨hy₁, hy₂⟩
    rw [mem_iInter₂] at hy₁ hy₂
    by_cases hyi : ∃ i, y ∈ interior (K i)
    · obtain ⟨i, hi⟩ := hyi
      have hxi : x ∈ K i := by_contra fun h => hy₂ i h (interior_subset hi)
      exact (hGint' i y hi).trans (hVeq i ⟨hy₁ i hxi, interior_subset hi⟩)
    · exact dif_neg hyi
  · rw [image_congr (hGK i)]
    exact subset_of_frontier_subset ((hK i).image_of_continuousOn (hGc i)) hC₁ hC₂
      ((hGfr i).le.trans hsub)

end Canon.Smoothing

end
