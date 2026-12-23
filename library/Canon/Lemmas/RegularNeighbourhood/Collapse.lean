/-
Collapses of derived neighbourhoods.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.HandleCalculus.Collapse.Toggle
import Canon.Lemmas.RegularNeighbourhood.Derived

/-!
# Collapses of derived neighbourhoods

Let `L` be a full subcomplex of the finite complex `K`.  The simplices of a derived subdivision of
`K` that meet `L` make a neighbourhood of `L`, which collapses onto `L`: the simplices of `K` which
have some but not all vertices in `L` are removed in the order of their dimension, the largest
first, where the link of the centre of `s` in what is left is a cone with apex the centre of the
face of `s` in `L`.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.polyhedronCollapses_of_full`: the collapse.
-/

open Geometry Geometry.SimplicialComplex Published2.DerivedSubdivision

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K L : SimplicialComplex ℝ E} {c : Finset E → E}

/-- Centres of a complex are centres of its subcomplexes. -/
theorem isCentreMap_of_subset (hc : IsCentreMap K c) (hLK : L.faces ⊆ K.faces) :
    IsCentreMap L c := fun s hs => hc s (hLK hs)

/-- A simplex of a derived subdivision meets a subcomplex exactly when it contains the centre of
one of its simplices. -/
theorem convexHull_inter_space_nonempty_iff (hc : IsCentreMap K c) (hLK : L.faces ⊆ K.faces)
    {t : Finset E} (ht : t ∈ (derivedSubdivision K c hc).faces) :
    (convexHull ℝ (t : Set E) ∩ L.space).Nonempty ↔ ∃ s ∈ L.faces, c s ∈ t := by
  constructor
  · rintro ⟨p, hpt, hpL⟩
    rw [← space_derivedSubdivision (isCentreMap_of_subset hc hLK), mem_space_iff] at hpL
    obtain ⟨u, ⟨C, hne, hC, h, hu⟩, hpu⟩ := hpL
    have hp := (derivedSubdivision K c hc).inter_subset_convexHull ht
      ⟨C, hne, hC.trans hLK, h, hu⟩ ⟨hpt, hpu⟩
    obtain ⟨q, hqt, hqu⟩ := convexHull_nonempty_iff.1 ⟨p, hp⟩
    obtain ⟨s, hs, rfl⟩ : q ∈ c '' C := hu ▸ hqu
    exact ⟨s, hC hs, hqt⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨c s, subset_convexHull ℝ _ hst, L.convexHull_subset_space hs (hc s (hLK hs)).1⟩

/-- A face of a derived subdivision stays one with the centre of a simplex which is comparable with
all simplices of its chain. -/
theorem insert_centre_mem_faces [DecidableEq E] (hc : IsCentreMap K c) {t r : Finset E}
    (ht : t ∈ (derivedSubdivision K c hc).faces) (hr : r ∈ K.faces)
    (h : ∀ s ∈ K.faces, c s ∈ t → r ⊆ s ∨ s ⊆ r) :
    insert (c r) t ∈ (derivedSubdivision K c hc).faces := by
  rw [mem_faces_derivedSubdivision_iff] at ht ⊢
  have key {s : Finset E} (hs : s ∈ K.faces) (hst : c s ∈ insert (c r) t) : s = r ∨ c s ∈ t :=
    (Finset.mem_insert.1 hst).imp (injOn_centre hc hs hr) id
  refine ⟨Finset.insert_nonempty _ _, fun p hp => ?_, fun s hs u hu hst hut => ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    exacts [⟨r, hr, rfl⟩, ht.2.1 p hp]
  · rcases key hs hst with rfl | hs' <;> rcases key hu hut with rfl | hu'
    exacts [Or.inl subset_rfl, h u hu hu', (h s hs hs').symm, ht.2.2 s hs u hu hs' hu']

/-- Among the simplices of the chain of a face with a given property there is a least one. -/
theorem exists_least (hc : IsCentreMap K c) {t : Finset E}
    (ht : t ∈ (derivedSubdivision K c hc).faces) {p : Finset E → Prop}
    (h : ∃ s ∈ K.faces, c s ∈ t ∧ p s) :
    ∃ s ∈ K.faces, c s ∈ t ∧ p s ∧ ∀ u ∈ K.faces, c u ∈ t → p u → s ⊆ u := by
  obtain ⟨s, ⟨hs, hst, hps⟩, hmin⟩ := Finset.isWellFounded_ssubset.wf.has_min
    {s | s ∈ K.faces ∧ c s ∈ t ∧ p s} h
  refine ⟨s, hs, hst, hps, fun u hu hut hpu => ?_⟩
  refine (((mem_faces_derivedSubdivision_iff hc).1 ht).2.2 s hs u hu hst hut).elim id fun hus => ?_
  by_contra hsu
  exact hmin u ⟨hu, hut, hpu⟩ ⟨hus, hsu⟩

/-- **Collapse of a derived neighbourhood.** The union of the closed simplices of a derived
subdivision of a finite complex which meet a full subcomplex collapses onto that subcomplex. -/
theorem polyhedronCollapses_of_full (hc : IsCentreMap K c) (hK : K.faces.Finite)
    (hLK : L.faces ⊆ K.faces)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    PolyhedronCollapses (⋃ t ∈ {t ∈ (derivedSubdivision K c hc).faces |
      (convexHull ℝ (t : Set E) ∩ L.space).Nonempty}, convexHull ℝ (t : Set E)) L.space := by
  classical
  have hcL := isCentreMap_of_subset hc hLK
  have hvert {s : Finset E} (hs : s ∈ L.faces) {v : E} (hv : v ∈ s) : v ∈ L.vertices :=
    L.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  let S := HandleCalculus.restrictFaces (derivedSubdivision K c hc)
    (fun t => ∀ s ∈ K.faces, c s ∈ t → ∃ v ∈ s, v ∈ L.vertices)
    fun s t hts h u hu hut => h u hu (hts hut)
  refine ⟨S, derivedSubdivision L c hcL, (finite_derivedSubdivision hK hc).subset fun _ h => h.1,
    ?_, space_derivedSubdivision hcL, ?_⟩
  · ext p
    simp only [mem_space_iff, Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨t, ⟨ht, htL⟩, hp⟩
      obtain ⟨s, hs, hst, -, hmin⟩ := exists_least hc ht (p := fun _ => True) <| by
        obtain ⟨hne, hct, -⟩ := (mem_faces_derivedSubdivision_iff hc).1 ht
        obtain ⟨q, hq⟩ := hne
        obtain ⟨s, hs, rfl⟩ := hct q hq
        exact ⟨s, hs, hq, trivial⟩
      obtain ⟨v, hvs, hv⟩ := htL s hs hst
      have hi := insert_centre_mem_faces hc ht (hLK hv) fun u hu hut =>
        Or.inl (Finset.singleton_subset_iff.2 (hmin u hu hut trivial hvs))
      exact ⟨_, ⟨hi, (convexHull_inter_space_nonempty_iff hc hLK hi).2
        ⟨{v}, hv, Finset.mem_insert_self _ _⟩⟩, convexHull_mono (by simp) hp⟩
    · rintro ⟨t, ⟨ht, htL⟩, hp⟩
      obtain ⟨r, hr, hrt⟩ := (convexHull_inter_space_nonempty_iff hc hLK ht).1 htL
      refine ⟨t, ⟨ht, fun s hs hst => ?_⟩, hp⟩
      rcases ((mem_faces_derivedSubdivision_iff hc).1 ht).2.2 r (hLK hr) s hs hrt hst with h | h
      · obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hr
        exact ⟨v, h hv, hvert hr hv⟩
      · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
        exact ⟨v, hv, hvert hr (h hv)⟩
  · -- the least simplex `σ v` of a chain which is not in `L`, and its face `τ v` in `L`
    have hex : ∀ v ∈ S.faces, v ∉ (derivedSubdivision L c hcL).faces → ∃ s, s ∈ K.faces ∧
        c s ∈ v ∧ s ∉ L.faces ∧ ∀ u ∈ K.faces, c u ∈ v → u ∉ L.faces → s ⊆ u := by
      intro v hv hvL
      refine exists_least hc hv.1 ?_
      by_contra! h
      obtain ⟨hne, hcv, hv⟩ := (mem_faces_derivedSubdivision_iff hc).1 hv.1
      refine hvL ((mem_faces_derivedSubdivision_iff hcL).2 ⟨hne, fun p hp => ?_,
        fun s hs u hu => hv s (hLK hs) u (hLK hu)⟩)
      obtain ⟨s, hs, rfl⟩ := hcv p hp
      exact ⟨s, h s hs hp, rfl⟩
    choose! σ hσK hσv hσL hσ using hex
    let τ v := (σ v).filter (· ∈ L.vertices)
    have hτ : ∀ v ∈ S.faces, v ∉ (derivedSubdivision L c hcL).faces → τ v ∈ L.faces := by
      intro v hv hvL
      obtain ⟨x, hx, hxL⟩ := hv.2 _ (hσK v hv hvL) (hσv v hv hvL)
      exact hfull _ (K.down_closed (hσK v hv hvL) (Finset.filter_subset _ _)
        ⟨x, Finset.mem_filter.2 ⟨hx, hxL⟩⟩) fun y hy => (Finset.mem_filter.1 hy).2
    have huniq : ∀ v ∈ S.faces, v ∉ (derivedSubdivision L c hcL).faces → ∀ w ∈ S.faces,
        w ∉ (derivedSubdivision L c hcL).faces →
        (∀ s ∈ K.faces, s ∉ L.faces → (c s ∈ v ↔ c s ∈ w)) → σ v = σ w := by
      intro v hv hvL w hw hwL h
      exact (hσ v hv hvL _ (hσK w hw hwL) ((h _ (hσK w hw hwL) (hσL w hw hwL)).2 (hσv w hw hwL))
        (hσL w hw hwL)).antisymm (hσ w hw hwL _ (hσK v hv hvL)
        ((h _ (hσK v hv hvL) (hσL v hv hvL)).1 (hσv v hv hvL)) (hσL v hv hvL))
    have hmem {t s : Finset E} (ht : t ∈ (derivedSubdivision L c hcL).faces) (hs : s ∈ K.faces)
        (hst : c s ∈ t) : s ∈ L.faces := by
      obtain ⟨u, hu, hus⟩ := ((mem_faces_derivedSubdivision_iff hcL).1 ht).2.1 _ hst
      exact injOn_centre hc (hLK hu) hs hus ▸ hu
    have hne {v : Finset E} (hv : v ∈ S.faces) (hvL : v ∉ (derivedSubdivision L c hcL).faces)
        {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces) : c s ≠ c (τ v) := fun h =>
      hsL (injOn_centre hc hs (hLK (hτ v hv hvL)) h ▸ hτ v hv hvL)
    obtain ⟨B, hB⟩ := (hK.image Finset.card).bddAbove
    refine HandleCalculus.reflTransGen_collapse_of_toggle S _
      ((finite_derivedSubdivision hK hc).subset fun _ h => h.1) (fun t ht => ?_) (fun v => c (τ v))
      (fun v => B - (σ v).card) (fun v hv hvL => ?_) (fun v hv hvL hτv => ?_)
      fun v hv w hw hvL hwL hvw => ?_
    · refine ⟨?_, fun s hs hst => (K.nonempty_of_mem_faces hs).imp fun v hv =>
        ⟨hv, hvert (hmem ht hs hst) hv⟩⟩
      obtain ⟨C, hC₀, hC, h⟩ := ht
      exact ⟨C, hC₀, hC.trans hLK, h⟩
    · have hi : insert (c (τ v)) v ∈ S.faces := by
        refine ⟨insert_centre_mem_faces hc hv.1 (hLK (hτ v hv hvL)) fun s hs hsv => ?_,
          fun s hs hsv => ?_⟩
        · by_cases hsL : s ∈ L.faces
          · refine Or.inr fun x hx => Finset.mem_filter.2 ⟨?_, hvert hsL hx⟩
            refine (((mem_faces_derivedSubdivision_iff hc).1 hv.1).2.2 s hs _ (hσK v hv hvL) hsv
              (hσv v hv hvL)).elim (fun h => h hx) fun h => ?_
            exact absurd (L.down_closed hsL h (K.nonempty_of_mem_faces (hσK v hv hvL)))
              (hσL v hv hvL)
          · exact Or.inl ((Finset.filter_subset _ _).trans (hσ v hv hvL s hs hsv hsL))
        · by_cases hsL : s ∈ L.faces
          · exact (K.nonempty_of_mem_faces hs).imp fun v hv => ⟨hv, hvert hsL hv⟩
          · exact hv.2 s hs ((Finset.mem_insert.1 hsv).resolve_left (hne hv hvL hs hsL))
      have hσi : σ (insert (c (τ v)) v) = σ v := huniq _ hi (fun h => hσL v hv hvL
        (hmem h (hσK v hv hvL) (Finset.mem_insert_of_mem (hσv v hv hvL)))) v hv hvL
        fun s hs hsL => by rw [Finset.mem_insert, or_iff_right (hne hv hvL hs hsL)]
      simp only [τ, hσi]
      exact ⟨hi, trivial, trivial⟩
    · have hv' : c (σ v) ∈ v.erase (c (τ v)) :=
        Finset.mem_erase.2 ⟨hne hv hvL (hσK v hv hvL) (hσL v hv hvL), hσv v hv hvL⟩
      have hi : v.erase (c (τ v)) ∈ S.faces :=
        S.down_closed hv (Finset.erase_subset _ _) ⟨_, hv'⟩
      have hiL : v.erase (c (τ v)) ∉ (derivedSubdivision L c hcL).faces := fun h =>
        hσL v hv hvL (hmem h (hσK v hv hvL) hv')
      have hσi : σ (v.erase (c (τ v))) = σ v := huniq _ hi hiL v hv hvL fun s hs hsL => by
        rw [Finset.mem_erase, and_iff_right (hne hv hvL hs hsL)]
      simp only [τ, hσi]
      exact ⟨hi, hiL, trivial, trivial⟩
    · have hle : σ w ⊆ σ v := hσ w hw hwL _ (hσK v hv hvL) (hvw (hσv v hv hvL)) (hσL v hv hvL)
      refine ⟨Nat.sub_le_sub_left (Finset.card_le_card hle) B, fun h => ?_⟩
      have hv' : (σ v).card ≤ B := hB ⟨_, hσK v hv hvL, rfl⟩
      have hσ : σ w = σ v := Finset.eq_of_subset_of_card_le hle (by omega)
      simp only [τ, hσ]

end ComparisonTheorems.RegularNeighbourhood
