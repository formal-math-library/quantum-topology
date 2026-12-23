import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Listing

/-!
# What the test of admissible coordinates says

For a list of values at the disc types of a listed complex the tests of the quadrilateral condition,
of the matching equations, of the loops and of the Euler characteristic are the conditions on the
coordinates.

## Main definitions

* `Canon.Complexity.NormalDisc.ListsLoops`: a list lists some loops of edges.
* `Canon.Complexity.NormalDisc.IsVertexDisc`: admissible vertex coordinates with one point on each
  loop and Euler characteristic one.

## Main results

* `Canon.Complexity.NormalDisc.Lists.isAdmissible_iff`, `weightOf_eq`, `euler_iff`.
-/

namespace Canon.Complexity.NormalDisc

open TetraComplex

variable {V : Type} [LinearOrder V]

/-- The list has the loops, each as a list of its edges, each edge as the list of its ends. -/
structure ListsLoops (Ms : Finset (Finset (Finset V))) (m : List (List (List V))) : Prop where
  sides : ∀ M ∈ m, ∀ e ∈ M, e.Nodup ∧ e.length = 2
  nodup : ∀ M ∈ m, (M.map List.toFinset).Nodup
  mem : ∀ μ, μ ∈ Ms ↔ ∃ M ∈ m, (M.map List.toFinset).toFinset = μ

/-- Coordinates of a vertex disc for some loops: admissible, a vertex, one point on each loop, and
twice the points and discs exceed by two the incidences of points with triangles. -/
structure IsVertexDisc (K : TetraComplex V) (Ms : Finset (Finset (Finset V)))
    (v : Finset V → Finset V → ℕ) : Prop where
  admissible : K.IsAdmissible v
  unit : ∀ μ ∈ Ms, ∑ e ∈ μ, K.edgeWeight v e = 1
  euler : 2 * ∑ e ∈ K.edges, K.edgeWeight v e + 2 * ∑ s ∈ K.tets, ∑ U ∈ discParts s, v s U =
    2 + ∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card
  vertex : K.IsVertexVector v

/-- An entry stays when repetitions are dropped. -/
theorem mem_withoutRepeats {β : Type} [DecidableEq β] {m : List β} {b : β} :
    b ∈ withoutRepeats m ↔ b ∈ m := by
  induction m using List.reverseRecOn with
  | nil => rfl
  | append_singleton m c ih =>
    rw [withoutRepeats, List.foldl_append, List.foldl_cons, List.foldl_nil, ← withoutRepeats]
    cases h : (withoutRepeats m).any fun d => decide (d = c)
    · simp [ih, or_comm]
    · simp only [List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨d, hd, rfl⟩ := h
      simp only [cond_true, ih, List.mem_append, List.mem_singleton]
      exact ⟨.inl, fun h => h.elim id fun e => ih.1 (e ▸ hd)⟩

/-- No repetition is left. -/
theorem nodup_withoutRepeats {β : Type} [DecidableEq β] (m : List β) :
    (withoutRepeats m).Nodup := by
  induction m using List.reverseRecOn with
  | nil => simp [withoutRepeats]
  | append_singleton m c ih =>
    rw [withoutRepeats, List.foldl_append, List.foldl_cons, List.foldl_nil, ← withoutRepeats]
    cases h : (withoutRepeats m).any fun d => decide (d = c)
    · simp only [List.any_eq_false, decide_eq_true_eq] at h
      simpa [ih] using fun hc => h c hc rfl
    · exact ih

/-- A sum over sorted lists without repetition is a sum over their sets. -/
theorem sum_map_withoutRepeats {L : List (List V)} (hs : ∀ e ∈ L, e.Pairwise (· < ·))
    (f : Finset V → ℤ) :
    ((withoutRepeats L).map fun e => f e.toFinset).sum = ∑ s ∈ (L.map List.toFinset).toFinset, f s
    := by
  rw [← List.sum_toFinset _ (nodup_withoutRepeats L)]
  refine Finset.sum_bij (fun e _ => e.toFinset)
    (fun e he => List.mem_toFinset.2 (List.mem_map_of_mem
      (mem_withoutRepeats.1 (List.mem_toFinset.1 he))))
    (fun e he e' he' h => ?_) (fun s hs' => ?_) fun _ _ => rfl
  · have h₁ := hs e (mem_withoutRepeats.1 (List.mem_toFinset.1 he))
    have h₂ := hs e' (mem_withoutRepeats.1 (List.mem_toFinset.1 he'))
    rw [← (List.toFinset_sort (· ≤ ·) (h₁.imp fun h => ne_of_lt h)).2 (h₁.imp le_of_lt),
      ← (List.toFinset_sort (· ≤ ·) (h₂.imp fun h => ne_of_lt h)).2 (h₂.imp le_of_lt), h]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs')
    exact ⟨e, List.mem_toFinset.2 (mem_withoutRepeats.2 he), rfl⟩

variable {K : TetraComplex V} {l : List (Tet V)}

/-- Parts, faces and edges of a listed tetrahedron are in increasing order. -/
theorem Lists.sorted (h : Lists K l) {q : Tet V} (hq : q ∈ l) {U : List V}
    (hU : U ∈ parts q ∨ U ∈ faces q ∨ U ∈ edges q) : U.Pairwise (· < ·) := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨h₁, h₂, h₃⟩ := h.increasing _ hq
  dsimp only at h₁ h₂ h₃
  simp only [parts, faces, edges, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [h₁, h₂, h₃, h₁.trans h₂, h₂.trans h₃, h₁.trans (h₂.trans h₃)]

/-- The faces of a listed tetrahedron, as sets, are its subsets of three vertices. -/
theorem Lists.faces_spec (h : Lists K l) {q : Tet V} (hq : q ∈ l) :
    ((faces q).map List.toFinset).toFinset = (tetSet q).powersetCard 3 := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨h₁, h₂, h₃⟩ := h.increasing _ hq
  dsimp only at h₁ h₂ h₃
  have hne := And.intro h₁.ne (And.intro (h₁.trans h₂).ne (And.intro (h₁.trans (h₂.trans h₃)).ne
    (And.intro h₂.ne (And.intro (h₂.trans h₃).ne h₃.ne))))
  refine Finset.eq_of_subset_of_card_le (fun F hF => ?_) ?_
  · simp only [faces, List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl <;>
      simp [Finset.mem_powersetCard, tetSet, vertices, Finset.insert_subset_iff, hne]
  · rw [Finset.card_powersetCard, List.toFinset_card_of_nodup]
    · simp [tetSet, vertices, faces, hne]
    · refine List.Nodup.of_map
        (fun U => [decide (a ∈ U), decide (b ∈ U), decide (c ∈ U), decide (d ∈ U)]) ?_
      simp [faces, hne, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm,
        hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]

/-- The edges of a listed tetrahedron, as sets, are its pairs of vertices. -/
theorem Lists.edges_spec (h : Lists K l) {q : Tet V} (hq : q ∈ l) :
    ((edges q).map List.toFinset).toFinset = (tetSet q).powersetCard 2 := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨h₁, h₂, h₃⟩ := h.increasing _ hq
  dsimp only at h₁ h₂ h₃
  have hne := And.intro h₁.ne (And.intro (h₁.trans h₂).ne (And.intro (h₁.trans (h₂.trans h₃)).ne
    (And.intro h₂.ne (And.intro (h₂.trans h₃).ne h₃.ne))))
  refine Finset.eq_of_subset_of_card_le (fun F hF => ?_) ?_
  · simp only [edges, List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Finset.mem_powersetCard, tetSet, vertices, Finset.insert_subset_iff, hne]
  · rw [Finset.card_powersetCard, List.toFinset_card_of_nodup]
    · simp [tetSet, vertices, edges, hne, show Nat.choose 4 2 = 6 from rfl]
    · refine List.Nodup.of_map
        (fun U => [decide (a ∈ U), decide (b ∈ U), decide (c ∈ U), decide (d ∈ U)]) ?_
      simp [edges, hne, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm,
        hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]

/-- The listed edges are the edges of the complex. -/
theorem Lists.edges_eq (h : Lists K l) :
    ((l.flatMap edges).map List.toFinset).toFinset = K.edges := by
  ext e
  simp only [List.mem_toFinset, List.map_flatMap, List.mem_flatMap, TetraComplex.edges,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, he⟩
    exact ⟨tetSet q, (h.mem_tets _).2 ⟨q, hq, rfl⟩, h.edges_spec hq ▸ List.mem_toFinset.2 he⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨q, hq, rfl⟩ := (h.mem_tets s).1 hs
    exact ⟨q, hq, List.mem_toFinset.1 (h.edges_spec hq ▸ he)⟩

/-- The listed faces are the triangles of the complex. -/
theorem Lists.faces_eq (h : Lists K l) :
    ((l.flatMap faces).map List.toFinset).toFinset = K.triangles := by
  ext e
  simp only [List.mem_toFinset, List.map_flatMap, List.mem_flatMap, TetraComplex.triangles,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, he⟩
    exact ⟨tetSet q, (h.mem_tets _).2 ⟨q, hq, rfl⟩, h.faces_spec hq ▸ List.mem_toFinset.2 he⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨q, hq, rfl⟩ := (h.mem_tets s).1 hs
    exact ⟨q, hq, List.mem_toFinset.1 (h.faces_spec hq ▸ he)⟩

/-- The listed equations. -/
theorem mem_equations {r : Equation V} : r ∈ equations l ↔ r.1.1 ∈ l ∧ r.1.2 ∈ l ∧
    r.2.1 ∈ faces r.1.1 ∧ r.2.1.toFinset ⊆ tetSet r.1.2 ∧ r.2.2 ∈ r.2.1 := by
  obtain ⟨⟨q, u⟩, F, a⟩ := r
  simp only [equations, List.mem_flatMap]
  constructor
  · rintro ⟨q', hq, u', hu, F', hF, hm⟩
    cases hp : isPartOf F' (vertices u')
    · simp [hp] at hm
    · simp only [hp, cond_true, List.mem_map] at hm
      obtain ⟨a', ha, e⟩ := hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
      exact ⟨hq, hu, hF, isPartOf_iff.1 hp, ha⟩
  · rintro ⟨hq, hu, hF, hsub, ha⟩
    exact ⟨q, hq, u, hu, F, hF, by
      rw [isPartOf_iff.2 hsub]; exact List.mem_map.2 ⟨a, ha, rfl⟩⟩

variable {E : List (DiscType V × ℤ)} {v : Finset V → Finset V → ℕ}

/-- Signed arcs of coordinates with natural values are their arcs. -/
theorem arcTotal_eq_arcCount {x : Finset V → Finset V → ℤ} {s : Finset V}
    (hv : ∀ U ∈ discParts s, x s U = v s U) (F : Finset V) (a : V) :
    arcTotal x s F a = arcCount v s F a := by
  rw [arcTotal, arcCount, Nat.cast_sum]
  exact Finset.sum_congr rfl fun U hU => hv U (Finset.mem_filter.1 hU).1

/-- The matching test holds exactly for matching coordinates. -/
theorem Lists.isMatching_iff (h : Lists K l) (hE : E.map Prod.fst = discTypes l) :
    isMatching l E = true ↔ ∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s →
      F ⊆ t → ∀ a ∈ F, arcTotal (coordsOf E) s F a = arcTotal (coordsOf E) t F a := by
  simp only [isMatching, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hm s hs t ht F hF hFs hFt a ha
    obtain ⟨q, hq, rfl⟩ := (h.mem_tets s).1 hs
    obtain ⟨u, hu, rfl⟩ := (h.mem_tets t).1 ht
    obtain ⟨F', hF', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1
      ((h.faces_spec hq).symm ▸ Finset.mem_powersetCard.2 ⟨hFs, hF⟩ :
        F ∈ ((faces q).map List.toFinset).toFinset))
    rw [← h.arcsIn_eq hE hq (List.mem_toFinset.1 ha), ← h.arcsIn_eq hE hu (List.mem_toFinset.1 ha)]
    exact hm ((q, u), F', a) (mem_equations.2 ⟨hq, hu, hF', hFt, List.mem_toFinset.1 ha⟩)
  · intro hm r hr
    obtain ⟨hq, hu, hF, hsub, ha⟩ := mem_equations.1 hr
    have hF' : r.2.1.toFinset ∈ (tetSet r.1.1).powersetCard 3 :=
      h.faces_spec hq ▸ List.mem_toFinset.2 (List.mem_map_of_mem hF)
    obtain ⟨hFq, hF3⟩ := Finset.mem_powersetCard.1 hF'
    rw [h.arcsIn_eq hE hq ha, h.arcsIn_eq hE hu ha]
    exact hm _ ((h.mem_tets _).2 ⟨_, hq, rfl⟩) _ ((h.mem_tets _).2 ⟨_, hu, rfl⟩) _ hF3 hFq hsub _
      (List.mem_toFinset.2 ha)

/-- The tests of one kind of quadrilateral and of matching hold exactly for admissible
coordinates. -/
theorem Lists.isAdmissible_iff (h : Lists K l) (hE : E.map Prod.fst = discTypes l)
    (hv : ∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf E s U = v s U) :
    (hasOneQuad E = true ∧ isMatching l E = true) ↔ K.IsAdmissible v := by
  have hval : ∀ x ∈ E, x.1 ∈ discTypes l ∧
      x.2 = (v (typeSet x.1).1 (typeSet x.1).2 : ℤ) := fun x hx => by
    rw [h.eq_map_coordsOf hE] at hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hs, hU⟩ := h.typeSet_mem ht
    exact ⟨ht, hv _ hs _ hU⟩
  have hlen : ∀ x ∈ E, x.1.2.length = (typeSet x.1).2.card := fun x hx => by
    have ht := (hval x hx).1
    simp only [discTypes, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨q, hq, U, hU, e⟩ := ht
    rw [← e]
    exact (List.toFinset_card_of_nodup ((h.sorted hq (.inl hU)).imp fun h => ne_of_lt h)).symm
  have hmem : ∀ t ∈ discTypes l, (t, coordsOf E (typeSet t).1 (typeSet t).2) ∈ E := fun t ht => by
    conv => congr; rw [h.eq_map_coordsOf hE]
    exact List.mem_map.2 ⟨t, ht, rfl⟩
  rw [h.isMatching_iff hE]
  have harc : ∀ s ∈ K.tets, ∀ F a, arcTotal (coordsOf E) s F a = arcCount v s F a :=
    fun s hs F a => arcTotal_eq_arcCount (fun U hU => hv s hs U hU) F a
  constructor
  · rintro ⟨hq, hm⟩
    simp only [hasOneQuad, List.all_eq_true] at hq
    refine ⟨fun s hs U hU W hW hU2 hW2 hu hw => ?_, fun s hs t ht F hF hFs hFt a ha => ?_⟩
    · obtain ⟨t, ht, et⟩ := h.exists_typeSet hs hU
      obtain ⟨t', ht', et'⟩ := h.exists_typeSet hs hW
      have := hq _ (hmem t ht) _ (hmem t' ht')
      have e₁ : t.1 = t'.1 := by
        obtain ⟨q, hq', -⟩ := List.mem_flatMap.1 ht
        simp only [discTypes, List.mem_flatMap, List.mem_map] at ht ht'
        obtain ⟨q₁, hq₁, _, -, rfl⟩ := ht
        obtain ⟨q₂, hq₂, _, -, rfl⟩ := ht'
        exact h.tetSet_injOn hq₁ hq₂
          ((congrArg Prod.fst et).trans (congrArg Prod.fst et').symm)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        e₁, not_true_eq_false, or_false] at this
      have l₁ := hlen _ (hmem t ht)
      have l₂ := hlen _ (hmem t' ht')
      simp only [et, et', hU2, hW2] at l₁ l₂
      simp only [l₁, l₂, et, et', not_true_eq_false, false_or, hv s hs U hU, hv s hs W hW,
        Nat.cast_eq_zero, hu, hw] at this
      have e₂ := congrArg List.toFinset this
      exact ((congrArg Prod.snd et).symm.trans e₂).trans (congrArg Prod.snd et')
    · exact_mod_cast (harc s hs F a).symm.trans ((hm s hs t ht F hF hFs hFt a ha).trans
        (harc t ht F a))
  · intro ha
    refine ⟨?_, fun s hs t ht F hF hFs hFt a haF => by
      rw [harc s hs, harc t ht, ha.matching s hs t ht F hF hFs hFt a haF]⟩
    simp only [hasOneQuad, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    intro x hx y hy
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨⟨⟨⟨⟨hx2, hy2⟩, ht⟩, hx0⟩, hy0⟩, hne⟩ := hc
    obtain ⟨hxt, hxv⟩ := hval x hx
    obtain ⟨hyt, hyv⟩ := hval y hy
    have hs : (typeSet x.1).1 = (typeSet y.1).1 := congrArg tetSet ht
    refine hne (congrArg Prod.snd (h.typeSet_injOn hxt hyt (Prod.ext hs ?_)))
    refine ha.quad _ (h.typeSet_mem hxt).1 _ (h.typeSet_mem hxt).2 _
      (hs ▸ (h.typeSet_mem hyt).2) ((hlen x hx).symm.trans hx2) ((hlen y hy).symm.trans hy2)
      (fun e => hx0 (by rw [hxv, e]; rfl)) fun e => hy0 (by rw [hyv, ← hs, e]; rfl)

/-- The weight of an edge in a list is the weight of the edge. -/
theorem Lists.weightOf_eq (h : Lists K l) (hK : K.IsPseudoManifold)
    (hE : E.map Prod.fst = discTypes l)
    (hv : ∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf E s U = v s U)
    (ha : K.IsAdmissible v) {e : List V} (he : e.Nodup) (he2 : e.length = 2) :
    weightOf l E e = K.edgeWeight v e.toFinset := by
  rw [weightOf]
  rcases hf : l.filter (fun q => isPartOf e (vertices q)) with _ | ⟨q, r⟩
  · have : K.tetsAt e.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨hs, hes⟩ := Finset.mem_filter.1 hs
      obtain ⟨q, hq, rfl⟩ := (h.mem_tets s).1 hs
      exact List.filter_eq_nil_iff.1 hf q hq (isPartOf_iff.2 hes)
    simp [edgeWeight, this]
  · have hq : q ∈ l.filter (fun q => isPartOf e (vertices q)) := by simp [hf]
    obtain ⟨hq, hp⟩ := List.mem_filter.1 hq
    have hc : e.toFinset.card = 2 := by rw [List.toFinset_card_of_nodup he, he2]
    have hs := (h.mem_tets _).2 ⟨q, hq, rfl⟩
    rw [ha.edgeWeight_eq hK hs (isPartOf_iff.1 hp) hc, List.map_cons, List.head?_cons,
      Option.getD_some, h.crossingIn_eq hE hq he, crossing, Nat.cast_sum]
    exact Finset.sum_congr rfl fun U hU => hv _ hs U (Finset.mem_filter.1 hU).1

/-- The test of the loops. -/
theorem Lists.hasUnitLoops_iff (h : Lists K l) (hK : K.IsPseudoManifold)
    (hE : E.map Prod.fst = discTypes l)
    (hv : ∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf E s U = v s U)
    (ha : K.IsAdmissible v) {Ms : Finset (Finset (Finset V))} {m : List (List (List V))}
    (hm : ListsLoops Ms m) :
    hasUnitLoops l m E = true ↔ ∀ μ ∈ Ms, ∑ e ∈ μ, K.edgeWeight v e = 1 := by
  have key : ∀ M ∈ m, (M.map (weightOf l E)).sum =
      ((∑ e ∈ (M.map List.toFinset).toFinset, K.edgeWeight v e : ℕ) : ℤ) := fun M hM => by
    rw [Nat.cast_sum, List.sum_toFinset _ (hm.nodup M hM), List.map_map]
    exact congrArg List.sum (List.map_congr_left fun e he =>
      h.weightOf_eq hK hE hv ha (hm.sides M hM e he).1 (hm.sides M hM e he).2)
  simp only [hasUnitLoops, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hu μ hμ
    obtain ⟨M, hM, rfl⟩ := (hm.mem μ).1 hμ
    exact_mod_cast (key M hM).symm.trans (hu M hM)
  · intro hu M hM
    rw [key M hM, hu _ ((hm.mem _).2 ⟨M, hM, rfl⟩)]
    rfl

/-- The test of the Euler characteristic. -/
theorem Lists.euler_iff (h : Lists K l) (hK : K.IsPseudoManifold)
    (hE : E.map Prod.fst = discTypes l)
    (hv : ∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf E s U = v s U)
    (ha : K.IsAdmissible v) :
    twicePositive l E = 2 + incidenceSum l E ↔
      2 * ∑ e ∈ K.edges, K.edgeWeight v e + 2 * ∑ s ∈ K.tets, ∑ U ∈ discParts s, v s U =
        2 + ∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card := by
  have hsort : ∀ e ∈ l.flatMap edges, e.Pairwise (· < ·) := fun e he => by
    obtain ⟨q, hq, he⟩ := List.mem_flatMap.1 he
    exact h.sorted hq (.inr (.inr he))
  have hF : ∀ F ∈ l.flatMap faces, F.Pairwise (· < ·) := fun F hF => by
    obtain ⟨q, hq, hF⟩ := List.mem_flatMap.1 hF
    exact h.sorted hq (.inr (.inl hF))
  have hw : ∀ e ∈ withoutRepeats (l.flatMap edges),
      weightOf l E e = (K.edgeWeight v e.toFinset : ℤ) := fun e he => by
    obtain ⟨q, hq, he⟩ := List.mem_flatMap.1 (mem_withoutRepeats.1 he)
    refine h.weightOf_eq hK hE hv ha ((h.sorted hq (.inr (.inr he))).imp fun h => ne_of_lt h) ?_
    obtain ⟨a, b, c, d⟩ := q
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hn : ∀ e : List V, (((withoutRepeats (l.flatMap faces)).filter (isPartOf e)).length : ℤ) =
      ((K.trianglesAt e.toFinset).card : ℤ) := fun e => by
    rw [trianglesAt, Finset.card_filter, Nat.cast_sum, ← h.faces_eq,
      ← sum_map_withoutRepeats hF fun F => ((if e.toFinset ⊆ F then 1 else 0 : ℕ) : ℤ)]
    induction withoutRepeats (l.flatMap faces) with
    | nil => rfl
    | cons F r ih =>
      by_cases hc : isPartOf e F = true
      · rw [List.filter_cons_of_pos hc, List.map_cons, List.sum_cons, ← ih,
          if_pos (isPartOf_iff.1 hc), List.length_cons]
        push_cast
        ring
      · rw [List.filter_cons_of_neg hc, List.map_cons, List.sum_cons, ← ih,
          if_neg fun e => hc (isPartOf_iff.2 e)]
        simp
  have h₁ : twicePositive l E = 2 * ((∑ e ∈ K.edges, K.edgeWeight v e : ℕ) : ℤ) +
      2 * ((∑ s ∈ K.tets, ∑ U ∈ discParts s, v s U : ℕ) : ℤ) := by
    rw [twicePositive, List.map_congr_left hw,
      sum_map_withoutRepeats hsort fun e => (K.edgeWeight v e : ℤ), h.edges_eq, Nat.cast_sum]
    congr 2
    have := h.sumWhere_eq hE (fun _ => true) (fun _ _ => True) fun _ _ => by simp
    simp only [sumWhere, cond_true, if_true] at this
    rw [show E.map Prod.snd = E.map fun x => x.2 from rfl, this]
    push_cast
    exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun U hU => hv s hs U hU
  have h₂ : incidenceSum l E =
      ((∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card : ℕ) : ℤ) := by
    rw [incidenceSum, ← h.edges_eq, Nat.cast_sum,
      ← sum_map_withoutRepeats hsort fun e => ((K.edgeWeight v e * (K.trianglesAt e).card : ℕ) : ℤ)]
    exact congrArg List.sum (List.map_congr_left fun e he => by rw [hw e he, hn e]; push_cast; rfl)
  rw [h₁, h₂]
  exact_mod_cast Iff.rfl

end Canon.Complexity.NormalDisc
