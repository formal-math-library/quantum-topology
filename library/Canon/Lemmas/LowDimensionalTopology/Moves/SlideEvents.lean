/-
A bound on the number of incidences during a slide of a polygon.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.ConeConvex
import Canon.Lemmas.Reidemeister.IncidenceFree
import Canon.Lemmas.Reidemeister.IncidenceStable
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Set.Infinite

/-!
# The number of events of a slide

When one vertex of a family of polygons moves along a straight segment and incidences of the
shadow happen at finitely many times only, they happen at most `n ^ 2 + n ^ 3` times, `n` being
the number of vertices: every pair of a vertex and an edge is incident at most once, and every
triple of edges of which at most one moves has a common point at most once.

## Main results

* `LowDimensionalTopology.card_events_le`: the bound for the incidence times of a slide of a picture.
* `LowDimensionalTopology.card_singleEvents_le`: the bound for the single events of a slide in space, seen
  through a linear projection.
-/

open Set Reidemeister

namespace LowDimensionalTopology

variable {ι : Type*} [DecidableEq ι] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A finite convex set of real numbers has at most one element. -/
theorem subsingleton_of_convex_of_finite {S : Set ℝ} (hS : Convex ℝ S) (hfin : S.Finite) :
    S.Subsingleton := by
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  by_contra hne
  exact Set.Icc_infinite (lt_of_le_of_ne hst hne) (hfin.subset (hS.ordConnected.out hs ht))

/-- The times of a slide at which a given vertex lies on a given edge of which it is not an end
point form a convex set. -/
theorem convex_setOf_vertexOnEdge (next : ι → ι) (x : ι → P) (m : ι) (p : P) (c e : ι) :
    Convex ℝ {τ : ℝ | VertexOnEdge next (slideAt x m p τ) c e} := by
  by_cases hce : c = e
  · convert convex_empty (𝕜 := ℝ) (E := ℝ)
    ext τ; simp [VertexOnEdge, hce]
  by_cases hcn : c = next e
  · convert convex_empty (𝕜 := ℝ) (E := ℝ)
    ext τ; simp [VertexOnEdge, hcn]
  by_cases hem : e = m
  · subst hem
    by_cases hnm : next e = e
    · convert convex_setOf_lineMap_mem (convex_singleton (x c)) (x e) p using 1
      ext τ; simp [VertexOnEdge, hce, hnm, slideAt_self, slideAt_of_ne x hce, eq_comm]
    · convert convex_setOf_lineMap_mem
        (convex_setOf_segment_inter_nonempty (x (next e)) (convex_singleton (x c))) (x e) p using 1
      ext τ; simp [VertexOnEdge, hce, hcn, slideAt_self, slideAt_of_ne x hce, slideAt_of_ne x hnm]
  by_cases hnm : next e = m
  · subst hnm
    convert convex_setOf_lineMap_mem
      (convex_setOf_segment_inter_nonempty (x e) (convex_singleton (x c))) (x (next e)) p using 1
    ext τ
    simp [VertexOnEdge, hce, hcn, slideAt_self, slideAt_of_ne x hcn, slideAt_of_ne x hem,
      segment_symm ℝ _ (x e)]
  by_cases hcm : c = m
  · subst hcm
    convert convex_setOf_lineMap_mem (convex_segment (x e) (x (next e))) (x c) p using 1
    ext τ
    simp [VertexOnEdge, hce, hcn, slideAt_self, slideAt_of_ne x hem, slideAt_of_ne x hnm]
  · have h : ∀ τ, VertexOnEdge next (slideAt x m p τ) c e ↔ VertexOnEdge next x c e := fun τ => by
      simp [VertexOnEdge, slideAt_of_ne x hcm, slideAt_of_ne x hem, slideAt_of_ne x hnm]
    simp only [h]
    by_cases h₀ : VertexOnEdge next x c e
    · simp [h₀, convex_univ]
    · simp [h₀, convex_empty]

/-- The times of a slide at which three edges, the last two not moving, have a common point form a
convex set. -/
theorem convex_setOf_triplePoint (next : ι → ι) (x : ι → P) (m : ι) (p : P) {a b c : ι}
    (hb : b ≠ m) (hb' : next b ≠ m) (hc : c ≠ m) (hc' : next c ≠ m) :
    Convex ℝ {τ : ℝ | TriplePoint next (slideAt x m p τ) a b c} := by
  by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
  swap
  · convert convex_empty (𝕜 := ℝ) (E := ℝ)
    ext τ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hd ⟨h.1, h.2.1, h.2.2.1⟩
  set K := segment ℝ (x b) (x (next b)) ∩ segment ℝ (x c) (x (next c)) with hKdef
  have hK : Convex ℝ K := (convex_segment _ _).inter (convex_segment _ _)
  have h : ∀ τ, TriplePoint next (slideAt x m p τ) a b c ↔
      (segment ℝ (slideAt x m p τ a) (slideAt x m p τ (next a)) ∩ K).Nonempty := fun τ => by
    simp [TriplePoint, hd.1, hd.2.1, hd.2.2, hKdef, slideAt_of_ne x hb, slideAt_of_ne x hb',
      slideAt_of_ne x hc, slideAt_of_ne x hc', Set.Nonempty]
  simp only [h]
  by_cases ham : a = m
  · subst ham
    by_cases hnm : next a = a
    · convert convex_setOf_lineMap_mem hK (x a) p using 1
      ext τ; simp [hnm, slideAt_self]
    · convert convex_setOf_lineMap_mem (convex_setOf_segment_inter_nonempty (x (next a)) hK)
        (x a) p using 1
      ext τ; simp [slideAt_self, slideAt_of_ne x hnm]
  by_cases hnm : next a = m
  · subst hnm
    convert convex_setOf_lineMap_mem (convex_setOf_segment_inter_nonempty (x a) hK) (x (next a))
      p using 1
    ext τ; simp [slideAt_self, slideAt_of_ne x ham, segment_symm ℝ _ (x a)]
  · simp only [slideAt_of_ne x ham, slideAt_of_ne x hnm]
    by_cases h₀ : (segment ℝ (x a) (x (next a)) ∩ K).Nonempty
    · simp [h₀, convex_univ]
    · simp [h₀, convex_empty]

/-- Two segments from one point share only this point, unless the far end of one of them lies on
the other. -/
theorem eq_of_mem_segment_of_mem_segment {x u w z : P} (hu : u ∉ segment ℝ x w)
    (hw : w ∉ segment ℝ x u) (hzu : z ∈ segment ℝ x u) (hzw : z ∈ segment ℝ x w) : z = x := by
  rw [segment_eq_image'] at hzu hzw hu hw
  obtain ⟨s, hs, rfl⟩ := hzu
  obtain ⟨t, ht, hst⟩ := hzw
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp
  exfalso
  have h : t • (w - x) = s • (u - x) := add_left_cancel hst
  rcases le_total t s with hle | hle
  · refine hu ⟨t / s, ⟨div_nonneg ht.1 hs0.le, (div_le_one hs0).2 hle⟩, ?_⟩
    simp only
    rw [div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul,
      add_sub_cancel]
  · have ht0 : 0 < t := hs0.trans_le hle
    refine hw ⟨s / t, ⟨div_nonneg hs.1 ht0.le, (div_le_one ht0).2 hle⟩, ?_⟩
    simp only
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul,
      add_sub_cancel]

/-- An incidence during a slide is an incidence of a vertex with an edge or a common point of
three edges of which the last two do not move. -/
theorem exists_vertexOnEdge_or_triplePoint {next : ι → ι} (hnext : Function.Injective next)
    (hne : ∀ a, next a ≠ a) (hne₂ : ∀ a, next (next a) ≠ a) {x : ι → P} (m : ι) (p : P) (τ : ℝ)
    (h : ¬ IncidenceFree next (slideAt x m p τ)) :
    (∃ c e, VertexOnEdge next (slideAt x m p τ) c e) ∨
      ∃ a b c, b ≠ m ∧ next b ≠ m ∧ c ≠ m ∧ next c ≠ m ∧
        TriplePoint next (slideAt x m p τ) a b c := by
  by_cases hV : ∃ c e, VertexOnEdge next (slideAt x m p τ) c e
  · exact Or.inl hV
  have hT : ∃ a b c, TriplePoint next (slideAt x m p τ) a b c := by
    by_contra h'
    exact h ⟨fun c e hce => hV ⟨c, e, hce⟩, fun a b c habc => h' ⟨a, b, c, habc⟩⟩
  obtain ⟨a, b, c, habc⟩ := hT
  -- no two of the three edges move
  have key : ∀ {a b c : ι}, TriplePoint next (slideAt x m p τ) a b c → a = m → next b = m →
      False := by
    rintro a b c ⟨-, hac, hbc, z, hza, hzb, hzc⟩ rfl hbm
    set y := slideAt x a p τ with hy
    have hz : z = y a := by
      rw [hbm, segment_symm] at hzb
      refine eq_of_mem_segment_of_mem_segment ?_ ?_ hza hzb
      · intro hu
        refine hV ⟨next a, b, ?_, ?_, by rwa [hbm, segment_symm]⟩
        · rintro h; exact hne₂ a (by rw [h, hbm])
        · rw [hbm]; exact hne a
      · intro hw
        refine hV ⟨b, a, ?_, ?_, hw⟩
        · rintro rfl; exact hne b hbm
        · rintro rfl; exact hne₂ a hbm
    subst hz
    refine hV ⟨a, c, hac, ?_, hzc⟩
    intro h
    exact hbc (hnext (hbm.trans h))
  have moving : ∀ {a b c : ι}, TriplePoint next (slideAt x m p τ) a b c →
      (a = m ∨ next a = m) → b ≠ m ∧ next b ≠ m := by
    intro a b c h' ha
    rcases ha with ha | ha
    · exact ⟨fun hb => h'.1 (ha.trans hb.symm), fun hb => key h' ha hb⟩
    · exact ⟨fun hb => key h'.swap₁₂ hb ha, fun hb => h'.1 (hnext (ha.trans hb.symm))⟩
  refine Or.inr ?_
  by_cases hb : b = m ∨ next b = m
  · obtain ⟨h₁, h₂⟩ := moving habc.swap₁₂ hb
    obtain ⟨h₃, h₄⟩ := moving habc.rotate hb
    exact ⟨b, a, c, h₁, h₂, h₃, h₄, habc.swap₁₂⟩
  by_cases hc : c = m ∨ next c = m
  · obtain ⟨h₁, h₂⟩ := moving habc.rotate.rotate hc
    exact ⟨c, a, b, h₁, h₂, fun e => hb (Or.inl e), fun e => hb (Or.inr e), habc.rotate.rotate⟩
  exact ⟨a, b, c, fun e => hb (Or.inl e), fun e => hb (Or.inr e), fun e => hc (Or.inl e),
    fun e => hc (Or.inr e), habc⟩

/-- **A slide with finitely many incidences has few.**  If a finite set of times of a slide
consists of incidence times and contains all of them, it has at most `n ^ 2 + n ^ 3` elements,
`n` being the number of vertices. -/
theorem card_events_le [Fintype ι] {next : ι → ι} (hnext : Function.Injective next)
    (hne : ∀ a, next a ≠ a) (hne₂ : ∀ a, next (next a) ≠ a) {x : ι → P} {m : ι} {p : P}
    {T : Finset ℝ}
    (hfree : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T → IncidenceFree next (slideAt x m p τ))
    (hT : ∀ τ ∈ T, τ ∈ Icc (0 : ℝ) 1 ∧ ¬ IncidenceFree next (slideAt x m p τ)) :
    T.card ≤ Fintype.card ι ^ 2 + Fintype.card ι ^ 3 := by
  classical
  let SV : ι × ι → Finset ℝ := fun ce =>
    T.filter fun τ => VertexOnEdge next (slideAt x m p τ) ce.1 ce.2
  let ST : ι × ι × ι → Finset ℝ := fun abc => T.filter fun τ =>
    (abc.2.1 ≠ m ∧ next abc.2.1 ≠ m ∧ abc.2.2 ≠ m ∧ next abc.2.2 ≠ m) ∧
      TriplePoint next (slideAt x m p τ) abc.1 abc.2.1 abc.2.2
  have hone : ∀ {K : Set ℝ}, Convex ℝ K → (∀ τ ∈ K, τ ∈ Icc (0 : ℝ) 1 → τ ∈ T) →
      ∀ s ∈ T, s ∈ K → ∀ t ∈ T, t ∈ K → s = t := fun {K} hK hsub s hs hsK t ht htK =>
    subsingleton_of_convex_of_finite (hK.inter (convex_Icc (0 : ℝ) 1))
      (T.finite_toSet.subset fun u hu => hsub u hu.1 hu.2) ⟨hsK, (hT s hs).1⟩
      ⟨htK, (hT t ht).1⟩
  have hV : ∀ ce, (SV ce).card ≤ 1 := fun ce => Finset.card_le_one.2 fun s hs t ht =>
    hone (convex_setOf_vertexOnEdge next x m p ce.1 ce.2)
      (fun τ hτ h01 => by_contra fun h => (hfree τ h01 h).1 _ _ hτ) s
      (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2 t
      (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
  have hTr : ∀ abc, (ST abc).card ≤ 1 := fun abc => Finset.card_le_one.2 fun s hs t ht => by
    obtain ⟨hsT, ⟨hb, hb', hc, hc'⟩, hs'⟩ := Finset.mem_filter.1 hs
    obtain ⟨htT, -, ht'⟩ := Finset.mem_filter.1 ht
    exact hone (convex_setOf_triplePoint next x m p hb hb' hc hc')
      (fun τ hτ h01 => by_contra fun h => (hfree τ h01 h).2 _ _ _ hτ) s hsT hs' t htT ht'
  have hsub : T ⊆ Finset.univ.biUnion SV ∪ Finset.univ.biUnion ST := fun τ hτ => by
    rcases exists_vertexOnEdge_or_triplePoint hnext hne hne₂ m p τ (hT τ hτ).2 with
      ⟨c, e, hce⟩ | ⟨a, b, c, hb, hb', hc, hc', habc⟩
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨(c, e), Finset.mem_univ _, Finset.mem_filter.2 ⟨hτ, hce⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, b, c), Finset.mem_univ _,
        Finset.mem_filter.2 ⟨hτ, ⟨hb, hb', hc, hc'⟩, habc⟩⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine (Finset.card_biUnion_le_card_mul _ _ 1 fun ce _ => hV ce).trans ?_
    simp [Fintype.card_prod, sq]
  · refine (Finset.card_biUnion_le_card_mul _ _ 1 fun abc _ => hTr abc).trans ?_
    simp [Fintype.card_prod, pow_succ, mul_assoc]

/-- **A slide in space has few single events.**  If the shadow of a slide through embedded
polygons is free of incidences outside a finite set of times and has a single event at each time
of the set, the set has at most `n ^ 2 + n ^ 3` elements. -/
theorem card_singleEvents_le [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : E →L[ℝ] P) {next : ι → ι} (hnext : Function.Injective next) {v : ι → E}
    (hv : IsEmbedded next v) {m : ι} {p : E} {T : Finset ℝ}
    (hfree : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T → IncidenceFree next fun a => π (slideAt v m p τ a))
    (hev : ∀ τ ∈ T, τ ∈ Ioo (0 : ℝ) 1 ∧ SingleEvent next fun a => π (slideAt v m p τ a)) :
    T.card ≤ Fintype.card ι ^ 2 + Fintype.card ι ^ 3 := by
  have hπ : ∀ τ, (fun a => π (slideAt v m p τ a)) = slideAt (fun a => π (v a)) m (π p) τ :=
    fun τ => by
      funext a
      rcases eq_or_ne a m with rfl | ha
      · simp [slideAt_self]
      · simp [slideAt_of_ne _ ha]
  simp only [hπ] at hfree hev
  refine card_events_le hnext hv.next_ne hv.next_next_ne hfree fun τ hτ =>
    ⟨Ioo_subset_Icc_self (hev τ hτ).1, fun hf => ?_⟩
  rcases (hev τ hτ).2 with ⟨c, e, h, -⟩ | ⟨-, a, b, d, h, -⟩
  · exact hf.1 c e h
  · exact hf.2 a b d h

end LowDimensionalTopology
