import Canon.Other.Proofs.Complexity.TriangulationEncoding
import Canon.Other.Proofs.Lemmas.Manifold.ListedTetrahedra.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.List.Nodup

/-!
# A triangulation from listed tetrahedra

A map from the weights on the vertices of listed tetrahedra to a Hausdorff space which is
continuous on each of them and a bijection from their union gives a triangulation, and the faces
of the lists, renumbered on the vertices that occur, list it.

## Main results

* `Canon.exists_triangulation_compactFaceList`.
-/

open Set

namespace Canon

open PLDisc (IsWeight)

/-- The used numbers increase. -/
theorem pairwise_usedNumbers (K : ℕ) (ts : List (List ℕ)) :
    (usedNumbers K ts).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- The used numbers are those below the bound which occur in a list. -/
theorem mem_usedNumbers {K : ℕ} {ts : List (List ℕ)} {v : ℕ} :
    v ∈ usedNumbers K ts ↔ v < K ∧ ∃ t ∈ ts, v ∈ t := by
  simp [usedNumbers]

/-- Two increasing lists with the same members are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} [Preorder α] [DecidableEq α] {l l' : List α}
    (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·)) (hm : ∀ v, v ∈ l ↔ v ∈ l') : l = l' :=
  ((List.perm_ext_iff_of_nodup (h.imp ne_of_lt) (h'.imp ne_of_lt)).2 hm).eq_of_pairwise
    (fun _ _ _ _ hab hba => absurd hba (lt_asymm hab)) h h'

/-- Along an ordered list the position increases. -/
theorem idxOf_lt_idxOf {α : Type*} [BEq α] [LawfulBEq α] {r : α → α → Prop} {l : List α}
    (h : l.Pairwise r) {u v : α} (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) (huv : ¬r v u) :
    l.idxOf u < l.idxOf v := by
  refine lt_of_not_ge fun hle => ?_
  have hu' := List.idxOf_lt_length_iff.2 hu
  have hv' := List.idxOf_lt_length_iff.2 hv
  rcases hle.lt_or_eq with h' | h'
  · have := List.pairwise_iff_getElem.1 h _ _ hv' hu' h'
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    exact huv this
  · exact hne ((List.idxOf_inj hu).1 h'.symm)

/-- A triangulation listed by the faces of tetrahedra given by increasing lists of numbers. -/
theorem exists_triangulation_compactFaceList {M : Type*} [TopologicalSpace M] [T2Space M]
    {K : ℕ} {ts : List (List ℕ)} (hts : ∀ t ∈ ts, t.Pairwise (· < ·))
    (hK : ∀ t ∈ ts, ∀ v ∈ t, v < K) (h4 : ∀ t ∈ ts, t.length = 4) (F : (ℕ → ℝ) → M)
    (hcont : ∀ t ∈ ts, ContinuousOn F {w | IsWeight t.toFinset w})
    (hinj : ∀ t ∈ ts, ∀ t' ∈ ts, ∀ w w', IsWeight t.toFinset w → IsWeight t'.toFinset w' →
      F w = F w' → w = w')
    (hsurj : ∀ x, ∃ t ∈ ts, ∃ w, IsWeight t.toFinset w ∧ F w = x) :
    ∃ T : Triangulation M, T.IsListedBy (compactFaceList K ts) ∧ T.numTetrahedra ≤ ts.length := by
  classical
  let U := usedNumbers K ts
  have hU : U.Pairwise (· < ·) := pairwise_usedNumbers K ts
  have hmemU : ∀ t ∈ ts, ∀ v ∈ t, v ∈ U := fun t ht v hv =>
    mem_usedNumbers.2 ⟨hK t ht v hv, t, ht, hv⟩
  have hnd : U.Nodup := hU.imp ne_of_lt
  let ι : Fin U.length → ℕ := fun i => U.get i
  have hι : Function.Injective ι := fun i j h => hnd.get_inj_iff.1 h
  have hidx : ∀ i, U.idxOf (ι i) = i.val := fun i => by
    simp only [ι, List.get_eq_getElem]
    exact hnd.idxOf_getElem _ _
  -- the complex
  let faces : Set (Finset (Fin U.length)) := {s | s.Nonempty ∧ ∃ t ∈ ts, ∀ i ∈ s, ι i ∈ t}
  let C : AbstractSimplicialComplex (Fin U.length) :=
    { faces := faces
      isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun r hrs hr => ⟨hr, by
        obtain ⟨t, ht, h⟩ := hs.2
        exact ⟨t, ht, fun i hi => h i (hrs hi)⟩⟩⟩
      singleton_mem := fun i => ⟨Finset.singleton_nonempty i, by
        obtain ⟨-, t, ht, hi⟩ := mem_usedNumbers.1 (U.get_mem i)
        exact ⟨t, ht, fun j hj => Finset.mem_singleton.1 hj ▸ hi⟩⟩ }
  -- weights on the numbers
  let ext : (Fin U.length → ℝ) → ℕ → ℝ := fun x v =>
    if h : v ∈ U then x ⟨U.idxOf v, List.idxOf_lt_length_iff.2 h⟩ else 0
  have hext : Continuous ext := continuous_pi fun v => by
    by_cases h : v ∈ U <;> simp only [ext, h, dif_pos, dif_neg, not_false_eq_true] <;> fun_prop
  have hexti : ∀ x i, ext x (ι i) = x i := fun x i => by
    simp only [ext, dif_pos (show ι i ∈ U from U.get_mem i), hidx]
  have hweight : ∀ {s : Finset (Fin U.length)} {t}, t ∈ ts → (∀ i ∈ s, ι i ∈ t) →
      ∀ {x}, x ∈ closedSimplex s → IsWeight t.toFinset (ext x) := by
    rintro s t ht hst x ⟨⟨h0, h1⟩, hz⟩
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · by_cases h : v ∈ U
      · simp only [ext, dif_pos h]; exact h0 _
      · simp only [ext, dif_neg h]; exact le_rfl
    · by_cases h : v ∈ U
      · simp only [ext, dif_pos h]
        refine hz _ fun hi => hv (List.mem_toFinset.2 ?_)
        have := hst _ hi
        simpa [ι, List.getElem_idxOf] using this
      · simp only [ext, dif_neg h]
    · rw [← h1, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => ι i ∈ t))
        fun i _ hi => hz i fun his => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hst i his⟩)]
      refine (Finset.sum_bij (fun i _ => ι i) (fun i hi => ?_) (fun i _ j _ h => hι h)
        (fun v hv => ?_) fun i _ => (hexti x i).symm).symm
      · exact List.mem_toFinset.2 (Finset.mem_filter.1 hi).2
      · have hv' := List.mem_toFinset.1 hv
        have hvU := hmemU t ht v hv'
        refine ⟨⟨U.idxOf v, List.idxOf_lt_length_iff.2 hvU⟩, ?_, ?_⟩ <;>
          simp [ι, List.getElem_idxOf, hv']
  -- points of the tetrahedra lie in the realisation
  have hback : ∀ {t}, t ∈ ts → ∀ {w}, IsWeight t.toFinset w →
      ∃ x ∈ geometricRealization C, ext x = w := by
    intro t ht w hw
    refine ⟨fun i => w (ι i), mem_iUnion₂.2 ⟨Finset.univ.filter fun i => ι i ∈ t, ⟨?_, t, ht,
      fun i hi => (Finset.mem_filter.1 hi).2⟩, ⟨⟨fun i => hw.nonneg _, ?_⟩, fun i hi => ?_⟩⟩, ?_⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil t fun h => by simpa [h] using h4 t ht
      exact ⟨⟨U.idxOf v, List.idxOf_lt_length_iff.2 (hmemU t ht v hv)⟩, by
        simp [ι, List.getElem_idxOf, hv]⟩
    · rw [← hw.sum_eq, ← Finset.sum_subset (s₁ := Finset.univ.filter fun i => ι i ∈ t)
        (Finset.subset_univ _) fun i _ hi => hw.eq_zero _ fun h => hi (by simpa using h)]
      refine Finset.sum_bij (fun i _ => ι i) (fun i hi => ?_) (fun i _ j _ h => hι h)
        (fun v hv => ?_) fun i _ => rfl
      · exact List.mem_toFinset.2 (Finset.mem_filter.1 hi).2
      · have hv' := List.mem_toFinset.1 hv
        refine ⟨⟨U.idxOf v, List.idxOf_lt_length_iff.2 (hmemU t ht v hv')⟩, ?_, ?_⟩ <;>
          simp [ι, List.getElem_idxOf, hv']
    · exact hw.eq_zero _ fun h => hi (by simpa using h)
    · funext v
      by_cases h : v ∈ U
      · simp [ext, h, ι, List.getElem_idxOf]
      · simp only [ext, dif_neg h]
        exact (hw.eq_zero v fun hv => h (hmemU t ht v (List.mem_toFinset.1 hv))).symm
  -- the map on the realisation
  let G : geometricRealization C → M := fun x => F (ext x.1)
  have hloc : ∀ x ∈ geometricRealization C,
      ∃ t ∈ ts, IsWeight t.toFinset (ext x) := fun x hx => by
    obtain ⟨s, ⟨-, t, ht, hst⟩, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨t, ht, hweight ht hst hx⟩
  have hfin : C.faces.Finite := Set.toFinite _
  have hclosed : ∀ s : Finset (Fin U.length), IsClosed (closedSimplex s) := fun s => by
    have : closedSimplex s = stdSimplex ℝ (Fin U.length) ∩ {x | ∀ v ∉ s, x v = 0} := rfl
    rw [this]
    refine (isCompact_stdSimplex ℝ _).isClosed.inter ?_
    simp only [ofPred_forall]
    exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const
  have hG : Continuous G := by
    suffices h : ContinuousOn (fun x => F (ext x)) (geometricRealization C) from h.domRestrict
    rw [geometricRealization, biUnion_eq_iUnion]
    have : Finite C.faces := hfin.to_subtype
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun s => hclosed s.1) ?_
    rintro ⟨s, hs, t, ht, hst⟩
    exact (hcont t ht).comp hext.continuousOn fun x hx => hweight ht hst hx
  have : CompactSpace (geometricRealization C) :=
    isCompact_iff_compactSpace.1 (hfin.isCompact_biUnion fun s _ =>
      IsCompact.of_isClosed_subset (isCompact_stdSimplex ℝ _) (hclosed s) fun x hx => hx.1)
  have hbij : Function.Bijective G := by
    refine ⟨fun x y h => ?_, fun p => ?_⟩
    · obtain ⟨t, ht, hw⟩ := hloc x.1 x.2
      obtain ⟨t', ht', hw'⟩ := hloc y.1 y.2
      have := hinj t ht t' ht' _ _ hw hw' h
      exact Subtype.ext (funext fun i => by rw [← hexti x.1 i, ← hexti y.1 i, this])
    · obtain ⟨t, ht, w, hw, rfl⟩ := hsurj p
      obtain ⟨x, hx, rfl⟩ := hback ht hw
      exact ⟨⟨x, hx⟩, rfl⟩
  let T : Triangulation M :=
    ⟨U.length, C, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG⟩
  refine ⟨T, ⟨rfl, fun l => ⟨fun hl => ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨hl', hne⟩ := List.mem_filter.1 hl'
    obtain ⟨t, ht, hsub⟩ := List.mem_flatMap.1 hl'
    have hsub' := List.mem_sublists.1 hsub
    let s : Finset (Fin U.length) := Finset.univ.filter fun i => ι i ∈ l'
    have hU' : ∀ v ∈ l', v ∈ U := fun v hv => hmemU t ht v (hsub'.subset hv)
    refine ⟨s, ⟨?_, t, ht, fun i hi => hsub'.subset (Finset.mem_filter.1 hi).2⟩, ?_⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil l' (by simpa using hne)
      exact ⟨⟨U.idxOf v, List.idxOf_lt_length_iff.2 (hU' v hv)⟩, by
        simp [s, ι, List.getElem_idxOf, hv]⟩
    · refine eq_of_pairwise_lt_of_mem_iff ?_ ?_ fun k => ?_
      · exact List.pairwise_map.2 (Finset.sortedLT_sort s).pairwise
      · exact List.pairwise_map.2 (((hts t ht).sublist hsub').imp_of_mem fun hu hv huv =>
          idxOf_lt_idxOf hU (hU' _ hu) (hU' _ hv) huv.ne (lt_asymm huv))
      · simp only [List.mem_map, Finset.mem_sort, s, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨ι i, hi, hidx i⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨⟨U.idxOf v, List.idxOf_lt_length_iff.2 (hU' v hv)⟩, by
            simp [ι, List.getElem_idxOf, hv], rfl⟩
  · rintro ⟨s, ⟨hs, t, ht, hst⟩, rfl⟩
    obtain ⟨l', hl'⟩ : ∃ l', l' = t.filter fun v => decide (∃ i ∈ s, ι i = v) := ⟨_, rfl⟩
    have hl'' : l'.Pairwise (· < ·) := hl' ▸ (hts t ht).filter _
    refine List.mem_map.2 ⟨l', List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, ht,
      List.mem_sublists.2 (hl' ▸ List.filter_sublist)⟩, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := hs
      have hi' : ι i ∈ l' := by
        rw [hl']
        exact List.mem_filter.2 ⟨hst i hi, decide_eq_true ⟨i, hi, rfl⟩⟩
      simpa using List.ne_nil_of_mem hi'
    · have hU' : ∀ v ∈ l', v ∈ U := fun v hv =>
        hmemU t ht v (List.mem_of_mem_filter (hl' ▸ hv))
      refine eq_of_pairwise_lt_of_mem_iff ?_ ?_ fun k => ?_
      · exact List.pairwise_map.2 (hl''.imp_of_mem fun hu hv huv =>
          idxOf_lt_idxOf hU (hU' _ hu) (hU' _ hv) huv.ne (lt_asymm huv))
      · exact List.pairwise_map.2 (Finset.sortedLT_sort s).pairwise
      · simp only [List.mem_map, Finset.mem_sort, hl', List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨-, i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, (hidx i).symm⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨ι i, ⟨hst i hi, i, hi, rfl⟩, hidx i⟩
  · let pick : List ℕ → Finset (Fin U.length) := fun t => Finset.univ.filter fun i => ι i ∈ t
    change (T.simplicesOfDim 3).card ≤ ts.length
    have hsub : T.simplicesOfDim 3 ⊆ ts.toFinset.image pick := fun s hs => by
      simp only [Triangulation.simplicesOfDim, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨⟨-, t, ht, hst⟩, hcard⟩ := hs
      refine Finset.mem_image.2 ⟨t, List.mem_toFinset.2 ht, (Finset.eq_of_subset_of_card_le
        (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hst i hi⟩) ?_).symm⟩
      rw [hcard]
      refine le_trans (Finset.card_le_card_of_injOn ι (fun i hi =>
        List.mem_toFinset.2 (Finset.mem_filter.1 hi).2) hι.injOn) ?_
      exact (List.toFinset_card_le t).trans (h4 t ht).le
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (List.toFinset_card_le ts))

end Canon
