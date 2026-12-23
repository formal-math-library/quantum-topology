/-
The closing maps respect the coproduct of chord diagrams.
-/
import Canon.Lemmas.StrandChord.Comul
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.ChordDiagram.CoproductLaws

/-!
# Closing and gluing respect the coproduct

A chord set on a line shared among circles splits into the pairs of a subset and its complement,
and so do the diagrams on strands; gluing strands and closing them to circles do not mix the
chords, so both maps commute with the coproducts.

## Main results

* `ChordDiagram.comul_ofLines`: the coproduct of the class of a chord set on a line.
* `StrandChord.ChordAlgebra.comul_glue`: gluing respects the coproduct.
* `StrandChord.ChordAlgebra.comul_closures`: closing to circles respects the coproduct.
-/

open scoped TensorProduct
open Finset

namespace ChordDiagram

variable {K : Type*} [LinearOrder K] {k : ℕ}

omit [LinearOrder K] in
/-- A part of a chord set is a chord set. -/
theorem IsChordSet.mono {U V : Finset (Sym2 K)} (hU : IsChordSet U) (h : V ⊆ U) : IsChordSet V :=
  ⟨fun c hc => hU.not_isDiag c (h hc),
    fun c hc c' hc' => hU.eq_of_mem c (h hc) c' (h hc')⟩

/-- The word of a part of a chord set is the word of the set with only the names of the part
kept, for a naming `e` of the chords without repetition. -/
theorem linesLetters_map_filter {U V : Finset (Sym2 K)} (hU : IsChordSet U) (hV : V ⊆ U)
    (circ : K → Fin k) {e : Sym2 K → ℕ} (he : Set.InjOn e (U : Set (Sym2 K))) (i : Fin k) :
    ((linesLetters circ U i).map fun L => (L.image e).sup id).filter (· ∈ V.image e)
      = (linesLetters circ V i).map fun L => (L.image e).sup id := by
  unfold linesLetters
  set P := ((chordPoints U).filter fun z => circ z = i).sort (· ≤ ·) with hP
  have hmem : ∀ z ∈ P, z ∈ chordPoints U := fun z hz =>
    (mem_filter.mp ((mem_sort _).mp hz)).1
  have hname : ∀ z ∈ P, (((chordsAt U z).image e).sup id ∈ V.image e ↔ z ∈ chordPoints V) := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_chordPoints.mp (hmem z hz)
    rw [hU.chordsAt_eq hc hzc, image_singleton, sup_singleton]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c', hc', hcc'⟩ := mem_image.mp h
      exact mem_chordPoints.mpr ⟨c', hc', (he (hV hc') hc hcc') ▸ hzc⟩
    · obtain ⟨c', hc', hzc'⟩ := mem_chordPoints.mp h
      exact mem_image.mpr ⟨c, hU.eq_of_mem c hc c' (hV hc') z hzc hzc' ▸ hc', rfl⟩
  have hsort : P.filter (· ∈ chordPoints V)
      = ((chordPoints V).filter fun z => circ z = i).sort (· ≤ ·) := by
    refine (sort_eq_of_pairwise_lt (List.Pairwise.filter _ ?_) fun z => ?_).symm
    · exact (Finset.sortedLT_sort _).pairwise
    · rw [List.mem_filter, decide_eq_true_eq, mem_sort, mem_filter, mem_filter]
      refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
      obtain ⟨c, hc, hzc⟩ := mem_chordPoints.mp h.1
      exact mem_chordPoints.mpr ⟨c, hV hc, hzc⟩
  rw [List.map_map, List.map_map, List.filter_map, ← hsort]
  rw [List.filter_congr (p := (fun x => decide (x ∈ V.image e)) ∘ _)
    (q := fun z => decide (z ∈ chordPoints V))
    fun z hz => by simp only [Function.comp_apply, decide_eq_decide]; exact hname z hz]
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨hzP, hzV⟩ := List.mem_filter.mp hz
  obtain ⟨c, hc, hzc⟩ := mem_chordPoints.mp (of_decide_eq_true hzV)
  simp only [Function.comp_apply]
  rw [hU.chordsAt_eq (hV hc) hzc, (hU.mono hV).chordsAt_eq hc hzc]

/-- **The coproduct of a chord set on a line shared among circles**: the sum over its parts of
the tensors of the part and the rest. -/
theorem comul_ofLines (R : Type*) [CommRing R] (circ : K → Fin k) {U : Finset (Sym2 K)}
    (hU : IsChordSet U) :
    comul R k (Space.ofLines R circ U) = ∑ V ∈ U.powerset,
      Space.ofLines R circ V ⊗ₜ[R] Space.ofLines R circ (U \ V) := by
  classical
  set e : Sym2 K → ℕ := U.toList.idxOf with he
  have hinj : Set.InjOn e (U : Set (Sym2 K)) := fun x hx y _ h =>
    (List.idxOf_inj (mem_toList.mpr hx)).1 h
  set a : Finset (Sym2 K) → ℕ := fun L => (L.image e).sup id with ha
  have hsingle : ∀ V ⊆ U, ∀ s ∈ lineLetters V, ∃ c ∈ V, s = {c} := by
    intro V hV s hs
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c, hc, hzc⟩ := mem_chordPoints.mp ((mem_sort _).mp hz)
    exact ⟨c, hc, (hU.mono hV).chordsAt_eq hc hzc⟩
  have hinja : ∀ V ⊆ U, ∀ s ∈ lineLetters V, ∀ t ∈ lineLetters V, a s = a t → s = t := by
    intro V hV s hs t ht h
    obtain ⟨c, hc, rfl⟩ := hsingle V hV s hs
    obtain ⟨d, hd, rfl⟩ := hsingle V hV t ht
    simp only [ha, image_singleton, sup_singleton, id_eq] at h
    rw [hinj (hV hc) (hV hd) h]
  have hcode := hU.isCode_linesLetters_map circ a (hinja U subset_rfl)
  set w : Fin k → List ℕ := fun i => (linesLetters circ U i).map a with hw
  have hrestrict : ∀ V ⊆ U, Space.ofLines R circ V = Space.ofWords R (restrict w (V.image e)) := by
    intro V hV
    rw [Space.ofLines_eq_ofWords_map R circ V a (hinja V hV)]
    congr 1
    funext i
    exact (linesLetters_map_filter hU hV circ hinj i).symm
  have hletters : (flat w).toFinset = U.image e := by
    ext x
    rw [List.mem_toFinset, mem_flat, mem_image]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hi
      obtain ⟨c, hc, rfl⟩ := hsingle U subset_rfl L (mem_lineLetters_of_mem_linesLetters hL)
      exact ⟨c, hc, by simp [ha]⟩
    · rintro ⟨c, hc, rfl⟩
      induction c using Sym2.ind with
      | _ p q =>
        refine ⟨circ p, List.mem_map.mpr ⟨{s(p, q)}, List.mem_map.mpr ⟨p, ?_, ?_⟩, by simp [ha]⟩⟩
        · rw [mem_sort, mem_filter]
          exact ⟨mem_chordPoints.mpr ⟨_, hc, Sym2.mem_mk_left p q⟩, rfl⟩
        · exact hU.chordsAt_eq hc (Sym2.mem_mk_left p q)
  rw [Space.ofLines_eq_ofWords_map R circ U a (hinja U subset_rfl), comul_ofWords R hcode,
    comulWords, hletters, Finset.powerset_image, Finset.sum_image]
  · refine sum_congr rfl fun V hV => ?_
    have hV' := mem_powerset.mp hV
    rw [hrestrict V hV', hrestrict (U \ V) sdiff_subset, image_sdiff_of_injOn hinj hV']
  · intro V hV V' hV' h
    have h' : e '' (V : Set (Sym2 K)) = e '' (V' : Set (Sym2 K)) := by
      rw [← coe_image, ← coe_image]
      exact congrArg _ h
    exact coe_injective ((hinj.image_eq_image_iff (coe_subset.mpr (mem_powerset.mp hV))
      (coe_subset.mpr (mem_powerset.mp hV'))).mp h')

end ChordDiagram

namespace StrandChord

open ChordDiagram Diagram

attribute [local instance] decidableEqPlace

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (R : Type*) [CommRing R] {k : ℕ}

/-- A part of a valid set of chords is valid. -/
theorem Raw.IsValid.mono {S T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (h : S ⊆ T) :
    Raw.IsValid S :=
  ⟨fun c hc => hT.1 c (h hc), fun c hc c' hc' => hT.2 c (h hc) c' (h hc')⟩

namespace ChordAlgebra

/-- **Closing to circles respects the coproduct.** -/
theorem comul_closures (comp : ι → Fin k) (o : Fin k → List ι) (x : ChordAlgebra R ι) :
    ChordDiagram.comul R k (closures R comp o x)
      = TensorProduct.map (closures R comp o) (closures R comp o) (comul R ι x) := by
  by_cases ho : ∀ s, s ∈ o (comp s)
  · have h : ChordDiagram.comul R k ∘ₗ closures R comp o
        = TensorProduct.map (closures R comp o) (closures R comp o) ∘ₗ comul R ι := by
      refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, closures_of R ho, comul_of, map_sum,
        closuresClass, comul_ofLines R _ (isChordSet_image_walksKey ho D.isValid_chords),
        Finset.powerset_image, Finset.sum_image]
      · refine sum_congr rfl fun C hC => ?_
        have hC' := mem_powerset.mp hC
        rw [TensorProduct.map_tmul, closures_of R ho, closures_of R ho,
          closuresClass_ofRaw R ho (D.isValid_chords.mono hC'),
          closuresClass_ofRaw R ho (D.isValid_chords.mono sdiff_subset),
          image_sdiff _ _ (Sym2.map.injective (walksKey_injective ho))]
      · exact fun V _ V' _ h => image_injective (Sym2.map.injective (walksKey_injective ho)) h
    exact LinearMap.congr_fun h x
  · unfold closures
    rw [dif_neg ho, LinearMap.zero_apply, map_zero, TensorProduct.map_zero_left,
      LinearMap.zero_apply]

/-- **Gluing strands respects the coproduct.** -/
theorem comul_glue (p : ι → κ × ℕ) (r : ι → Bool) (x : ChordAlgebra R ι) :
    comul R κ (glue R p r x) = TensorProduct.map (glue R p r) (glue R p r) (comul R ι x) := by
  by_cases hp : Function.Injective p
  · have h : comul R κ ∘ₗ glue R p r = TensorProduct.map (glue R p r) (glue R p r) ∘ₗ comul R ι := by
      refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
      set g := gluePt p r (2 * D.degree) with hg
      have hinj : Set.InjOn g (Raw.points D.chords : Set (ι × ℕ)) := fun x hx y hy h =>
        gluePt_injOn hp r (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy) h
      have hmap : Set.InjOn (Sym2.map g) (D.chords : Set (Sym2 (ι × ℕ))) := Raw.map_injOn hinj
      have hpiece : ∀ C ⊆ D.chords, glue R p r (of R ι (ofRaw C))
          = ((-1 : ℤ) ^ ((Raw.points C).filter fun z => r z.1 = true).card)
              • of R κ (ofRaw (C.image (Sym2.map g))) := by
        intro C hC
        have hC' := D.isValid_chords.mono hC
        have hlt : ∀ z ∈ Raw.points C, z.2 < 2 * D.degree := fun z hz => by
          obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
          exact D.snd_lt_two_mul_degree (Raw.mem_points.mpr ⟨c, hC hc, hzc⟩)
        have hglue : (ofRaw C).glue p r = ofRaw (C.image (Sym2.map g)) := by
          refine glue_ofRaw hC' hp r (fun z _ => rfl) ?_ ?_
          · intro z hz z' hz' hs hlt'
            exact (gluePt_lt_iff hp r (hlt z hz) (hlt z' hz') hs).mpr (Or.inl hlt')
          · intro z hz z' hz' hs hlt'
            by_cases hr : r z.1 = true
            · rw [if_pos hr]
              refine (gluePt_lt_iff hp r (hlt z' hz') (hlt z hz) (by rw [hs])).mpr
                (Or.inr ⟨hs.symm, ?_⟩)
              rw [if_pos (hs ▸ hr)]
              exact hlt'
            · rw [if_neg hr]
              refine (gluePt_lt_iff hp r (hlt z hz) (hlt z' hz') (by rw [hs])).mpr
                (Or.inr ⟨hs, ?_⟩)
              rw [if_neg hr]
              exact hlt'
        rw [glue_of R hp, glueSign_ofRaw hC' r, hglue]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, glue_of R hp, map_zsmul, Diagram.glue,
        comul_of_ofRaw R (D.isValid_chords.image hinj), comul_of, map_sum, Finset.powerset_image,
        Finset.sum_image, smul_sum]
      · refine sum_congr rfl fun C hC => ?_
        have hC' := mem_powerset.mp hC
        have hdisj : Disjoint (Raw.points C) (Raw.points (D.chords \ C)) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
          obtain ⟨c', hc', hzc'⟩ := Raw.mem_points.mp hz'
          obtain ⟨hc'D, hc'C⟩ := mem_sdiff.mp hc'
          exact hc'C (D.isValid_chords.eq_of_mem (hC' hc) hc'D hzc hzc' ▸ hc)
        have hsign : D.glueSign r
            = (-1 : ℤ) ^ ((Raw.points C).filter fun z => r z.1 = true).card
              * (-1 : ℤ) ^ ((Raw.points (D.chords \ C)).filter fun z => r z.1 = true).card := by
          rw [← pow_add, ← card_union_of_disjoint (disjoint_filter_filter hdisj), ← filter_union,
            ← Raw.points_union, union_sdiff_of_subset hC']
          rfl
        rw [TensorProduct.map_tmul, hpiece C hC', hpiece _ sdiff_subset,
          image_sdiff_of_injOn hmap hC', hsign]
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
      · intro V hV V' hV' h
        have h' : Sym2.map g '' (V : Set (Sym2 (ι × ℕ))) = Sym2.map g '' (V' : Set _) := by
          rw [← coe_image, ← coe_image]
          exact congrArg _ h
        exact coe_injective ((hmap.image_eq_image_iff (coe_subset.mpr (mem_powerset.mp hV))
          (coe_subset.mpr (mem_powerset.mp hV'))).mp h')
    exact LinearMap.congr_fun h x
  · unfold glue
    rw [dif_neg hp, LinearMap.zero_apply, map_zero, TensorProduct.map_zero_left,
      LinearMap.zero_apply]

end ChordAlgebra

end StrandChord
