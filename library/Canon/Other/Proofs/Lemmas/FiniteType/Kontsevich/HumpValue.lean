import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueSweep
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.CrossRatioIntegrals
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpConvergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpMorse
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnframedSeries
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The Kontsevich integral of the hump is the associator on a zigzag

Between the levels `1` and `5/4` the hump is four strands joined as a loop; the sweep relation
turns their connection into the KZ connection of three strands in the cross ratio, which runs from
`0` to `1`. So the integral is the KZ series glued along the zigzag.

## Main statements

* `Canon.Kontsevich.isKontsevichIntegral_hump`: this value.
-/

noncomputable section

open Set MeasureTheory

namespace Canon.Kontsevich

open FiniteType FiniteType.StrandLoop HorizontalChordAlgebra LevelSplit

variable {m : ℕ}

/-- The sign of each strand of the band: `1` where the hump rises. -/
def strandSign : Fin 4 → ℤ := ![1, -1, 1, -1]

/-- The signs of the ends of the outer loop are opposite to those of the strands. -/
lemma endSign_outerLoop (s : Fin 4) : outerLoop.endSign s = -strandSign s := by
  fin_cases s <;> rfl

/-- A band chord carries the signs of its strands and the rate of the chord. -/
lemma bandTerm_eq_sign_mul {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (c : Fin 4 × Fin 4) :
    bandTerm t c.1 c.2 = ((strandSign c.1 * strandSign c.2 : ℤ) : ℂ) *
      chordRate humpFamily ((0, bandPoint t c.1), (0, bandPoint t c.2)) := by
  have h : ∀ i, downSign humpFamily (0, bandPoint t i) = (strandSign i : ℂ) := fun i => by
    rw [downSign_bandPoint ht]; fin_cases i <;> simp [strandSign]
  rw [bandTerm, h, h, Int.cast_mul]

/-- Points on different strands of the band are ordered like the strands. -/
lemma bandPoint_lt_of_lt {x y : ℝ} (hx : x ∈ Ioo 1 (5 / 4 : ℝ)) (hy : y ∈ Ioo 1 (5 / 4 : ℝ))
    {i j : Fin 4} (hij : i < j) : bandPoint x i < bandPoint y j := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [(bandRank_lt_iff hy hx h i j).1]; revert i j; decide
  · exact bandPoint_strictMono hx hij
  · rw [(bandRank_lt_iff hx hy h j i).2]; revert i j; decide

/-- The four places of the hump read as the loop through four strands. -/
lemma lof_ofDiagram_pairingDiagram {t : Fin m → ℝ} (ht : t ∈ bandSimplex m)
    {c : Fin m → Fin 4 × Fin 4} (hc : ∀ j, c j ∈ bandPairs) :
    (∏ j, strandSign (c j).1 * strandSign (c j).2) •
      DirectSum.lof ℂ ℕ (fun k => ChordSpace ℂ Skeleton.circle k) m
        (ChordSpace.ofDiagram ℂ (pairingDiagram (bandPairing t c))) =
      outerLoop.glue (List.ofFn fun j => chord (R := ℂ) (c j).1 (c j).2).prod := by
  set u : List (Fin m × (Fin 4 × Fin 4)) := List.ofFn fun j => (j, c j) with hu
  have hsnd : u.map Prod.snd = List.ofFn c := by simp [hu, List.map_ofFn, Function.comp_def]
  have hfst : u.map Prod.fst = List.finRange m := by
    simp [hu, Function.comp_def, List.ofFn_eq_map]
  have hglue : outerLoop.glue (List.ofFn fun j => chord (R := ℂ) (c j).1 (c j).2).prod =
      outerLoop.labelledValue m u := by
    rw [outerLoop.labelledValue_eq u (by rw [hfst]; exact List.nodup_finRange _)
      (fun a => by rw [hfst]; exact List.mem_finRange a) (Fintype.card_fin m), hsnd, ← glue_prod]
    simp [List.map_ofFn, Function.comp_def]
  have hlt : ∀ j, (c j).1 < (c j).2 := fun j => mem_bandPairs.1 (hc j)
  rw [hglue, labelledValue, if_pos, hsnd]
  swap
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact (hlt j).ne
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [wordSign, List.map_ofFn, List.prod_ofFn]
    simp [endSign_outerLoop]
  rw [← ChordSpace.ofFramed_ofDiagram]
  refine congrArg (fun x => toCircle m x) ?_
  rw [pairingDiagram, ← ChordWord.classOf_word_fin]
  refine congrArg _ (funext fun x => ?_)
  rcases x with x | x
  swap
  · exact x.elim0
  set L : List (Fin m × Bool) := outerLoop.strands.flatMap fun s => outerLoop.orient s
    (((List.finRange m).filter fun j => decide ((c j).1 = s ∨ (c j).2 = s)).map
      fun j => (j, decide ((c j).2 = s))) with hL
  have hP := bandPairing_mem ht hc
  have hinj := endpoints_injective humpFamily ht.1.injective hP
  rw [pairingWord_word, sortedEnds_eq hinj (.inl x) (L := L)]
  · simp only [hL, List.map_flatMap, reading, ← orient_map]
    refine List.flatMap_congr fun s _ => congrArg _ ?_
    simp [ends, hu, List.ofFn_eq_map, List.filter_map, List.map_map, Function.comp_def]
  · rintro ⟨j, b⟩
    simp only [endpoints_bandPairing, Subsingleton.elim (0 : Fin 1) x, iff_true, hL,
      List.mem_flatMap]
    refine ⟨if b then (c j).2 else (c j).1, outerLoop.mem _, ?_⟩
    have hne := (hlt j).ne
    cases b <;> simp [orient] <;> split_ifs <;> simp [hne, hne.symm]
  · refine List.pairwise_flatMap.2 ⟨fun s _ => ?_, ?_⟩
    · have hval : ∀ {j : Fin m}, (c j).1 = s ∨ (c j).2 = s →
          (endpoints (bandPairing t c) (j, decide ((c j).2 = s))).2 = bandPoint (t j) s := by
        intro j hj
        rw [endpoints_bandPairing]
        by_cases h : (c j).2 = s <;> simp_all
      have hpw : (((List.finRange m).filter fun j => decide ((c j).1 = s ∨ (c j).2 = s))).Pairwise
          (· < ·) := (List.pairwise_lt_finRange m).filter _
      have hcmp : ∀ {j k : Fin m}, j < k →
          if outerLoop.isUp s then bandPoint (t k) s < bandPoint (t j) s
            else bandPoint (t j) s < bandPoint (t k) s := fun {j k} h => by
        have hjk : t k < t j := ht.1 h
        have h' := bandRank_lt_iff (ht.2 j) (ht.2 k) hjk s s
        fin_cases s <;> simp [outerLoop, bandRank] at h' ⊢ <;> linarith
      unfold orient
      split_ifs with hs
      · rw [List.pairwise_reverse, List.pairwise_map]
        refine hpw.imp_of_mem fun {j k} hj hk h => ?_
        simp only [List.mem_filter, decide_eq_true_eq] at hj hk
        rw [hval hj.2, hval hk.2]
        simpa [hs] using hcmp h
      · rw [List.pairwise_map]
        refine hpw.imp_of_mem fun {j k} hj hk h => ?_
        simp only [List.mem_filter, decide_eq_true_eq] at hj hk
        rw [hval hj.2, hval hk.2]
        simpa [hs] using hcmp h
    · have hstr : outerLoop.strands.Pairwise (· < ·) := by decide
      refine hstr.imp fun {s s'} h a ha b hb => ?_
      have hmem : ∀ {s} {a : Fin m × Bool}, a ∈ outerLoop.orient s
          (((List.finRange m).filter fun j => decide ((c j).1 = s ∨ (c j).2 = s)).map
            fun j => (j, decide ((c j).2 = s))) →
          (endpoints (bandPairing t c) a).2 = bandPoint (t a.1) s := by
        intro s a ha
        obtain ⟨j, hj, rfl⟩ : ∃ j, ((c j).1 = s ∨ (c j).2 = s) ∧
            (j, decide ((c j).2 = s)) = a := by
          unfold orient at ha
          split_ifs at ha <;> simpa using ha
        rw [endpoints_bandPairing]
        by_cases h : (c j).2 = s <;> simp_all
      rw [hmem ha, hmem hb]
      exact bandPoint_lt_of_lt (ht.2 _) (ht.2 _) h

/-- The KZ connection of three strands in the cross ratio. -/
def zigzagConnection (t : ℝ) : HorizontalChordAlgebra ℂ 3 :=
  ∑ a, (crossRatioForm a t : ℂ) • ![chord 0 1, chord 1 2] a

/-- The chords of the hump at a level are the connection of three strands up to sweeps. -/
lemma exists_band_connection {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    ∃ c : Fin 4 → ℂ, ∑ p ∈ bandPairs,
        chordRate humpFamily ((0, bandPoint t p.1), (0, bandPoint t p.2)) •
          (chord p.1 p.2 : HorizontalChordAlgebra ℂ 4) =
      strandMap ![some 2, some 1, some 0, none] (zigzagConnection t) +
        ∑ i, c i • ∑ j, chord i j := by
  set r : Fin 4 → Fin 4 → ℂ :=
    fun i j => chordRate humpFamily ((0, bandPoint t i), (0, bandPoint t j)) with hr
  have hb : ∀ i j, bandTerm t i j = ((strandSign i * strandSign j : ℤ) : ℂ) * r i j := fun i j =>
    bandTerm_eq_sign_mul ht (i, j)
  have hA : r 0 3 + r 1 2 - r 0 2 - r 1 3 = (crossRatioForm 0 t : ℂ) := by
    have h := bandTerm_sum_upper ht
    simp [hb, strandSign] at h
    simp [crossRatioForm]
    linear_combination -h
  have hB : r 0 1 + r 2 3 - r 0 2 - r 1 3 = (crossRatioForm 1 t : ℂ) := by
    have h := bandTerm_sum_lower ht
    simp [hb, strandSign] at h
    simp [crossRatioForm]
    rw [← neg_sub (1 : ℂ) (crossRatio t : ℂ), div_neg]
    linear_combination -h
  refine ⟨![(r 0 3 - r 2 3 + r 0 2) / 2, r 1 3 - (r 0 3 + r 2 3 - r 0 2) / 2,
    r 2 3 - (r 0 3 + r 2 3 - r 0 2) / 2, (r 0 3 + r 2 3 - r 0 2) / 2], ?_⟩
  simp [zigzagConnection, ← hA, ← hB, bandPairs, Fin.sum_univ_four, strandMap_chord, blockChord,
    Finset.sum_filter, chord_self, chord_comm (1 : Fin 4) 0, chord_comm (2 : Fin 4) 0,
    chord_comm (3 : Fin 4) 0, chord_comm (2 : Fin 4) 1, chord_comm (3 : Fin 4) 1,
    chord_comm (3 : Fin 4) 2, hr]
  module

/-- The products of a letter-wise sum expand over the choices of letters. -/
lemma prod_ofFn_sum {A ι : Type*} [Ring A] [Algebra ℂ A] (s : Finset ι) (r : Fin m → ι → ℂ)
    (x : ι → A) :
    (List.ofFn fun j => ∑ p ∈ s, r j p • x p).prod =
      ∑ c ∈ Fintype.piFinset fun _ => s, (∏ j, r j (c j)) • (List.ofFn fun j => x (c j)).prod := by
  have h := (MultilinearMap.mkPiAlgebraFin ℂ m A).map_sum_finset
    (g := fun j p => r j p • x p) fun _ => s
  simp only [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply] at h
  exact h

/-- The value on the zigzag of a word in the two letters. -/
def zigzagWord (w : Fin m → Fin 2) : UnframedCircleSum ℂ :=
  zigzagLoop.glue (List.ofFn fun j => ![chord 0 1, chord 1 2] (w j)).prod

/-- Words that do not converge glue to zero. -/
lemma zigzagWord_eq_zero {w : Fin m → Fin 2} (hw : ¬KZ.IsConvergent (List.ofFn w)) :
    zigzagWord w = 0 := by
  rw [zigzagWord, show (fun j => ![chord (R := ℂ) (0 : Fin 3) 1, chord 1 2] (w j)) =
    ![chord 0 1, chord 1 2] ∘ w from rfl, ← List.map_ofFn]
  rw [KZ.IsConvergent, not_and_or, not_not, not_not] at hw
  rcases hw with h | h
  · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 h
    simp [hl, glue_zigzagLoop_chord_mul]
  · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 h
    simp [hl, glue_zigzagLoop_mul_chord]

/-- In the band the integrand is the product of the connection, glued along the zigzag. -/
lemma lof_integrand_band {t : Fin m → ℝ} (ht : t ∈ bandSimplex m) :
    DirectSum.lof ℂ ℕ (fun k => ChordSpace ℂ Skeleton.circle k) m (integrand humpFamily m t) =
      ∑ w : Fin m → Fin 2, ((∏ j, crossRatioForm (w j) (t j) : ℝ) : ℂ) • zigzagWord w := by
  calc DirectSum.lof ℂ ℕ (fun k => ChordSpace ℂ Skeleton.circle k) m (integrand humpFamily m t)
      = ∑ c ∈ Fintype.piFinset fun _ : Fin m => bandPairs,
          (∏ j, chordRate humpFamily ((0, bandPoint (t j) (c j).1), (0, bandPoint (t j) (c j).2))) •
            outerLoop.glue (List.ofFn fun j => chord (R := ℂ) (c j).1 (c j).2).prod := by
        rw [integrand_band ht, map_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [map_smul, ← lof_ofDiagram_pairingDiagram ht (Fintype.mem_piFinset.1 hc),
          ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
        refine congrArg (· • _) ?_
        rw [Finset.prod_congr rfl fun j _ => bandTerm_eq_sign_mul (ht.2 j) (c j),
          Finset.prod_mul_distrib, Int.cast_prod, mul_comm]
    _ = outerLoop.glue (List.ofFn fun j => ∑ p ∈ bandPairs,
          chordRate humpFamily ((0, bandPoint (t j) p.1), (0, bandPoint (t j) p.2)) •
            chord (R := ℂ) p.1 p.2).prod := by
        rw [prod_ofFn_sum bandPairs (fun j p => chordRate humpFamily
          ((0, bandPoint (t j) p.1), (0, bandPoint (t j) p.2))) fun p => chord (R := ℂ) p.1 p.2,
          map_sum]
        simp
    _ = outerLoop.glue (strandMap ![some 2, some 1, some 0, none]
          (List.ofFn fun j => zigzagConnection (t j)).prod) := by
        choose c hc using fun j => exists_band_connection (ht.2 j)
        have h := glue_prod_ofFn_congr _ _ c hc 1
        rw [one_mul, one_mul] at h
        rw [h, map_list_prod (strandMap _), List.map_ofFn]
        rfl
    _ = _ := by
        rw [glue_outerLoop_strandMap]
        simp only [zigzagConnection]
        rw [prod_ofFn_sum Finset.univ (fun j a => (crossRatioForm a (t j) : ℂ))
          ![chord 0 1, chord 1 2], map_sum, Fintype.piFinset_univ]
        simp [zigzagWord, Complex.ofReal_prod]

/-- The blocks of single strands change nothing. -/
lemma strandMap_some_eq (x : HorizontalChordAlgebra ℂ 3) :
    strandMap (StrandBlocks.blockMap {0} {1} {2}) x = x := by
  have h : strandMap (R := ℂ) (StrandBlocks.blockMap ({0} : Finset (Fin 3)) {1} {2}) =
      AlgHom.id ℂ _ := by
    refine algHom_ext fun i j => ?_
    rw [show StrandBlocks.blockMap ({0} : Finset (Fin 3)) {1} {2} =
      fun a => some ((Equiv.refl (Fin 3)).symm a) from funext (by decide)]
    exact strandMap_symm_chord _ i j
  rw [h, AlgHom.id_apply]

/-- The terms of the zigzag series are the coefficients of the associator times the words. -/
lemma component_zigzagValue (k : ℕ) :
    GradedCompletion.component k (zigzagValue kzSeries) = ∑ w : Fin k → Fin 2,
      (KZ.coeff (List.ofFn w) / (2 * (Real.pi : ℂ) * Complex.I) ^ k) • zigzagWord w := by
  rw [zigzagValue, component_glueSeries, StrandBlocks.assoc, strandMapSeries,
    GradedCompletion.component_map, strandMap_some_eq, component_onThreeStrands,
    FreeSeries.component_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [kzSeries, FreeSeries.wordProd, zigzagWord, map_list_prod, List.map_ofFn,
    Function.comp_def]

/-- The preliminary Kontsevich integral of the hump is the KZ series glued along the zigzag. -/
theorem isKontsevichIntegral_hump :
    hump.IsKontsevichIntegral fun m =>
      UnframedCircleSeries.component ℂ m (zigzagValue kzSeries) := by
  refine ⟨isMorse_hump, fun k φ => ⟨integrableOn_integrand_hump k φ, ?_⟩⟩
  set ψ := φ ∘ₗ DirectSum.component ℂ ℕ (fun n => ChordSpace ℂ Skeleton.circle n) k with hψ
  have hψlof : ∀ x, φ x = ψ (DirectSum.lof ℂ ℕ _ k x) := fun x =>
    (congrArg φ (DirectSum.component.lof_self ℂ k x)).symm
  set conv := Finset.univ.filter fun w : Fin k → Fin 2 => KZ.IsConvergent (List.ofFn w)
  have hconv : ∀ f : (Fin k → Fin 2) → ℂ,
      ψ (∑ w, f w • zigzagWord w) = ∑ w ∈ conv, f w * ψ (zigzagWord w) := fun f => by
    simp only [map_sum, map_smul, smul_eq_mul]
    refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
    rw [zigzagWord_eq_zero (by simpa [conv] using hw), map_zero, mul_zero]
  have hband : bandSimplex k ⊆ simplex humpFamily k := fun t ht => ⟨ht.1, fun j => by
    rw [levels_humpFamily]; exact Or.inr (ht.2 j)⟩
  have hzero : ∀ t ∈ simplex humpFamily k \ bandSimplex k, φ (integrand humpFamily k t) = 0 := by
    rintro t ⟨⟨hanti, hlev⟩, hb⟩
    obtain ⟨j, hj⟩ : ∃ j, t j ∉ Ioo 1 (5 / 4 : ℝ) := by
      by_contra h
      push Not at h
      exact hb ⟨hanti, h⟩
    have hj1 : t j < 1 := by
      have := hlev j
      rw [levels_humpFamily] at this
      exact (this.resolve_right hj).2
    rw [integrand, finsum_mem_eq_zero_of_forall_eq_zero fun P hP => by
      rw [ofDiagram_eq_zero_of_lt_one hanti hlev hj1 hP, smul_zero], map_zero]
  have hS : MeasurableSet (bandSimplex k) := measurableSet_bandSimplex k
  have hint : ∫ t in simplex humpFamily k, φ (integrand humpFamily k t) =
      ∑ w ∈ conv, KZ.coeff (List.ofFn w) * ψ (zigzagWord w) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_simplex_humpFamily k) hband
      hzero, setIntegral_congr_fun hS fun t ht => by
        rw [hψlof, lof_integrand_band ht, hconv],
      integral_finsetSum _ fun w hw => ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [integral_mul_const]
      exact congrArg (· * _) (integral_tuples_crossRatioForm (Finset.mem_filter.1 hw).2).2
    · exact (integral_tuples_crossRatioForm (Finset.mem_filter.1 hw).2).1.mul_const _
  show φ (UnframedCircleSeries.component ℂ k (zigzagValue kzSeries)) = _
  rw [show (fun _ : Fin 1 => hump.curve) = humpFamily from rfl, hint, hψlof,
    UnframedCircleSeries.lof_component, component_zigzagValue, hconv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [prefactor]
  ring

end Canon.Kontsevich

end
