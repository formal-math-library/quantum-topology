import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.MarkMoves

/-!
# Changes by deep pure braids are transitive

A presentation of a word under pairs of maxima is a marked word. Any two marked words over
isotopic words have a common refinement, and a change by a braid of `γₙ` may be carried to a finer
presentation. So all changes of one word may be read on one presentation.

## Main results

* `Canon.SlicedTangle.Marked.exists_refines_common`: two marked words over a word have a common
  refinement.
* `Canon.SlicedTangle.GammaChange.refl`, `Canon.SlicedTangle.GammaChange.symm`,
  `Canon.SlicedTangle.GammaChange.trans`
-/

namespace Canon

namespace BraidGroup

theorem shift_zero {m N : ℕ} (h : 0 + m ≤ N) (β : BraidGroup m) :
    shift 0 h β = inclusion (by omega) β := by
  induction β using BraidGroup.induction_on with
  | one => simp
  | σ_mul i β ih => simp [ih]
  | inv_σ_mul i β ih => simp [ih]

/-- Straight strands keep a braid in `γₙ`. -/
theorem inclusion_mem_pureGamma {n m N : ℕ} (h : m ≤ N) {β : BraidGroup m}
    (hβ : β ∈ pureGamma n m) : inclusion h β ∈ pureGamma n N := by
  have mono : ∀ (H K : Subgroup (BraidGroup N)), H ≤ K → ∀ k,
      H.lowerCentralSeries k ≤ K.lowerCentralSeries k := by
    intro H K hHK k
    induction k with
    | zero => simpa using hHK
    | succ k ih =>
      simpa [Subgroup.lowerCentralSeries_succ] using Subgroup.commutator_mono ih hHK
  simp only [pureGamma, Subgroup.top_subtype_lowerCentralSeries] at hβ ⊢
  have := Subgroup.mem_map_of_mem (inclusion h) hβ
  rw [Subgroup.map_lowerCentralSeries] at this
  refine mono _ _ ?_ _ this
  rintro _ ⟨β, hβ, rfl⟩
  exact inclusion_mem_pure h hβ

end BraidGroup

namespace SlicedTangle

open CodeValue (Word)

namespace Marked

variable {s t : List (TangleEnd Unit)}

/-- Further marks refine. -/
theorem refines_marks : ∀ {M : List Mark}, IsItemsPath s (marks M) s →
    Refines s s [] (marks M)
  | [], h => .refl h
  | m :: M, h => by
    have hm : IsItemsPath s [Item.mark m] s := ⟨h.1, rfl⟩
    have hc := plainIsotopic_close hm
    refine .trans ?_ ((refines_marks h.2).append_left hm)
    refine ⟨rfl, hm, [m.point], [], by simpa [park] using Absorbed.refl [m.point], ?_⟩
    simpa [sweep, park, erase, pairEnds] using hc

/-- Two marked words over a word have a common refinement. -/
theorem exists_refines_common : ∀ (w : Word) {s : List (TangleEnd Unit)} {E E' : List Item},
    IsItemsPath s E t → IsItemsPath s E' t → erase E = w → erase E' = w →
      ∃ F, Refines s t E F ∧ Refines s t E' F := by
  intro w
  induction w with
  | nil =>
    intro s E E' hE hE' eE eE'
    obtain ⟨M, rfl⟩ := exists_marks E eE
    obtain ⟨N, rfl⟩ := exists_marks E' eE'
    obtain rfl := hE.line_eq
    refine ⟨marks M ++ marks N, ?_, ?_⟩
    · simpa using (refines_marks hE').append_left hE
    · simpa using (refines_marks hE).append_right hE'
  | cons x w ih =>
    intro s E E' hE hE' eE eE'
    obtain ⟨M, A, rfl, eA⟩ := exists_leading_marks E x w eE
    obtain ⟨N, B, rfl, eB⟩ := exists_leading_marks E' x w eE'
    obtain ⟨v, hM, hA⟩ := hE.split
    obtain rfl := hM.line_eq
    obtain ⟨v, hN, hB⟩ := hE'.split
    obtain rfl := hN.line_eq
    obtain ⟨F, h₁, h₂⟩ := ih hA.2 hB.2 eA eB
    have hx : IsItemsPath s [Item.slice x] x.tgt := ⟨hA.1, rfl⟩
    refine ⟨marks M ++ (marks N ++ .slice x :: F), ?_, ?_⟩
    · have k₁ := (h₁.append_left hx).append_left hM
      have k₂ := ((refines_marks hN).append_right (hx.append h₁.2.1)).append_left hM
      simp only [List.nil_append, List.singleton_append] at k₁ k₂
      exact k₁.trans k₂
    · have k₁ := (h₂.append_left hx).append_left hN
      have k₂ := (refines_marks hM).append_right (hN.append (hx.append h₂.2.1))
      simp only [List.nil_append, List.singleton_append] at k₁ k₂
      exact k₁.trans k₂

/-- The maxima over pairs, with a mark under each. -/
def capItems : List (TangleEnd Unit) → List Item
  | [] => []
  | a :: r => (capItems r).map (Item.whisker · [a.flip, a] []) ++
      [.mark ⟨[a.flip], a, []⟩, .slice ⟨[], .cap a.flip, []⟩]

theorem erase_capItems : ∀ as, erase (capItems as) = pairCaps as
  | [] => rfl
  | a :: r => by
    simp [capItems, pairCaps, erase_append, erase_whisker, erase_capItems r, erase]

theorem park_capItems : ∀ as, park (capItems as) = as
  | [] => rfl
  | a :: r => by
    simp [capItems, park_append, park_whisker, park_capItems r, park]

theorem isItemsPath_capItems : ∀ as, IsItemsPath (pairEnds as) (capItems as) []
  | [] => rfl
  | a :: r => by
    refine IsItemsPath.append (t := [a.flip, a]) ?_ ?_
    · simpa [pairEnds] using isItemsPath_whisker [a.flip, a] [] (isItemsPath_capItems r)
    · simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- The fingers under the maxima are the pairs themselves. -/
theorem plainIsotopic_sweep_capItems : ∀ as,
    PlainIsotopic (pairEnds as) (pairEnds as) (sweep (capItems as)) []
  | [] => .refl rfl
  | a :: r => by
    have e := plainIsotopic_sweep_whisker [a.flip, a] [] (isItemsPath_capItems r)
    have i := ((plainIsotopic_sweep_capItems r).whisker [a.flip, a] [])
    have z := (((WordIsotopic.of_move (s := [a.flip]) (t := [a.flip])
      (Or.inl (Move.zigzagLeft (Coupon := NoCoupon Unit) a.flip))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip])
      rfl).whisker [] (a :: pairEnds r)).plain)
    simp only [park_capItems, braidWord_nil_right, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, TangleEnd.flip_flip, List.map_cons, Slice.whisker] at e i z
    simp only [capItems, sweep_append, park_whisker, park_capItems, sweep, finger, pairEnds,
      braidWord_nil_right, List.map_cons, List.map_nil, Slice.whisker, List.nil_append,
      List.append_nil, List.cons_append]
    exact ((e.trans i).append z)

/-- A presentation under pairs of maxima is a marked word. -/
theorem exists_items {as : List (TangleEnd Unit)} {X : Word} (hX : IsPath [] X (pairEnds as)) :
    ∃ E, IsItemsPath [] E [] ∧ erase E = X ++ pairCaps as ∧ park E = as ∧
      PlainIsotopic [] (pairEnds as) (sweep E) X := by
  refine ⟨slices X ++ capItems as, (isItemsPath_slices hX).append (isItemsPath_capItems as),
    by simp [erase_append, erase_slices, erase_capItems],
    by simp [park_append, park_slices, park_capItems], ?_⟩
  have := (PlainIsotopic.refl hX).append (plainIsotopic_sweep_capItems as)
  simpa [sweep_append, sweep_slices, park_slices, pairEnds] using this

variable {n : ℕ} {E F : List Item} {v v' : Word}

/-- A change on a presentation is a change on any finer one. -/
theorem Refines.exists_gammaChange (hr : Refines [] [] E F) {w : BraidWord (2 * (park E).length)}
    (hw : BraidGroup.ofWord w ∈ BraidGroup.pureGamma n (2 * (park E).length))
    (hv : PlainIsotopic [] [] v (sweep E ++ pairCaps (park E)))
    (hv' : PlainIsotopic [] [] v'
      (sweep E ++ (braidSlices (pairEnds (park E)) w ++ pairCaps (park E)))) :
    ∃ u : BraidWord (2 * (park F).length),
      BraidGroup.ofWord u ∈ BraidGroup.pureGamma n (2 * (park F).length) ∧
        PlainIsotopic [] [] v (sweep F ++ pairCaps (park F)) ∧
          PlainIsotopic [] [] v'
            (sweep F ++ (braidSlices (pairEnds (park F)) u ++ pairCaps (park F))) := by
  obtain ⟨hE, hF, Q, h, ⟨⟨N, a, hN, ha, ia⟩, hcap⟩, e⟩ := hr
  rw [length_pairEnds] at hN
  subst hN
  have hl : 2 * (park F).length = 2 * (park E ++ Q).length := by
    simpa using congrArg List.length ha
  obtain ⟨b, hb⟩ := BraidGroup.ofWord_surjective (BraidGroup.ofWord a)⁻¹
  have hle : ([] : List (TangleEnd Unit)).length + 2 * (park E).length ≤ 2 * (park F).length := by
    simp at hl ⊢; omega
  have hp : BraidGroup.ofWord (shiftWord _ hle w) ∈
      BraidGroup.pureGamma n (2 * (park F).length) := by
    rw [ofWord_shiftWord]
    exact (BraidGroup.shift_zero hle _).symm ▸ BraidGroup.inclusion_mem_pureGamma _ hw
  have hw' := braidEnds_of_pure (length_pairEnds (park E)) (pureGamma_le_pure _ _ hw)
  simp only [List.nil_append, map_whisker_nil] at e
  refine ⟨b ++ (shiftWord _ hle w ++ a), ?_, ?_, ?_⟩
  · rw [BraidGroup.ofWord_append, BraidGroup.ofWord_append, hb]
    simpa [mul_assoc] using (pureGamma_normal n _).conj_mem _ hp (BraidGroup.ofWord a)⁻¹
  · have h₁ := e.symm.append (.refl (isPath_pairCaps (park E)))
    have h₂ := (PlainIsotopic.refl hF.isPath_sweep).append hcap
    simp only [pairCaps_append, List.append_assoc] at h₁ h₂
    exact hv.trans (h₁.trans h₂)
  · have eb : braidEnds (pairEnds (park E ++ Q)) b = pairEnds (park F) := by
      have := braidEnds_congr (length_pairEnds (park F))
        (show BraidGroup.ofWord (b ++ a) = BraidGroup.ofWord ([] : BraidWord _) by simp [hb])
      simpa [ha, braidEnds] using this
    have hs : PlainIsotopic (pairEnds (park E ++ Q)) []
        (braidSlices (pairEnds (park E ++ Q)) b ++ pairCaps (park F))
        (pairCaps (park E ++ Q)) := by
      have i := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit)
        (n := 2 * (park F).length) (s := pairEnds (park E ++ Q)) (by simpa using hl.symm)
        (show BraidGroup.ofWord (a ++ b) = BraidGroup.ofWord ([] : BraidWord _) by simp [hb]))
      rw [braidEnds_append, eb, ha] at i
      have i' := i.plain
      simp only [braidSlices_append, eb, braidSlices] at i'
      have pb : IsPath (pairEnds (park E ++ Q)) (braidSlices (pairEnds (park E ++ Q)) b)
          (pairEnds (park F)) :=
        (isPath_braidSlices (Coupon := NoCoupon Unit) _ b).trans_eq eb
      have h₁ := (PlainIsotopic.refl pb).append
        ((ia.append (.refl (isPath_pairCaps (park E ++ Q)))).trans hcap).symm
      have h₂ := i'.append (.refl (isPath_pairCaps (park E ++ Q)))
      simp only [List.nil_append, List.append_assoc] at h₁ h₂
      exact h₁.trans h₂
    have es : braidSlices (Coupon := NoCoupon Unit) (pairEnds (park E ++ Q)) (shiftWord _ hle w) =
        (braidSlices (pairEnds (park E)) w).map (Slice.whisker · [] (pairEnds Q)) := by
      simpa [pairEnds_append] using braidSlices_shiftWord (Coupon := NoCoupon Unit) (l := [])
        (r := pairEnds Q) (length_pairEnds (park E)) hle w
    have ee : braidEnds (pairEnds (park E ++ Q)) (shiftWord _ hle w) = pairEnds (park E ++ Q) := by
      have := braidEnds_shiftWord (l := []) (r := pairEnds Q) (length_pairEnds (park E)) hle w
      simpa [pairEnds_append, hw'] using this
    have pw := (isPath_braidSlices (Coupon := NoCoupon Unit) (pairEnds (park E)) w).trans_eq hw'
    have c := (wordIsotopic_comm pw (isPath_pairCaps Q) []).plain.cast
      (s' := pairEnds (park E ++ Q)) (t' := pairEnds (park E)) (by simp [pairEnds_append]) (by simp)
    simp only [List.nil_append, List.append_nil, map_whisker_nil] at c
    have pF := hF.isPath_sweep
    simp only [List.nil_append] at pF
    have h₁ := e.symm.append (.refl (pw.append (isPath_pairCaps (park E))))
    have h₂ := ((PlainIsotopic.refl pF).append ia.symm).append
      (c.symm.append (.refl (isPath_pairCaps (park E))))
    have pw' : IsPath (Coupon := NoCoupon Unit) (pairEnds (park E ++ Q))
        ((braidSlices (pairEnds (park E)) w).map (Slice.whisker · [] (pairEnds Q)))
        (pairEnds (park E ++ Q)) := by
      simpa [pairEnds_append] using pw.whisker [] (pairEnds Q)
    have h₃ := ((PlainIsotopic.refl pF).append
      (.refl (ia.1.append pw'))).append hs.symm
    simp only [braidSlices_append, braidEnds_append, ha, es, ee, pairCaps_append,
      List.append_assoc] at h₁ h₂ h₃ ⊢
    exact hv'.trans (h₁.trans (h₂.trans h₃))

end Marked

namespace GammaChange

variable {n : ℕ} {v v' v'' : Word}

/-- Isotopic words differ by the trivial change. -/
theorem refl (h : PlainIsotopic [] [] v v') : GammaChange n v v' :=
  ⟨[], v', [], h.2.1, one_mem _, by simpa [pairCaps] using h,
    by simpa [pairCaps, braidSlices] using PlainIsotopic.refl h.2.1⟩

/-- A change is undone by the inverse braid. -/
theorem symm (h : GammaChange n v v') : GammaChange n v' v := by
  obtain ⟨as, X, w, hX, hw, hv, hv'⟩ := h
  obtain ⟨u, hu⟩ := BraidGroup.ofWord_surjective (BraidGroup.ofWord w)⁻¹
  have ew := braidEnds_of_pure (length_pairEnds as) (pureGamma_le_pure _ _ hw)
  have i := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) (length_pairEnds as)
    (show BraidGroup.ofWord (u ++ w) = BraidGroup.ofWord ([] : BraidWord _) by simp [hu])).plain
  simp only [braidSlices_append, braidEnds_append, ew, braidSlices,
    braidEnds_of_pure (length_pairEnds as) (pureGamma_le_pure n _ (hu ▸ inv_mem hw))] at i
  refine ⟨as, X ++ braidSlices (pairEnds as) w, u, hX.append
    ((isPath_braidSlices _ w).trans_eq ew), hu ▸ inv_mem hw, by simpa using hv', ?_⟩
  have h₁ := ((PlainIsotopic.refl hX).append i).append (.refl (isPath_pairCaps as))
  simp only [List.append_assoc, List.nil_append] at h₁ ⊢
  exact hv.trans h₁.symm

/-- Two changes of one word differ by one change. -/
theorem of_left (h : GammaChange n v v') (h' : GammaChange n v v'') : GammaChange n v' v'' := by
  obtain ⟨as, X, c, hX, hc, hv₁, hv'⟩ := h
  obtain ⟨bs, Y, d, hY, hd, hv₂, hv''⟩ := h'
  obtain ⟨E, hE, eE, rfl, iE⟩ := Marked.exists_items hX
  obtain ⟨E', hE', eE', rfl, iE'⟩ := Marked.exists_items hY
  obtain ⟨E'', eE'', hr⟩ :=
    Marked.exists_refines_of_plainIsotopic (hv₂.symm.trans hv₁) hE' eE'
  obtain ⟨F, h₁, h₂⟩ := Marked.exists_refines_common _ hE hr.2.1 eE eE''
  obtain ⟨c, hc, hv₁, hv'⟩ := h₁.exists_gammaChange hc
    (hv₁.trans (iE.symm.append (.refl (isPath_pairCaps _))))
    (hv'.trans (iE.symm.append (.refl (((isPath_braidSlices _ c).trans_eq
      (braidEnds_of_pure (length_pairEnds _) (pureGamma_le_pure _ _ hc))).append
        (isPath_pairCaps _)))))
  obtain ⟨d, hd, -, hv''⟩ := (hr.trans h₂).exists_gammaChange hd
    (hv₂.trans (iE'.symm.append (.refl (isPath_pairCaps _))))
    (hv''.trans (iE'.symm.append (.refl (((isPath_braidSlices _ d).trans_eq
      (braidEnds_of_pure (length_pairEnds _) (pureGamma_le_pure _ _ hd))).append
        (isPath_pairCaps _)))))
  obtain ⟨u, hu⟩ := BraidGroup.ofWord_surjective (BraidGroup.ofWord d * (BraidGroup.ofWord c)⁻¹)
  have ec := braidEnds_of_pure (length_pairEnds (Marked.park F)) (pureGamma_le_pure _ _ hc)
  have hu' : BraidGroup.ofWord u ∈ BraidGroup.pureGamma n (2 * (Marked.park F).length) :=
    hu ▸ mul_mem hd (inv_mem hc)
  have hF := h₁.2.1.isPath_sweep
  simp only [List.nil_append] at hF
  refine ⟨Marked.park F, Marked.sweep F ++ braidSlices (pairEnds (Marked.park F)) c, u,
    hF.append ((isPath_braidSlices _ c).trans_eq ec), hu', by simpa using hv', ?_⟩
  have i := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) (length_pairEnds (Marked.park F))
    (show BraidGroup.ofWord d = BraidGroup.ofWord (u ++ c) by simp [hu])).plain
  simp only [braidSlices_append, braidEnds_of_pure (length_pairEnds (Marked.park F))
    (pureGamma_le_pure _ _ hd), ec] at i
  have h₁ := ((PlainIsotopic.refl hF).append i).append (.refl (isPath_pairCaps (Marked.park F)))
  simp only [List.append_assoc] at h₁ ⊢
  exact hv''.trans h₁

/-- Changes compose. -/
theorem trans (h : GammaChange n v v') (h' : GammaChange n v' v'') : GammaChange n v v'' :=
  h.symm.of_left h'

end GammaChange

end SlicedTangle

end Canon
