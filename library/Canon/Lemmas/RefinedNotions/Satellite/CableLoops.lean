/-
The number of components of the cable of a framed link diagram.
-/
import Canon.Lemmas.RefinedNotions.Satellite.CabledCode
import Canon.Lemmas.RefinedNotions.Satellite.CodeNumbering
import Canon.Lemmas.RefinedNotions.Satellite.StrandCopies

/-!
# The components of the cable of a framed link diagram

The cable with `m i` parallels of the component `i` has `∑ i, m i` components, and not more: labels
that run along its strands and straight across its crossings are labels of the parallels, which stay
the same along each component of the diagram.

## Main results

* `RefinedNotions.numComponentsB_cabledWord`: **the components of the cable**.
-/

open BarNatan FoamCat Diagram Diagram.Layered

namespace RefinedNotions

variable {S : Type*} {r : ℕ}

/-! ### Labels that run straight across crossings -/

/-- On the lines of a word without cups the labels come from below. -/
theorem straight_eq_below : ∀ {w : List PlanarPiece} {κ : ℕ → Fin 4 → S}
    (_ : ∀ p ∈ w, ∀ i, p ≠ .cup i) (_ : ∀ c, κ c 2 = κ c 0 ∧ κ c 3 = κ c 1)
    {G : ℕ → ℕ → S} (_ : WordRel w G κ) {s : ℕ} (_ : s ≤ w.length) (a : ℕ), ∃ b, G s a = G 0 b
  | _, _, _, _, G, _, 0, _, a => ⟨a, rfl⟩
  | [], _, _, _, _, _, s + 1, h, _ => absurd h (Nat.not_succ_le_zero s)
  | p :: w, κ, hw, hκ, G, ⟨h1, h2⟩, s + 1, h, a => by
    have key : ∀ a, ∃ b, G 1 a = G 0 b := by
      intro a
      match p, h1 with
      | .cup i, _ => exact absurd rfl (hw _ List.mem_cons_self i)
      | .cap i, ⟨e1, e2, _⟩ =>
        rcases lt_or_ge a i with ha | ha
        · exact ⟨a, (e1 a ha).symm⟩
        · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
          exact ⟨_, (e2 b).symm⟩
      | .cross i o, ⟨e1, e2, e3⟩ =>
        rcases lt_or_ge a i with ha | ha
        · exact ⟨a, (e1 a ha).symm⟩
        · rcases lt_or_ge a (i + 2) with ha' | ha'
          · have h3 := hκ 0
            rw [e3] at h3
            obtain rfl | rfl : a = i ∨ a = i + 1 := by omega
            · exact ⟨_, h3.2⟩
            · exact ⟨_, h3.1⟩
          · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha'
            exact ⟨_, (e2 b).symm⟩
    obtain ⟨b, h3⟩ := straight_eq_below (G := fun s => G (s + 1))
      (fun q hq => hw q (List.mem_cons_of_mem _ hq)) (fun c => hκ (c + p.crossings)) h2
      (Nat.le_of_succ_le_succ h) a
    obtain ⟨b', h4⟩ := key b
    exact ⟨b', h3.trans h4⟩

/-- On the lines of a word of cups the labels come from above. -/
theorem straight_eq_above : ∀ {w : List PlanarPiece} {κ : ℕ → Fin 4 → S}
    (_ : ∀ p ∈ w, ∃ i, p = .cup i) {G : ℕ → ℕ → S} (_ : WordRel w G κ) {s : ℕ}
    (_ : s ≤ w.length) (a : ℕ), ∃ b, G s a = G w.length b
  | [], _, _, _, _, s, h, a => ⟨a, by rw [Nat.le_zero.1 h]; rfl⟩
  | p :: w, κ, hw, G, ⟨h1, h2⟩, s, h, a => by
    have ih := fun {s} => straight_eq_above (G := fun s => G (s + 1))
      (fun q hq => hw q (List.mem_cons_of_mem _ hq)) h2 (s := s)
    rcases s with _ | s
    · obtain ⟨i, rfl⟩ := hw p List.mem_cons_self
      obtain ⟨e1, e2, -⟩ := h1
      rcases lt_or_ge a i with ha | ha
      · obtain ⟨b, hb⟩ := ih (Nat.zero_le _) a
        exact ⟨b, (e1 a ha).symm.trans hb⟩
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
        obtain ⟨b', hb⟩ := ih (Nat.zero_le _) (i + 2 + b)
        exact ⟨b', (e2 b).symm.trans hb⟩
    · exact ih (Nat.le_of_succ_le_succ h) a

/-- The labels on the lines of a cabled diagram stand between its layers. -/
theorem straight_eq_between (m : Option (Fin r) → ℕ) : ∀ {ls : List (TangleLayer r)}
    {κ : ℕ → Fin 4 → S} (_ : ∀ c, κ c 2 = κ c 0 ∧ κ c 3 = κ c 1) {G : ℕ → ℕ → S}
    (_ : WordRel (cabledWord m ls) G κ) {s : ℕ} (_ : s ≤ (cabledWord m ls).length) (a : ℕ),
    ∃ t ≤ ls.length, ∃ b, G s a = G (cabledWord m (ls.take t)).length b
  | [], _, _, _, _, s, h, a => ⟨0, le_rfl, a, by rw [Nat.le_zero.1 h]; rfl⟩
  | l :: ls, κ, hκ, G, hG, s, h, a => by
    rw [cabledWord, wordRel_append, List.length_map] at hG
    rw [cabledWord, List.length_append, List.length_map] at h
    rcases le_total s (cabledPiece m l.2.1).length with hs | hs
    · have hs' : s ≤ ((cabledPiece m l.2.1).map
          (PlanarPiece.move (cabledWidth m l.1))).length := by rwa [List.length_map]
      have h2 : (∀ p ∈ (cabledPiece m l.2.1).map
          (PlanarPiece.move (cabledWidth m l.1)), ∀ i, p ≠ .cup i) ∨
          ∀ p ∈ (cabledPiece m l.2.1).map
            (PlanarPiece.move (cabledWidth m l.1)), ∃ i, p = .cup i := by
        obtain ⟨u, p, v⟩ := l
        rcases p with e | x | x | ⟨x, y, o⟩
        · exact e.elim
        · refine Or.inl fun p hp i => ?_
          rw [cabledPiece, nestedCaps_eq, List.map_map] at hp
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
          exact Sum.inr_ne_inl
        · refine Or.inr fun p hp => ?_
          rw [cabledPiece, nestedCups_eq, List.map_map] at hp
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
          exact ⟨_, rfl⟩
        · refine Or.inl fun p hp i => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          obtain ⟨j, rfl⟩ := exists_cross_of_mem_grid o _ _ q hq
          exact Sum.inr_ne_inl
      rcases h2 with h2 | h2
      · obtain ⟨b, h3⟩ := straight_eq_below h2 hκ hG.1 hs' a
        exact ⟨0, Nat.zero_le _, b, h3⟩
      · obtain ⟨b, h3⟩ := straight_eq_above h2 hG.1 hs' a
        exact ⟨1, by simp, b, by rw [h3]; simp [cabledWord]⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hs
      obtain ⟨t, ht, b, h2⟩ := straight_eq_between m (fun c => hκ _) hG.2 (s := s) (by omega) a
      refine ⟨t + 1, Nat.succ_le_succ ht, b, ?_⟩
      rw [List.take_succ_cons, cabledWord, List.length_append, List.length_map, Nat.add_comm,
        h2, Nat.add_comm]

/-! ### The count -/

/-- A point among the parallels of a row of strands lies in the band of one of them. -/
theorem exists_band_of_lt (m : Option (Fin r) → ℕ) : ∀ {u : List (TangleStrand r)} {b : ℕ}
    (_ : b < cabledWidth m u), ∃ a z, u[a]? = some z ∧ ∃ q < m z.1,
      b = cabledWidth m (u.take a) + q
  | [], b, h => absurd h (Nat.not_lt_zero b)
  | z :: u, b, h => by
    rcases lt_or_ge b (m z.1) with hb | hb
    · exact ⟨0, z, rfl, b, hb, by simp⟩
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
      obtain ⟨a, y, h1, q, hq, h2⟩ := exists_band_of_lt m (u := u) (b := b) (by
        rw [cabledWidth_cons] at h
        omega)
      refine ⟨a + 1, y, by simpa using h1, q, hq, ?_⟩
      rw [List.take_succ_cons, cabledWidth_cons, h2]
      ring

/-- The number of points on a line of a word. -/
theorem lineWidth_take : ∀ {n : ℕ} {v w : List PlanarPiece},
    lineWidth n (v ++ w) w.length = wordAfter n v
  | n, [], w => lineWidth_length n w
  | n, p :: v, w => by
    rw [List.cons_append, lineWidth, if_neg (by rw [List.length_append]; omega), lineWidth_take]
    rfl

/-- The cable with `m i` parallels of the component `i` has at most `∑ i, m i` components. -/
theorem numComponentsB_cabledWord_le (T : FramedTangle r [] []) (m : Option (Fin r) → ℕ)
    (hf' : Fits 0 (cabledWord m T.layers)) (hw' : wordAfter 0 (cabledWord m T.layers) = 0) :
    (wordCode _ hf' hw').numComponentsB ≤ ∑ i, m (some i) := by
  classical
  have hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] T.layers [] := T.isPath
  have hf := (fits_of_isPath hT).1
  let Q := wordCode _ hf' hw'
  let φ : Fin (wordCrossings (cabledWord m T.layers)) → Fin 4 → Option Q.Component :=
    fun c d => some (Q.componentOf (c, d))
  have hφ : IsConstant (planarArcs 0 _ hf') (fun _ => none) (fun _ => none) φ :=
    (isConstant_planarArcs_iff hf' hw').2 fun c d => congrArg some (Q.componentOf_edge (c, d))
  obtain ⟨F, -, -, hF, hloops⟩ := exists_isWordLabelling 0 _ hf' _ _ φ hφ
    (Finset.univ.image fun k => some (Q.loopComponent k)) (Finset.card_image_le.trans_eq
      ((Finset.card_univ.trans (Fintype.card_fin _)).trans (loops_castArcs _ _)))
  have hG := wordRel_of_isWordLabelling hF
  have hκ : ∀ c, crossFun φ c 2 = crossFun φ c 0 ∧ crossFun φ c 3 = crossFun φ c 1 := by
    intro c
    unfold crossFun
    split_ifs with h
    · exact ⟨congrArg some (Q.componentOf_opp (⟨c, h⟩, 0)),
        congrArg some (Q.componentOf_opp (⟨c, h⟩, 1))⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨F₁, f, ψ, hd, hW, hψ, -, hl⟩ := exists_isWordLabelling_bandsAt m T.layers (N := 0) rfl
    hT hf hG
  have hs : ∀ (c : Fin _) (d : Fin 4), bandList (!f (Sum.inr ⟨c, d + 2⟩)) (ψ c (d + 2)) =
      bandList (!f (Sum.inr ⟨c, d⟩)) (ψ c d) := by
    intro c
    obtain ⟨s, -, H, V, h2, h3⟩ := hψ c
    have hH : ∀ a < s.1, ∀ b ≤ s.2, H a b = H a 0 := by
      intro a ha b
      induction b with
      | zero => exact fun _ => rfl
      | succ b ih =>
        intro hb
        have h4 := hκ (gridOffset (gridSizes m T.layers) c + ((s.1 - 1 - a) * s.2 + b))
        rw [show crossFun φ (gridOffset (gridSizes m T.layers) c + ((s.1 - 1 - a) * s.2 + b)) = _
          from h2 a ha b hb] at h4
        exact h4.1.trans (ih (Nat.le_of_succ_le hb))
    have hV : ∀ b < s.2, ∀ a ≤ s.1, V a b = V 0 b := by
      intro b hb a
      induction a with
      | zero => exact fun _ => rfl
      | succ a ih =>
        intro ha
        have h4 := hκ (gridOffset (gridSizes m T.layers) c + ((s.1 - 1 - a) * s.2 + b))
        rw [show crossFun φ (gridOffset (gridSizes m T.layers) c + ((s.1 - 1 - a) * s.2 + b)) = _
          from h2 a ha b hb] at h4
        exact h4.2.symm.trans (ih (Nat.le_of_succ_le ha))
    have e0 : ψ c 2 = (ψ c 0).reverse := by
      rw [h3]
      exact congrArg List.reverse (List.map_congr_left fun a ha =>
        hH a (List.mem_range.1 ha) _ le_rfl)
    have e1 : ψ c 3 = (ψ c 1).reverse := by
      rw [h3]
      exact congrArg List.reverse (List.map_congr_left fun b hb =>
        (hV b (List.mem_range.1 hb) _ le_rfl).symm)
    have k0 : bandList (!f (Sum.inr ⟨c, (2 : Fin 4)⟩)) (ψ c 2) =
        bandList (!f (Sum.inr ⟨c, (0 : Fin 4)⟩)) (ψ c 0) := by
      rw [e0, bandList_reverse, hd.even c, Bool.not_not]
    have k1 : bandList (!f (Sum.inr ⟨c, (3 : Fin 4)⟩)) (ψ c 3) =
        bandList (!f (Sum.inr ⟨c, (1 : Fin 4)⟩)) (ψ c 1) := by
      rw [e1, bandList_reverse, hd.odd c, Bool.not_not]
    intro d
    fin_cases d
    · exact k0
    · exact k1
    · exact (congrArg (fun d : Fin 4 => bandList (!f (Sum.inr ⟨c, d⟩)) (ψ c d))
        (show (2 + 2 : Fin 4) = 0 by decide)).trans k0.symm
    · exact (congrArg (fun d : Fin 4 => bandList (!f (Sum.inr ⟨c, d⟩)) (ψ c d))
        (show (3 + 2 : Fin 4) = 1 by decide)).trans k1.symm
  obtain ⟨g, hg⟩ := exists_eq_name T hW hs
  have key : ∀ c : Q.Component, ∃ i, some c ∈ g i ∧ (g i).length = m (some i) := by
    intro c
    obtain ⟨j, hj, a, ha, hc⟩ : ∃ j ≤ (cabledWord m T.layers).length,
        ∃ a < lineWidth 0 (cabledWord m T.layers) j, F j a = some c := by
      rcases c with q | k
      · obtain ⟨⟨c, d⟩, rfl⟩ := Quotient.exists_rep q
        obtain ⟨j, hj, a, ha, H⟩ := exists_line_eq hf' c d
        exact ⟨j, hj, a, ha, (H _ F φ hF).symm⟩
      · exact hloops _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hc' : lineFun F 0 (cabledWord m T.layers) ((cabledWord m T.layers).length - j) a =
        some c := by
      rw [lineFun, Nat.sub_sub_self hj, if_pos ha, hc]
    obtain ⟨t, ht, b, hb⟩ := straight_eq_between m hκ hG (Nat.sub_le _ j) a
    obtain ⟨u, hu, hu'⟩ := hl t ht
    have hb' : b < cabledWidth m u := by
      by_contra hb'
      refine Option.some_ne_none c (hc'.symm.trans (hb.trans (if_neg fun h => hb' ?_)))
      have e : cabledWord m T.layers =
          cabledWord m (T.layers.take t) ++ cabledWord m (T.layers.drop t) := by
        rw [← cabledWord_append, List.take_append_drop]
      have e' : (cabledWord m T.layers).length - (cabledWord m (T.layers.take t)).length =
          (cabledWord m (T.layers.drop t)).length := by
        rw [e, List.length_append, Nat.add_sub_cancel_left]
      rw [e', e, lineWidth_take] at h
      exact h.trans_eq (fits_cabledWord m hu).2
    obtain ⟨a', z, hz, q, hq, rfl⟩ := exists_band_of_lt m hb'
    have hreg : regionWord [] T.layers t = u := by
      have h1 := (regionWord_eq hu).2
      rw [List.length_take, min_eq_left ht] at h1
      refine Eq.trans ?_ h1
      cases t with
      | zero => rfl
      | succ t => simp [regionWord]
    have ha' : a' < lineWidth 0 (T.layers.map PlanarPiece.ofLayer) (T.layers.length - t) := by
      rw [lineWidth_eq (n := 0) rfl hT (Nat.sub_le _ _), Nat.sub_sub_self ht, hreg]
      exact (List.getElem?_eq_some_iff.1 hz).1
    obtain ⟨i, hi, hgi⟩ := hg _ (Nat.sub_le _ _) a' ha'
    rw [lineName, Nat.sub_sub_self ht, hreg, rowName, hz] at hi
    have hi' : z.1 = some i := hi
    have hlen : parallelLabels m u (lineFun F 0 (cabledWord m T.layers)
        (cabledWord m (T.layers.take t)).length) a' = (List.range (m z.1)).map fun q =>
          lineFun F 0 (cabledWord m T.layers) (cabledWord m (T.layers.take t)).length
            (cabledWidth m (u.take a') + q) := by
      rw [parallelLabels, hz]
      rfl
    refine ⟨i, ?_, ?_⟩
    · rw [← hgi, hu', bandsAt, hlen]
      have h1 : some c ∈ (List.range (m z.1)).map fun q =>
          lineFun F 0 (cabledWord m T.layers) (cabledWord m (T.layers.take t)).length
            (cabledWidth m (u.take a') + q) :=
        List.mem_map.2 ⟨q, List.mem_range.2 hq, hb.symm.trans hc'⟩
      cases up u a'
      · exact List.mem_reverse.2 h1
      · exact h1
    · rw [← hgi, hu', bandsAt, hlen, ← hi']
      cases up u a' <;> simp [bandList]
  rw [← PD.card_component]
  have hsub : (Finset.univ.image (some : Q.Component → Option Q.Component)) ⊆
      Finset.univ.biUnion fun i => if (g i).length = m (some i) then (g i).toFinset else ∅ := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨i, h1, h2⟩ := key c
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, by rwa [if_pos h2, List.mem_toFinset]⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ] at h1
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs with h
  · exact (List.toFinset_card_le _).trans_eq h
  · exact Nat.zero_le _

/-- **The components of the cable** with `m i` parallels of the component `i`. -/
theorem numComponentsB_cabledWord (T : FramedTangle r [] []) (m : Fin r → ℕ)
    (hf : Fits 0 (cabledWord (cableBase m) T.layers))
    (hw : wordAfter 0 (cabledWord (cableBase m) T.layers) = 0) :
    (wordCode _ hf hw).numComponentsB = ∑ i, m i :=
  (numComponentsB_cabledWord_le T _ hf hw).antisymm (sum_le_numComponentsB T m hf hw)

end RefinedNotions
