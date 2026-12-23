/-
Planar diagrams with the same Gauss diagram are joined by isotopies and virtual moves.
-/
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.Planar.Rest

/-!
# The Gauss diagram determines a planar diagram up to virtual moves

Two planar diagrams with the same Gauss diagram are followed along the arc at the same time.
-/

namespace WKnot.PlanarSlice

variable {ι : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {j : ℕ} {w w' : List PlanarSlice}
  {A B A' B' Q R S : List (ℕ × Bool)} {cs : List (ι × ℤˣ)} {T : Finset ℕ} {C : Finset (ι × ℤˣ)}

/-- A strand on the left that runs to the top is read. -/
theorem Reads.of_sh {x : ℕ × Bool} (h : Reads g (sh 1 w) (x :: R) S cs) :
    ∃ S', S = x :: S' ∧ Reads g w R S' cs := by
  have key : ∀ {p : ℕ} {R A B : List (ℕ × Bool)}, A.length = 1 + p → x :: R = A ++ B →
      ∃ A', A'.length = p ∧ A = x :: A' ∧ R = A' ++ B := fun {p R A B} hA h => by
    cases A with
    | nil => simp at hA; omega
    | cons y A =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨A, by simpa [Nat.add_comm 1] using hA, rfl, rfl⟩
  induction w generalizing R cs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨R, rfl, rfl, rfl⟩
  | cons s w ih =>
    cases s with
    | min p =>
      obtain ⟨A, B, t, up, hA, hR, h⟩ := h
      obtain ⟨A, hA', rfl, rfl⟩ := key hA hR
      obtain ⟨S, rfl, h'⟩ := ih h
      exact ⟨S, rfl, A, B, t, up, hA', rfl, h'⟩
    | max p =>
      obtain ⟨A, B, t, up, hA, hR, h⟩ := h
      obtain ⟨A, hA', rfl, rfl⟩ := key hA hR
      obtain ⟨S, rfl, h'⟩ := ih h
      exact ⟨S, rfl, A, B, t, up, hA', rfl, h'⟩
    | cross p o =>
      cases o with
      | none =>
        obtain ⟨A, B, y, z, hA, hR, h⟩ := h
        obtain ⟨A, hA', rfl, rfl⟩ := key hA hR
        obtain ⟨S, rfl, h'⟩ := ih h
        exact ⟨S, rfl, A, B, y, z, hA', rfl, h'⟩
      | some b =>
        obtain ⟨A, B, s, t, up, up', a, cs', hA, hR, hcs, hs, ht, ha, h⟩ := h
        obtain ⟨A, hA', rfl, rfl⟩ := key hA hR
        obtain ⟨S, rfl, h'⟩ := ih h
        exact ⟨S, rfl, A, B, s, t, up, up', a, cs', hA', rfl, hcs, hs, ht, ha, h'⟩

/-- The rest `w` of a diagram which is read as the word `g`, when the arc has been followed up to
the letter number `j`.  The strands that wait for the letters of `T` have the ends `Q`, and the
crossings `C` have not been passed. -/
structure IsRest (g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) (j : ℕ) (Q : List (ℕ × Bool)) (T : Finset ℕ)
    (C : Finset (ι × ℤˣ)) (w : List PlanarSlice) : Prop where
  exists_reads : ∃ cs : List (ι × ℤˣ), (cs : Multiset (ι × ℤˣ)) = C.val ∧
    Reads g w ((j, true) :: Q.map fun x => above x.1 x.2) [(g.length, true)] cs
  restColourings_le : restColourings w Q T ≤ 1

theorem IsRest.fits (h : IsRest g j Q T C w) : Fits (Q.length + 1) w 1 := by
  obtain ⟨cs, -, hr⟩ := h.exists_reads
  simpa using hr.fits

/-- The arc turns back to the strand that waits for the next letter. -/
theorem IsRest.turn (h : IsRest g j (A ++ (j, false) :: B) T C w)
    (hQ : (A ++ (j, false) :: B).Nodup) (hj : j < g.length)
    (hC : ∀ l, g[j]? = some l → arrowOf l ∉ C) (hAB : A ++ B = A' ++ (j, true) :: B') :
    ∃ w', Joined ((A ++ (j, false) :: B).length + 1) 1 w
        (virt (List.range A.length) ++
          max A.length :: (virt (List.range A'.length).reverse ++ w')) ∧
      IsRest g (j + 1) (A' ++ B') (T.erase j) C w' := by
  obtain ⟨cs, hcs, hr⟩ := h.exists_reads
  obtain ⟨w', h'⟩ | ⟨k, w', -, h'⟩ | ⟨b, w', h'⟩ :=
    begins (k := 0) le_rfl h.fits (Nat.zero_le _)
  · exfalso
    obtain ⟨cs', -, hr'⟩ := Joined.exists_reads h' (by simp) hr
    obtain ⟨S, hS, -⟩ := hr'.of_sh
    simp at hS
    omega
  · replace h' : Joined ((A ++ (j, false) :: B).length + 1) 1 w
      (virt (List.range k) ++ max k :: w') := h'
    obtain ⟨c, h1, hk, hw'⟩ := h'.fits.of_append
    obtain rfl := eq_of_fits_virt h1
    replace hk : k + 2 ≤ (A ++ (j, false) :: B).length + 1 := hk
    obtain ⟨A₁, x, B₁, hA₁, hx⟩ := exists_row_one (p := k) (R := A ++ (j, false) :: B) (by omega)
    obtain ⟨cs', hp, hr'⟩ := h'.exists_reads (by simp) hr
    rw [hx, List.map_append, List.map_cons, reads_virt_range (by simpa using hA₁),
      reads_max (by simpa using hA₁)] at hr'
    obtain rfl : x = (j, false) := by
      obtain ⟨t, _ | _⟩ := x <;> simpa [above] using hr'.1
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hQ
    obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem hQ.1.1 hQ.1.2).1 hx
    subst hA₁
    have hl := congrArg List.length hAB
    simp only [List.length_append, List.length_cons] at hl h1 hw'
    refine ⟨virt (List.range A'.length) ++ w', h'.trans ?_, ⟨cs', ?_, ?_⟩,
      (restColourings_turn h' hAB).trans h.2⟩
    · have h2 := (joined_cancel (a := A.length + (B.length + 1) + 1 - 2 + 0)
        (v := (List.range A'.length).reverse) (by simp; omega)).symm.context
          (v := virt (List.range A.length) ++ [max A.length])
          (h1.append ⟨by simp [pos, inp], rfl⟩) hw'
      simpa using h2
    · rw [← hcs]
      exact Multiset.coe_eq_coe.2 hp
    · have h2 := hr'.2
      rw [← List.map_append, hAB, List.map_append, List.map_cons] at h2
      rw [List.map_append, reads_virt_range (by simp)]
      exact h2
  · exfalso
    obtain ⟨cs', hp, hr'⟩ := Joined.exists_reads h' (by simp) hr
    obtain ⟨x, hr'⟩ := (reads_min_succ (A := []) (p := 0) rfl).1 hr'
    obtain ⟨s, t, a, cs'', hs, -, rfl, hs', -⟩ := (reads_real (A := []) rfl).1 hr'
    obtain rfl : j = s := congrArg Prod.fst hs
    have ha : a ∈ C := by
      rw [← Finset.mem_val, ← hcs, Multiset.mem_coe, ← hp.mem_iff]
      exact List.mem_cons_self
    refine hC _ hs' ?_
    cases b <;> exact ha

/-- The arc passes a crossing for the first time. -/
theorem IsRest.pass [DecidableEq ι] (h : IsRest g j Q T C w) (hg : g.Nodup)
    (hQ : ∀ x, x ∈ Q ↔ x.1 ∈ T) {a : ι × ℤˣ} {b up : Bool} {t : ℕ}
    (hj : g[j]? = some (if b then .inl a else .inr a))
    (ht : g[t]? = some (if b then .inr a else .inl a)) (ha : a.2 = if b = up then 1 else -1)
    (hjT : j ∉ T) (htT : t ∉ T) :
    ∃ w', Joined (Q.length + 1) 1 w (min 1 :: cross 0 (some b) :: cross 0 none :: w') ∧
      IsRest g (j + 1) ((t, up) :: (t, !up) :: Q) (insert t T) (C.erase a) w' := by
  obtain ⟨cs, hcs, hr⟩ := h.exists_reads
  obtain ⟨w', h'⟩ | ⟨k, w', -, h'⟩ | ⟨b', w', h'⟩ :=
    begins (k := 0) le_rfl h.fits (Nat.zero_le _)
  · exfalso
    obtain ⟨cs', -, hr'⟩ := Joined.exists_reads h' (by simp) hr
    obtain ⟨S, hS, -⟩ := hr'.of_sh
    simp at hS
    simp [hS.1] at hj
  · exfalso
    replace h' : Joined (Q.length + 1) 1 w (virt (List.range k) ++ max k :: w') := h'
    obtain ⟨c, h1, hk, hw'⟩ := h'.fits.of_append
    obtain rfl := eq_of_fits_virt h1
    replace hk : k + 2 ≤ Q.length + 1 := hk
    obtain ⟨A₁, x, B₁, hA₁, rfl⟩ := exists_row_one (p := k) (R := Q) (by omega)
    obtain ⟨cs', hp, hr'⟩ := h'.exists_reads (by simp) hr
    rw [List.map_append, List.map_cons, reads_virt_range (by simpa using hA₁),
      reads_max (by simpa using hA₁)] at hr'
    obtain rfl : x = (j, false) := by
      obtain ⟨t, _ | _⟩ := x <;> simpa [above] using hr'.1
    exact hjT ((hQ (j, false)).1 (by simp))
  · replace h' : Joined (Q.length + 1) 1 w (min 1 :: cross 0 (some b') :: w') := h'
    obtain ⟨cs', hp, hr'⟩ := h'.exists_reads (by simp) hr
    obtain ⟨x, hr'⟩ := (reads_min_succ (A := []) (p := 0) rfl).1 hr'
    obtain ⟨s, t', a', cs'', hs, ht', rfl, hs', hat, ha', hr'⟩ := (reads_real (A := []) rfl).1 hr'
    obtain rfl : j = s := congrArg Prod.fst hs
    rw [hj, Option.some_inj] at hs'
    obtain ⟨rfl, rfl⟩ : b = b' ∧ a = a' := by
      cases b <;> cases b' <;> simp at hs' <;> exact ⟨rfl, hs'⟩
    obtain rfl : t = t' := (List.getElem?_inj (List.getElem?_eq_some_iff.1 ht).1 hg).1
      (ht.trans hat.symm)
    obtain ⟨t', up'⟩ := x
    obtain rfl : up = up' := by
      rw [ha] at ha'
      cases b <;> cases up <;> cases up' <;> simp at ha' ⊢
    refine ⟨cross 0 none :: w', h'.trans ?_, ⟨cs'', ?_, ?_⟩,
      (restColourings_cross h' (fun x => (hQ x).1) htT).trans_le h.2⟩
    · have h1 := (joined_cancel (a := Q.length + 3) (v := [0]) (by simp)).symm.context
        (v := [min 1, cross 0 (some b)]) (a := Q.length + 1) (v' := w') (d := 1) (by simp)
          h'.fits.2.2
      simpa using h1
    · have h1 : a ::ₘ (cs'' : Multiset (ι × ℤˣ)) = C.val := by
        rw [← hcs, Multiset.cons_coe]
        exact Multiset.coe_eq_coe.2 hp
      rw [Finset.erase_val, ← h1, Multiset.erase_cons_head]
    · refine (reads_virtual (A := []) rfl).2 ?_
      have h2 : t' = (below t up).1 := congrArg Prod.fst ht'
      subst h2
      cases up <;> exact hr'

/-- When the arc has come to the end of the word, there is nothing else. -/
theorem IsRest.joined_nil (h : IsRest g g.length [] ∅ C w) : Joined 1 1 w [] := by
  obtain ⟨cs, hcs, hr⟩ := h.exists_reads
  obtain ⟨w', h'⟩ | ⟨k, w', -, h'⟩ | ⟨b, w', h'⟩ :=
    begins (a := 0) (k := 0) le_rfl h.fits (Nat.zero_le _)
  · obtain ⟨-, -, rfl⟩ := eq_nil_of_restColourings_le (P := []) (I := ∅) h' (by simp) h.2
    exact h'
  · obtain ⟨c, h1, hk, -⟩ := Fits.of_append (Joined.fits h')
    obtain rfl := eq_of_fits_virt h1
    simp [pos, inp] at hk
  · exfalso
    obtain ⟨cs', -, hr'⟩ := Joined.exists_reads h' (by simp) hr
    obtain ⟨x, hr'⟩ := (reads_min_succ (A := []) (p := 0) rfl).1 hr'
    obtain ⟨s, t, a, cs'', hs, -, rfl, hs', -⟩ := (reads_real (A := []) rfl).1 hr'
    obtain rfl : g.length = s := congrArg Prod.fst hs
    simp at hs'

/-- **The rest of a diagram is determined by its word** up to planar isotopies and virtual moves. -/
theorem IsRest.joined [DecidableEq ι] {n : ℕ} (hn : j + n = g.length) (hg : g.Nodup)
    (hs : ∀ l ∈ g, l.swap ∈ g) (hQ : Q.Nodup) (hT : ∀ x, x ∈ Q ↔ x.1 ∈ T)
    (hTl : ∀ t ∈ T, t < g.length)
    (hC : ∀ t l, g[t]? = some l → (t ∈ T ↔ j ≤ t ∧ arrowOf l ∉ C) ∧ (arrowOf l ∈ C → j ≤ t))
    (h : IsRest g j Q T C w) (h' : IsRest g j Q T C w') : Joined (Q.length + 1) 1 w w' := by
  induction n generalizing j Q T C w w' with
  | zero =>
    obtain rfl : j = g.length := hn
    obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
      have h1 := hTl t ht
      have h2 := ((hC t _ (List.getElem?_eq_getElem h1)).1.1 ht).1
      omega
    obtain rfl : Q = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (hT x).1 hx
    exact h.joined_nil.trans h'.joined_nil.symm
  | succ n ih =>
    have hj : j < g.length := by omega
    have hl := List.getElem?_eq_getElem hj
    by_cases hjT : j ∈ T
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem ((hT (j, false)).2 hjT)
      have h1 : (j, true) ∈ A ++ B := by
        have : (j, true) ∈ A ++ (j, false) :: B := (hT (j, true)).2 hjT
        simpa using this
      obtain ⟨A', B', hAB⟩ := List.append_of_mem h1
      have hp : (A ++ (j, false) :: B).Perm ((j, false) :: (j, true) :: (A' ++ B')) :=
        List.perm_middle.trans (.cons _ (hAB ▸ List.perm_middle))
      have hQ' := hp.nodup_iff.1 hQ
      rw [List.nodup_cons, List.nodup_cons] at hQ'
      have hjC : ∀ l, g[j]? = some l → arrowOf l ∉ C := fun l hl => ((hC j l hl).1.1 hjT).2
      obtain ⟨v, h1, h2⟩ := h.turn hQ hj hjC hAB
      obtain ⟨v', h1', h2'⟩ := h'.turn hQ hj hjC hAB
      have h3 := ih (j := j + 1) (Q := A' ++ B') (T := T.erase j) (by omega) hQ'.2.2 (fun x => ?_)
        (fun t ht => hTl t (Finset.mem_of_mem_erase ht)) (fun t l ht => ?_) h2 h2'
      · refine h1.trans (Joined.trans ?_ h1'.symm)
        have hl := hp.length_eq
        simp only [List.length_cons] at hl
        have h4 := h3.append_left (w := virt (List.range A.length) ++ (max A.length ::
          virt (List.range A'.length).reverse)) (a := (A ++ (j, false) :: B).length + 1)
            ((fits_virt (by simp; omega)).append ⟨by simp [pos, inp], ?_⟩)
        · simpa using h4
        · rw [show (A ++ (j, false) :: B).length + 1 - (max A.length).inp + (max A.length).out =
            (A' ++ B').length + 1 by rw [hl]; rfl]
          exact fits_virt (by simp; omega)
      · have h3 := (hp.mem_iff (a := x)).symm.trans (hT x)
        obtain ⟨d, u⟩ := x
        by_cases hd : d = j
        · subst hd
          refine iff_of_false ?_ (by simp)
          cases u
          exacts [fun h => hQ'.1 (List.mem_cons_of_mem _ h), hQ'.2.1]
        · simpa [hd] using h3
      · by_cases e : t = j
        · subst e
          exact ⟨by simp, fun h => absurd h (hjC l ht)⟩
        · obtain ⟨h3, h4⟩ := hC t l ht
          rw [Finset.mem_erase, h3]
          exact ⟨⟨fun h => ⟨by omega, h.2.2⟩, fun h => ⟨e, by omega, h.2⟩⟩, fun h => by
            have := h4 h
            omega⟩
    · obtain ⟨b, a, hb⟩ : ∃ (b : Bool) (a : ι × ℤˣ), g[j] = if b then .inl a else .inr a := by
        rcases g[j] with a | a
        exacts [⟨true, a, rfl⟩, ⟨false, a, rfl⟩]
      obtain ⟨t, ht⟩ : ∃ t : ℕ, g[t]? = some (if b then Sum.inr a else Sum.inl a) := by
        refine List.mem_iff_getElem?.1 ?_
        have := hs _ (List.getElem_mem hj)
        rw [hb] at this
        cases b <;> exact this
      obtain ⟨up, hup⟩ : ∃ up : Bool, a.2 = if b = up then 1 else -1 := by
        rcases Int.units_eq_one_or a.2 with h | h
        · exact ⟨b, by simp [h]⟩
        · exact ⟨!b, by simp [h]⟩
      rw [hb] at hl
      have hja : arrowOf (if b then Sum.inl a else Sum.inr a) = a := by cases b <;> rfl
      have hta : arrowOf (if b then Sum.inr a else Sum.inl a) = a := by cases b <;> rfl
      have ha : a ∈ C := by
        by_contra h
        exact hjT ((hC j _ hl).1.2 ⟨le_rfl, hja.symm ▸ h⟩)
      have htT : t ∉ T := fun h => ((hC t _ ht).1.1 h).2 (hta.symm ▸ ha)
      have htj : t ≠ j := by
        rintro rfl
        rw [hl] at ht
        cases b <;> simp at ht
      have hjt : j ≤ t := (hC t _ ht).2 (hta.symm ▸ ha)
      obtain ⟨v, h1, h2⟩ := h.pass hg hT hl ht hup hjT htT
      obtain ⟨v', h1', h2'⟩ := h'.pass hg hT hl ht hup hjT htT
      have h3 := ih (j := j + 1) (Q := (t, up) :: (t, !up) :: Q) (T := insert t T) (by omega)
        (by simp [hQ, hT, htT]) (fun x => ?_) (fun s hs => ?_) (fun s l hl' => ?_) h2 h2'
      · refine h1.trans (Joined.trans ?_ h1'.symm)
        exact h3.append_left (w := [min 1, cross 0 (some b), cross 0 none]) (a := Q.length + 1)
          (by simp [Fits, pos, inp, out])
      · obtain ⟨d, u⟩ := x
        by_cases hd : d = t
        · subst hd
          cases u <;> cases up <;> simp
        · simp [hd, hT]
      · obtain rfl | hs := Finset.mem_insert.1 hs
        · exact (List.getElem?_eq_some_iff.1 ht).1
        · exact hTl s hs
      · have hu : ∀ {i k : ℕ} {x}, g[i]? = some x → g[k]? = some x → i = k := fun h h' =>
          (List.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 hg).1 (h.trans h'.symm)
        by_cases h3 : arrowOf l = a
        · have h4 : s = t ∨ s = j := by
            obtain rfl | rfl : l = Sum.inl a ∨ l = Sum.inr a := by
              rcases l with c | c
              exacts [.inl (congrArg Sum.inl h3), .inr (congrArg Sum.inr h3)]
            all_goals cases b
            exacts [.inl (hu hl' ht), .inr (hu hl' hl), .inr (hu hl' hl), .inl (hu hl' ht)]
          rw [h3]
          obtain rfl | rfl := h4
          · simp
            omega
          · simp [htj.symm, hjT]
        · have h4 : s ≠ t := by
            rintro rfl
            exact h3 (Option.some_inj.1 (hl'.symm.trans ht) ▸ hta)
          have h5 : s ≠ j := by
            rintro rfl
            exact h3 (Option.some_inj.1 (hl'.symm.trans hl) ▸ hja)
          obtain ⟨h6, h7⟩ := hC s l hl'
          simp only [Finset.mem_insert, h4, false_or, Finset.mem_erase, h3, ne_eq,
            not_false_eq_true,
            true_and, h6]
          exact ⟨and_congr_left fun _ => by omega, fun h => by have := h7 h; omega⟩

end WKnot.PlanarSlice

namespace WKnot.PlanarDiagram

open PlanarSlice

variable {D D' : PlanarDiagram} {G : LongGaussDiagram}

/-- Diagrams with joined slices are joined by moves of diagrams. -/
theorem eqvGen_of_joined (h : Joined 1 1 D.slices D'.slices) :
    Relation.EqvGen (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l') D D' := by
  suffices key : ∀ w w', Relation.EqvGen (JoinStep 1 1) w w' → ∀ D D' : PlanarDiagram,
      D.slices = w → D'.slices = w' →
        Relation.EqvGen (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l') D D' from
    key _ _ h.2 D D' rfl rfl
  intro w w' h
  clear * - h
  induction h with
  | rel w w' h =>
    obtain ⟨-, -, u, v, l, l', h, rfl, rfl⟩ := h
    exact fun D D' h1 h2 => .rel _ _ ⟨u, v, l, l', h, h1, h2⟩
  | refl w =>
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
    exact .refl _
  | symm w w' _ ih => exact fun D D' h1 h2 => (ih D' D h2 h1).symm
  | trans w v w' h _ ih ih' =>
    rintro D D' rfl h2
    have h1 : Joined 1 1 D.slices v := ⟨D.fits, h⟩
    let E : PlanarDiagram := ⟨v, h1.fits, (h1.colourings_eq rfl).symm.trans D.colourings_eq⟩
    exact (ih D E rfl rfl).trans _ _ _ (ih' E D' rfl h2)

/-- **The Gauss diagram determines a planar diagram** up to planar isotopies and virtual moves. -/
theorem HasGaussDiagram.eqvGen (h : D.HasGaussDiagram G) (h' : D'.HasGaussDiagram G) :
    Relation.EqvGen (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l') D D' := by
  have hG := G.valid_word
  have key : ∀ {D : PlanarDiagram}, D.HasGaussDiagram G →
      IsRest G.word 0 [] ∅ (tails G.word).toFinset D.slices := fun {D} ⟨cs, hr, hcs⟩ =>
    ⟨⟨cs, by
      rw [List.toFinset_val, hG.nodup_tails.dedup]
      exact Multiset.coe_eq_coe.2 hcs, hr⟩, by simp [restColourings, D.colourings_eq]⟩
  refine eqvGen_of_joined (IsRest.joined (n := G.word.length) (Nat.zero_add _) hG.nodup
    (fun l hl => ?_) List.nodup_nil (by simp) (by simp) (fun t l hl => ?_) (key h) (key h'))
  · rcases l with a | a
    exacts [hG.inr_mem_iff.2 hl, hG.inr_mem_iff.1 hl]
  · have h1 := hG.mem_arrows_iff.1 (arrowOf_mem_arrows (List.mem_of_getElem? hl))
    simp [h1]

end WKnot.PlanarDiagram
