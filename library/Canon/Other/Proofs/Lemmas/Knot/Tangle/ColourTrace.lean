import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Numbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding

/-!
# Traces of colours through a word

A colouring of a word with any colours carries the colours of a line upwards: a crossing changes
two of them over, a minimum puts in one colour twice and a maximum takes out two that are equal.
In a closed diagram all colours are then those put in at the minima, so a bound on these is a
bound on the number of components of the drawn link.

## Main definitions

* `Canon.SlicedTangle.Traces`: the colours of two lines and of the minima between them.

## Main results

* `Canon.SlicedTangle.exists_traces`: every colouring of a word has a trace.
* `Canon.SlicedTangle.isComponentLabelled_of_colourings`: if all labels occur and every colouring
  of the shape takes the colours of `m` labels only, the labels are those of the components.
* `Canon.SlicedTangle.isComponentLabelled_of_traces`: if all labels occur and the colours of the
  minima of every trace are those of `m` labels, the labels are those of the components.
-/

noncomputable section

namespace Canon.SlicedTangle

universe u u'

variable {κ : Type u} {α : Type u'}

/-- The colours `S` on the line below a word and the colours `C` given at its minima, from the
lowest, lead to the colours `T` on the line above it. Only the shape of the word matters. -/
def Traces : List (Slice κ (NoCoupon κ)) → List α → List α → List α → Prop
  | [], S, T, C => S = T ∧ C = []
  | ⟨l, .crossing _ _ _, r⟩ :: w, S, T, C => S.length = l.length + 2 + r.length ∧
      Traces w (S.take l.length ++ ((S.drop l.length).take 2).reverse ++ S.drop (l.length + 2)) T C
  | ⟨l, .cup _, r⟩ :: w, S, T, C => S.length = l.length + r.length ∧ ∃ c C', C = c :: C' ∧
      Traces w (S.take l.length ++ [c, c] ++ S.drop l.length) T C'
  | ⟨l, .cap _, r⟩ :: w, S, T, C => S.length = l.length + 2 + r.length ∧
      ∃ c, (S.drop l.length).take 2 = [c, c] ∧
        Traces w (S.take l.length ++ S.drop (l.length + 2)) T C
  | ⟨_, .coupon box, _⟩ :: _, _, _, _ => nomatch box

theorem Traces.exists_of_append : ∀ {w w' : List (Slice κ (NoCoupon κ))} {S U C : List α},
    Traces (w ++ w') S U C →
      ∃ T C₁ C₂, Traces w S T C₁ ∧ Traces w' T U C₂ ∧ C = C₁ ++ C₂
  | [], _, S, _, C, h => ⟨S, [], C, ⟨rfl, rfl⟩, h, rfl⟩
  | ⟨_, .crossing _ _ _, _⟩ :: w, _, _, _, _, h => by
    obtain ⟨T, C₁, C₂, h₁, h₂, rfl⟩ := exists_of_append h.2
    exact ⟨T, C₁, C₂, ⟨h.1, h₁⟩, h₂, rfl⟩
  | ⟨_, .cup _, _⟩ :: w, _, _, _, _, h => by
    obtain ⟨hS, c, C', rfl, h⟩ := h
    obtain ⟨T, C₁, C₂, h₁, h₂, rfl⟩ := exists_of_append h
    exact ⟨T, c :: C₁, C₂, ⟨hS, c, C₁, rfl, h₁⟩, h₂, rfl⟩
  | ⟨_, .cap _, _⟩ :: w, _, _, _, _, h => by
    obtain ⟨hS, c, hc, h⟩ := h
    obtain ⟨T, C₁, C₂, h₁, h₂, rfl⟩ := exists_of_append h
    exact ⟨T, C₁, C₂, ⟨hS, c, hc, h₁⟩, h₂, rfl⟩
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _, _ => nomatch box

private theorem take_beside {L M R : List α} {k : ℕ} (hk : k ≤ M.length) :
    (L ++ (M ++ R)).take (L.length + k) = L ++ M.take k := by
  rw [List.take_length_add_append, List.take_append_of_le_length hk]

private theorem drop_beside {L M R : List α} {k : ℕ} (hk : k ≤ M.length) :
    (L ++ (M ++ R)).drop (L.length + k) = M.drop k ++ R := by
  rw [List.drop_length_add_append, List.drop_append_of_le_length hk]

/-- A trace of a word keeps the strands beside it. -/
theorem Traces.exists_of_whisker : ∀ {w : List (Slice κ (NoCoupon κ))}
    {l r : List (TangleEnd κ)} {L M R T C S : List α},
    Traces (w.map (Slice.whisker · l r)) S T C → S = L ++ (M ++ R) →
      L.length = l.length → R.length = r.length → ∃ N, Traces w M N C ∧ T = L ++ (N ++ R)
  | [], _, _, _, M, _, _, _, _, h, hS, _, _ => ⟨M, ⟨rfl, h.2⟩, h.1.symm.trans hS⟩
  | ⟨xl, .crossing _ _ _, xr⟩ :: w, l, r, L, M, R, T, C, _, h, rfl, hl, hr => by
    simp only [List.map_cons, Slice.whisker, Traces, List.length_append, ← hl] at h
    obtain ⟨hM, h⟩ := h
    have hM : M.length = xl.length + 2 + xr.length := by omega
    rw [take_beside (by omega), drop_beside (by omega), add_assoc, drop_beside (by omega),
      List.take_append_of_le_length (by simp; omega)] at h
    obtain ⟨N, hN, hT⟩ := exists_of_whisker (L := L)
      (M := M.take xl.length ++ ((M.drop xl.length).take 2).reverse ++ M.drop (xl.length + 2))
      (R := R) h (by simp) hl hr
    exact ⟨N, ⟨hM, hN⟩, hT⟩
  | ⟨xl, .cup _, xr⟩ :: w, l, r, L, M, R, T, C, _, h, rfl, hl, hr => by
    simp only [List.map_cons, Slice.whisker, Traces, List.length_append, ← hl] at h
    obtain ⟨hM, c, C', rfl, h⟩ := h
    have hM : M.length = xl.length + xr.length := by omega
    rw [take_beside (by omega), drop_beside (by omega)] at h
    obtain ⟨N, hN, hT⟩ := exists_of_whisker (L := L)
      (M := M.take xl.length ++ [c, c] ++ M.drop xl.length) (R := R)
      h (by simp) hl hr
    exact ⟨N, ⟨hM, c, C', rfl, hN⟩, hT⟩
  | ⟨xl, .cap _, xr⟩ :: w, l, r, L, M, R, T, C, _, h, rfl, hl, hr => by
    simp only [List.map_cons, Slice.whisker, Traces, List.length_append, ← hl] at h
    obtain ⟨hM, c, hc, h⟩ := h
    have hM : M.length = xl.length + 2 + xr.length := by omega
    rw [drop_beside (by omega), List.take_append_of_le_length (by simp; omega)] at hc
    rw [take_beside (by omega), add_assoc, drop_beside (by omega)] at h
    obtain ⟨N, hN, hT⟩ := exists_of_whisker (L := L)
      (M := M.take xl.length ++ M.drop (xl.length + 2)) (R := R)
      h (by simp) hl hr
    exact ⟨N, ⟨hM, c, hc, hN⟩, hT⟩
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _, _, _, _, _, _, _, _, _ => nomatch box

/-- The lines of a trace are as long as those of the word. -/
theorem Traces.length_eq : ∀ {w : List (Slice κ (NoCoupon κ))} {s t : List (TangleEnd κ)}
    {S T C : List α}, IsPath s w t → Traces w S T C → S.length = s.length → T.length = t.length
  | [], _, _, _, _, _, hp, h, hS => by rw [← h.1, hS, show _ = _ from hp]
  | ⟨l, .crossing _ _ _, r⟩ :: w, _, _, _, _, _, ⟨hs, hp⟩, ⟨hS, h⟩, _ =>
    length_eq hp h (by simp [Slice.tgt, Generator.tgt]; omega)
  | ⟨l, .cup _, r⟩ :: w, _, _, _, _, _, ⟨hs, hp⟩, ⟨hS, _, _, _, h⟩, _ =>
    length_eq hp h (by simp [Slice.tgt, Generator.tgt]; omega)
  | ⟨l, .cap _, r⟩ :: w, _, _, _, _, _, ⟨hs, hp⟩, ⟨hS, _, _, h⟩, _ =>
    length_eq hp h (by simp [Slice.tgt, Generator.tgt]; omega)
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _, _, _, _, _ => nomatch box

/-- A strand passing a bundle goes to its other side. -/
theorem Traces.eq_of_passRight (x : TangleEnd κ) (o : Bool) :
    ∀ {t : List (TangleEnd κ)} {a : α} {B T C : List α},
      Traces (passRight x o t) (a :: B) T C → B.length = t.length → T = B ++ [a] ∧ C = []
  | [], a, B, T, C, h, hB => by
    obtain rfl := List.length_eq_zero_iff.1 hB
    exact ⟨h.1.symm, h.2⟩
  | y :: t, a, [], T, C, h, hB => by simp at hB
  | y :: t, a, b :: B, T, C, h, hB => by
    obtain ⟨-, h⟩ := h
    obtain ⟨N, hN, rfl⟩ := exists_of_whisker (L := [b]) (M := a :: B) (R := [])
      h (by simp) rfl rfl
    obtain ⟨rfl, rfl⟩ := eq_of_passRight x o hN (by simpa using hB)
    exact ⟨by simp, rfl⟩

/-- Two bundles crossing change places. -/
theorem Traces.eq_of_braidWord (o : Bool) : ∀ {s t : List (TangleEnd κ)} {A B T C : List α},
    Traces (braidWord o s t) (A ++ B) T C → A.length = s.length → B.length = t.length →
      T = B ++ A ∧ C = []
  | [], t, A, B, T, C, h, hA, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hA
    exact ⟨by simpa using h.1.symm, h.2⟩
  | x :: s, t, [], B, T, C, h, hA, _ => by simp at hA
  | x :: s, t, a :: A, B, T, C, h, hA, hB => by
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := exists_of_append h
    obtain ⟨N, hN, rfl⟩ := exists_of_whisker (L := [a]) (M := A ++ B) (R := [])
      h₁ (by simp) rfl rfl
    obtain ⟨rfl, rfl⟩ := eq_of_braidWord o hN (by simpa using hA) hB
    obtain ⟨N', hN', rfl⟩ := exists_of_whisker (L := []) (M := a :: B) (R := A)
      h₂ (by simp) rfl (by simpa using hA)
    obtain ⟨rfl, rfl⟩ := eq_of_passRight x o hN' hB
    exact ⟨by simp, rfl⟩

/-- Every colouring of the shape of a word has a trace, and all its colours are those of the
bottom line and of the minima. -/
theorem exists_traces : ∀ {w : List (Slice κ (NoCoupon κ))} {v : List (Slice α (NoCoupon α))}
    {S T : List (TangleEnd α)}, IsPath S v T →
    recolour (fun _ => ()) v = recolour (fun _ => ()) w →
    ∃ C, Traces w (S.map Prod.fst) (T.map Prod.fst) C ∧
      ∀ x ∈ v, ∀ e ∈ x.src ++ x.tgt, e.1 ∈ S.map Prod.fst ++ C
  | [], v, S, T, hp, hv => by
    obtain rfl := List.map_eq_nil_iff.1 hv
    exact ⟨[], ⟨congrArg _ (show S = T from hp), rfl⟩, fun x hx => by simp at hx⟩
  | ⟨l, g, r⟩ :: w, v, S, T, hp, hv => by
    obtain ⟨x, v, rfl, hx, hv⟩ := List.map_eq_cons_iff.1 hv
    obtain ⟨hs, hp⟩ := hp
    obtain ⟨C, hC, hcol⟩ := exists_traces hp hv
    subst hs
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      obtain ⟨l', a', b', r', rfl, hl, -, -, hr⟩ :=
        exists_of_colourStrands_eq_crossing (f := fun _ : α => ()) hx
      have hl := congrArg List.length hl
      have hr := congrArg List.length hr
      simp only [List.length_map] at hl hr
      refine ⟨C, ⟨by simp [Slice.src, Generator.src]; omega, ?_⟩, ?_⟩
      · simpa [Slice.src, Slice.tgt, Generator.src, Generator.tgt, ← hl, List.drop_append,
          List.drop_of_length_le] using hC
      · intro y hy e he
        rcases List.mem_cons.1 hy with rfl | hy
        · refine List.mem_append_left _ (List.mem_map.2 ⟨e, ?_, rfl⟩)
          simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at he ⊢
          tauto
        · have := hcol y hy e he
          simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at this ⊢
          tauto
    | cup a =>
      obtain ⟨l', a', r', rfl, hl, -, hr⟩ :=
        exists_of_colourStrands_eq_cup (f := fun _ : α => ()) hx
      have hl := congrArg List.length hl
      have hr := congrArg List.length hr
      simp only [List.length_map] at hl hr
      refine ⟨a'.1 :: C, ⟨by simp [Slice.src, Generator.src]; omega, a'.1, C, rfl, ?_⟩, ?_⟩
      · simpa [Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip, ← hl,
          List.drop_append] using hC
      · intro y hy e he
        rcases List.mem_cons.1 hy with rfl | hy
        · have he : e.1 = a'.1 ∨ e ∈ l' ++ r' := by
            simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] at he ⊢
            rcases he with he | he | he | rfl | rfl | he <;> simp [*]
          rcases he with he | he
          · simp [he]
          · exact List.mem_append_left _
              (List.mem_map.2 ⟨e, by simpa [Slice.src, Generator.src] using he, rfl⟩)
        · have := hcol y hy e he
          simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] at this ⊢
          tauto
    | cap a =>
      obtain ⟨l', a', r', rfl, hl, -, hr⟩ :=
        exists_of_colourStrands_eq_cap (f := fun _ : α => ()) hx
      have hl := congrArg List.length hl
      have hr := congrArg List.length hr
      simp only [List.length_map] at hl hr
      refine ⟨C, ⟨by simp [Slice.src, Generator.src]; omega, a'.1, ?_, ?_⟩, ?_⟩
      · simp [Slice.src, Generator.src, TangleEnd.flip, ← hl]
      · simpa [Slice.src, Slice.tgt, Generator.src, Generator.tgt, ← hl, List.drop_append,
          List.drop_of_length_le] using hC
      · intro y hy e he
        rcases List.mem_cons.1 hy with rfl | hy
        · refine List.mem_append_left _ (List.mem_map.2 ⟨e, ?_, rfl⟩)
          simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at he ⊢
          tauto
        · have := hcol y hy e he
          simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at this ⊢
          tauto

/-- If every label of a closed diagram occurs and, however its shape is coloured, the colours are
those of `m` labels, then the labels are those of the components. -/
theorem isComponentLabelled_of_colourings {m : ℕ}
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [])
    (hocc : ∀ i, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i)
    (h : ∀ {α : Type} [Nonempty α] {v : List (Slice α (NoCoupon α))}, IsPath [] v [] →
      recolour (fun _ => ()) v = recolour (fun _ => ()) d.slices →
      ∃ g : Fin m → α, ∀ x ∈ v, ∀ e ∈ x.src ++ x.tgt, e.1 ∈ Set.range g) :
    d.IsComponentLabelled := by
  refine ⟨le_antisymm ?_ ?_, hocc⟩
  · let d₀ : SlicedTangle Unit (NoCoupon Unit) [] [] := d.colourStrands fun _ => ()
    let D := d₀.linkDiagram
    have hn : D.numComponents = d.linkDiagram.numComponents :=
      numComponents_linkDiagram_colourStrands _ d
    obtain ⟨d₁, hd₁, hlab, hfree⟩ := exists_redirect_eq d₀
      (fun x => some (D.componentOf x)) (fun j => some (Sum.inr j))
      (fun x => congrArg some (D.componentOf_edge x)) (fun c q => congrArg some
        (D.componentOf_opposite (c, q)))
    rw [← colourStrands_eq_redirect] at hd₁
    obtain ⟨g, hg⟩ := h d₁.isPath (congrArg SlicedTangle.slices hd₁)
    have hocc₁ : ∀ p : D.Component, ∃ i, g i = some p := by
      intro p
      suffices hp : ∃ x ∈ d₁.slices, ∃ e ∈ x.src ++ x.tgt, e.1 = some p by
        obtain ⟨x, hx, e, he, hp⟩ := hp
        exact hp ▸ hg x hx e he
      rcases p with ⟨S, hS⟩ | j
      · obtain ⟨⟨c, q⟩, -, rfl⟩ := Finset.mem_image.1 hS
        obtain ⟨⟨l, y, r⟩, hx, hy⟩ :=
          List.mem_filterMap.1 (List.mem_of_getElem? (hlab c))
        have hop : ∀ q, D.componentOf (c, q + 2) = D.componentOf (c, q) := fun q =>
          D.componentOf_opposite (c, q)
        refine ⟨_, hx, ?_⟩
        cases y with
        | coupon box => exact nomatch box
        | cup a | cap a => cases hy
        | crossing a b o =>
          have hq : D.componentOf (c, q) = D.componentOf (c, 1) ∨
              D.componentOf (c, q) = D.componentOf (c, 0) := by
            fin_cases q
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact Or.inr (hop 0)
            · exact Or.inl (hop 1)
          cases o <;> simp [Slice.crossingLabels] at hy <;> obtain ⟨ha, hb⟩ := hy <;>
            rcases hq with hq | hq <;>
            first
              | exact ⟨a, by simp [Slice.src, Generator.src], ha.trans (congrArg some hq.symm)⟩
              | exact ⟨b, by simp [Slice.src, Generator.src], ha.trans (congrArg some hq.symm)⟩
              | exact ⟨a, by simp [Slice.src, Generator.src], hb.trans (congrArg some hq.symm)⟩
              | exact ⟨b, by simp [Slice.src, Generator.src], hb.trans (congrArg some hq.symm)⟩
      · exact hfree j
    choose i hi using hocc₁
    calc d.linkDiagram.numComponents = Fintype.card D.Component := by
          rw [LinkDiagram.card_component]; exact hn.symm
      _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective i fun p q hpq =>
          Option.some.inj ((hi p).symm.trans ((congrArg g hpq).trans (hi q)))
      _ = m := Fintype.card_fin m
  · obtain ⟨i, -, hcol, -⟩ := d.exists_colouredValue
    let := i
    obtain ⟨φ, hφ⟩ := d.linkDiagram.exists_componentColour
    calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ ≤ Fintype.card d.linkDiagram.Component := Fintype.card_le_of_surjective φ fun j => by
          obtain ⟨x, hx, a, ha, rfl⟩ := hocc j
          exact hφ _ (hcol x hx a ha)
      _ = _ := LinkDiagram.card_component _

/-- If every label of a closed diagram occurs and, whatever the colours, those of the minima of
a trace are the colours of `m` labels, then the labels are those of the components. -/
theorem isComponentLabelled_of_traces {m : ℕ}
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [])
    (hocc : ∀ i, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i)
    (h : ∀ {α : Type} [Nonempty α] {C : List α}, Traces d.slices [] [] C →
      ∃ g : Fin m → α, ∀ c ∈ C, c ∈ Set.range g) :
    d.IsComponentLabelled :=
  isComponentLabelled_of_colourings d hocc fun hv e => by
    obtain ⟨C, hC, hcol⟩ := exists_traces (w := d.slices) hv e
    obtain ⟨g, hg⟩ := h hC
    exact ⟨g, fun x hx e he => hg _ (by simpa using hcol x hx e he)⟩

end Canon.SlicedTangle
