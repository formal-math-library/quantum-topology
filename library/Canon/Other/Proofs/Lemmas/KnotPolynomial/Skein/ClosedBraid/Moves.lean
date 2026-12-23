import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Moves
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Slide

/-!
# The skein value of closed braids

The skein relation at the top letter, the relations between letters, stabilisation and cyclic
rotation of the word.
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup SkeinState

variable {n : ℕ}

/-- The letters of a longer word are the first letter and the others moved up by one place. -/
lemma letters_cons (a : Fin (n - 1) × Bool) (w : BraidWord n) :
    letters (a :: w) = ((0, a.1) : Fin (w.length + 1) × Fin (n - 1)) ::
      w.letters.map (Prod.map Fin.succ id) := by
  simp [letters, List.finRange_succ, Function.comp_def]

/-- A label outside the range of a relabelling is no label of the relabelled letters. -/
lemma notMem_map_succ (w : BraidWord n) {k : ℕ} {f : Fin w.length → Fin k} {y : Fin k}
    (h : ∀ c, f c ≠ y) : y ∉ ((w.letters.map (Prod.map f (id : Fin (n - 1) → _))).map Prod.fst) :=
  by simp [List.mem_map, letters, h]

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R}
  (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

/-- Extra crossings and markers that lie on the strands just below the markers on top do not
change the skein value: `strand p` lists the extra visits in position `p`. -/
theorem eq_skeinValue_of_strands (w : BraidWord n) {Y : Type*} [DecidableEq Y] [Finite Y]
    {n' m : ℕ} {f : Fin w.length → Y} (hf : Function.Injective f) {P : Fin n → Fin n'}
    (hP : Function.Injective P) {G : Fin (n - 1) → Fin (n' - 1)}
    (hl : ∀ i, left (G i) = P (left i)) (hr : ∀ i, right (G i) = P (right i))
    {σ : Equiv.Perm ((Y ⊕ Fin n') × Bool)}
    {F : Equiv.Perm ((Y ⊕ Fin n') × Bool) → Finset (Y ⊕ Fin n') → (Y ⊕ Fin n' → Bool) → R}
    (hF : IsSkeinFunction v z g m F) (hm : w.length ≤ m) {o : Y ⊕ Fin n' → Bool}
    (ho : ∀ c, o (.inl (f c)) = !(w.get c).2) (strand : Fin n → List ((Y ⊕ Fin n') × Bool))
    (hfix : ∀ u : (Fin w.length ⊕ Fin n) × Bool, (∀ p, u ≠ (.inr p, true)) →
      σ (Prod.map (Sum.map f P) id u) =
        closedPerm (w.letters.map (Prod.map f G)) (Prod.map (Sum.map f P) id u))
    (hpath : ∀ p, IsPath σ (σ (.inr (P p), true)) (strand p)
      (closedPerm (w.letters.map (Prod.map f G)) (.inr (P p), true)))
    (hav : ∀ p, ∀ a ∈ strand p, a.1 ∉ Set.range (Sum.map f P))
    (hcover : ∀ a, a.1 ∈ Set.range (Sum.map f P) ∨ ∃ p, a ∈ strand p) :
    IsReturn σ (closedPerm w.letters) (Sum.map f P) ∧
      F σ ((Finset.univ.map .inl).map ⟨Sum.map f P, hf.sumMap hP⟩) o =
        w.closureDiagram.skeinValue hg := by
  have hmap := closedPerm_map hf hP hl hr w.letters
  have hpath' : ∀ p, IsPath σ (σ (.inr (P p), true)) (strand p)
      (Prod.map (Sum.map f P) id (closedPerm w.letters (.inr p, true))) := fun p =>
    hmap (.inr p, true) ▸ hpath p
  have hret : IsReturn σ (closedPerm w.letters) (Sum.map f P) := by
    intro u
    by_cases h : ∃ p, u = (.inr p, true)
    · obtain ⟨p, rfl⟩ := h
      exact ⟨_, hpath' p, hav p⟩
    · exact ⟨[], (hfix u (not_exists.1 h)).trans (hmap u), by simp⟩
  refine ⟨hret, w.eq_skeinValue_of_isReturn hg hF (hf.sumMap hP) hm hret (fun a => ?_) ho⟩
  rcases hcover a with ⟨x, hx⟩ | ⟨p, ha⟩
  · exact ⟨(x, a.2), [], Prod.ext hx.symm rfl, by simp⟩
  · obtain ⟨l₁, l₂, hl₁₂⟩ := List.append_of_mem ha
    obtain ⟨b, -, hb⟩ := isPath_append.1 (hl₁₂ ▸ hpath' p)
    obtain rfl := hb.1
    exact ⟨_, a :: l₂, hb, fun c hc => hav p c (hl₁₂ ▸ List.mem_append_right l₁ hc)⟩

/-- The skein relation at the top letter. -/
theorem skeinValue_closureDiagram_skein (i : Fin (n - 1)) (w : BraidWord n) :
    (↑v⁻¹ : R) * (closureDiagram ((i, true) :: w)).skeinValue hg -
        v * (closureDiagram ((i, false) :: w)).skeinValue hg =
      z * w.closureDiagram.skeinValue hg := by
  classical
  obtain ⟨F, hF⟩ := exists_isSkeinFunction (X := Fin (w.length + 1) ⊕ Fin n) hg (w.length + 1)
  set l : List (Fin (w.length + 1) × Fin (n - 1)) := (0, i) ::
    w.letters.map (Prod.map Fin.succ id) with hl
  let o : Fin (w.length + 1) ⊕ Fin n → Bool :=
    Sum.elim (Fin.cases false fun c => !(w.get c).2) fun _ => false
  have hval : ∀ b, F (closedPerm l) (Finset.univ.map .inl)
      (Sum.elim (Fin.cases (!b) fun c => !(w.get c).2) fun _ => false) =
      (closureDiagram ((i, b) :: w)).skeinValue hg := fun b =>
    skeinValue_closureDiagram_eq ((i, b) :: w) hg hF (Equiv.refl _) le_rfl
      (by rw [letters_cons]; simp [hl]) fun c => by
        refine Fin.cases ?_ (fun c => ?_) c <;> simp
  have hflat : IsFlat (closedPerm l) (Finset.univ.map .inl) := by
    have h := isFlat_closedPerm_letters ((i, true) :: w)
    rw [letters_cons] at h
    exact h
  have hsk := hF.skein _ _ hflat (by simp) (.inl 0) (by simp) o (by simp [o])
  have hswitch : switchAt o (.inl 0) =
      Sum.elim (Fin.cases (!false) fun c => !(w.get c).2) fun _ => false := by
    refine funext fun x => ?_
    rcases eq_or_ne x (.inl 0) with rfl | hx
    · simp [o]
    rw [switchAt_apply_of_ne hx]
    rcases x with c | p
    · obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (fun h : c = 0 => hx (h ▸ rfl))
      simp [o]
    · rfl
  have hy : ∀ c : Fin w.length, c.succ ≠ (0 : Fin (w.length + 1)) := Fin.succ_ne_zero
  have h₀ : F (smoothPerm (closedPerm l) (.inl 0)) ((Finset.univ.map .inl).erase (.inl 0)) o =
      w.closureDiagram.skeinValue hg := by
    set σ := smoothPerm (closedPerm l) (.inl 0) with hσdef
    have hτ : ∀ b, closedPerm (w.letters.map (Prod.map Fin.succ id)) (.inl 0, b) =
        ((.inl 0, b) : (Fin (w.length + 1) ⊕ Fin n) × Bool) :=
      closedPerm_apply_of_notMem (notMem_map_succ w Fin.succ_ne_zero)
    have hS : (Finset.univ.map (.inl : Fin w.length ↪ Fin w.length ⊕ Fin n)).map
        ⟨Sum.map Fin.succ id, (Fin.succ_injective _).sumMap Function.injective_id⟩ =
        (Finset.univ.map (.inl : Fin (w.length + 1) ↪ Fin (w.length + 1) ⊕ Fin n)).erase
          (.inl 0) := by
      ext (c | p)
      · refine Fin.cases ?_ (fun c => ?_) c <;> simp
      · simp
    rw [← hS]
    refine (eq_skeinValue_of_strands hg w (Fin.succ_injective _) Function.injective_id (G := id)
      (fun _ => rfl) (fun _ => rfl) hF (by omega) (fun c => by simp [o])
      (fun p => if p = left i then [(.inl 0, true)]
        else if p = right i then [(.inl 0, false)] else [])
      (fun u hu => ?_) (fun p => ?_) (fun p a ha => ?_) fun a => ?_).2
    · rw [hσdef, smoothPerm_closedPerm_cons, Equiv.Perm.mul_apply]
      rcases u with ⟨c | p, _ | _⟩ <;> simp_all [Equiv.swap_apply_def]
    · rw [hσdef, smoothPerm_closedPerm_cons]
      rcases eq_or_ne p (left i) with rfl | h₁
      · simp [IsPath, hτ, Equiv.swap_apply_def, left, right]
      rcases eq_or_ne p (right i) with rfl | h₂
      · simp [IsPath, hτ, Equiv.swap_apply_def, left, right, Fin.ext_iff]
      simp [IsPath, h₁, h₂, Equiv.swap_apply_def]
    · split_ifs at ha <;> simp_all
    · rcases a with ⟨c | p, b⟩
      · refine Fin.cases (Or.inr ?_) (fun c => Or.inl ⟨.inl c, rfl⟩) c
        cases b
        exacts [⟨right i, by simp [(left_ne_right i).symm]⟩, ⟨left i, by simp⟩]
      · exact Or.inl ⟨.inr p, rfl⟩
  rw [hswitch, hval false, smoothTerm, h₀] at hsk
  rw [show o = Sum.elim (Fin.cases (!true) fun c => !(w.get c).2) fun _ => false from rfl,
    hval true] at hsk
  simpa [sub_eq_add_neg] using hsk

/-- A letter below its inverse is cancelled. -/
theorem skeinValue_closureDiagram_cancel (i : Fin (n - 1)) (w : BraidWord n) :
    (closureDiagram ((i, false) :: (i, true) :: w)).skeinValue hg =
      w.closureDiagram.skeinValue hg := by
  classical
  let f : Fin w.length → Fin (w.length + 1 + 1) := fun c => c.succ.succ
  have hf : Function.Injective f := (Fin.succ_injective _).comp (Fin.succ_injective _)
  obtain ⟨F, hF⟩ :=
    exists_isSkeinFunction (X := Fin (w.length + 1 + 1) ⊕ Fin n) hg (w.length + 1 + 1)
  set l : List (Fin (w.length + 1 + 1) × Fin (n - 1)) :=
    (0, i) :: (1, i) :: w.letters.map (Prod.map f id) with hl
  have hletters : letters ((i, false) :: (i, true) :: w) = l := by
    rw [letters_cons, letters_cons]
    simp [hl, f, Function.comp_def]
  let o : Fin (w.length + 1 + 1) ⊕ Fin n → Bool :=
    Sum.elim (fun c => !(((i, false) :: (i, true) :: w).get c).2) fun _ => false
  have hτ : ∀ c : Fin (w.length + 1 + 1), (c : ℕ) < 2 → ∀ b,
      closedPerm (w.letters.map (Prod.map f id)) (.inl c, b) = (.inl c, b) := fun c hc =>
    closedPerm_apply_of_notMem <| notMem_map_succ w fun d hd => by
      simp [← hd, f] at hc
  obtain ⟨hret, hval⟩ := eq_skeinValue_of_strands hg w hf Function.injective_id (G := id)
    (fun _ => rfl) (fun _ => rfl) (σ := closedPerm l) hF (by omega) (o := o)
    (fun c => by simp [o, f])
    (fun p => if p = left i then [(.inl 0, true), (.inl 1, false)]
      else if p = right i then [(.inl 0, false), (.inl 1, true)] else [])
    (fun u hu => by
      rcases u with ⟨c | p, _ | _⟩ <;>
        simp_all [l, closedPerm, insertPerm, f, Equiv.swap_apply_def, Fin.ext_iff])
    (fun p => by
      have h₀ := hτ 0 (by simp)
      have h₁ := hτ 1 (by simp)
      rcases eq_or_ne p (left i) with rfl | hp
      · simp [IsPath, l, closedPerm, insertPerm, Equiv.swap_apply_def, left, right, Fin.ext_iff,
          h₀, h₁]
      rcases eq_or_ne p (right i) with rfl | hp'
      · simp [IsPath, l, closedPerm, insertPerm, Equiv.swap_apply_def, left, right, Fin.ext_iff,
          h₀, h₁]
      simp [IsPath, l, closedPerm, insertPerm, hp, hp', Equiv.swap_apply_def])
    (fun p a ha => by split_ifs at ha <;> simp [f] at ha ⊢ <;> aesop (add simp Fin.ext_iff))
    (fun a => by
      rcases a with ⟨c | p, b⟩
      · refine Fin.cases (Or.inr ?_) (fun c => Fin.cases (Or.inr ?_)
          (fun c => Or.inl ⟨.inl c, rfl⟩) c) c
        · cases b
          exacts [⟨right i, by simp [(left_ne_right i).symm]⟩, ⟨left i, by simp⟩]
        · cases b
          exacts [⟨left i, by simp⟩, ⟨right i, by simp [(left_ne_right i).symm]⟩]
      · exact Or.inl ⟨.inr p, rfl⟩)
  rw [← hval, ← skeinValue_closureDiagram_eq ((i, false) :: (i, true) :: w) hg hF (Equiv.refl _)
    le_rfl (l := l) (o := o) (by simp [hletters]) (fun c => rfl)]
  have hflat : IsFlat (closedPerm l) (Finset.univ.map .inl) :=
    hletters ▸ isFlat_closedPerm_letters ((i, false) :: (i, true) :: w)
  refine hF.eq_deaden hflat (IsFlat.of_isReturn hret _ w.isFlat_closedPerm_letters) ?_ (by simp)
    fun σ' hσ' => ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hy
    simp
  refine exists_isAscending_of_isPath (l := [(.inl 0, false), (.inl 1, true)])
    (v := (.inl 0, false)) ⟨rfl, ?_, rfl⟩ (by simp) ?_ ?_
  · rw [hσ' _ (by simp [f, Fin.ext_iff])]
    simp [l, closedPerm, insertPerm, Equiv.swap_apply_def, left, right, Fin.ext_iff,
      hτ 1 (by simp)]
  · intro x hx
    simp at hx
    obtain ⟨⟨c, rfl⟩, hc⟩ := hx
    refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun c => ?_) c) c hc <;> simp [o, f]
  · simp [o]

/-- Far-apart top letters of positive sign may change places. -/
theorem skeinValue_closureDiagram_comm {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 < j)
    (w : BraidWord n) :
    (closureDiagram ((i, true) :: (j, true) :: w)).skeinValue hg =
      (closureDiagram ((j, true) :: (i, true) :: w)).skeinValue hg := by
  classical
  obtain ⟨F, hF⟩ :=
    exists_isSkeinFunction (X := Fin (w.length + 1 + 1) ⊕ Fin n) hg (w.length + 1 + 1)
  let o : Fin (w.length + 1 + 1) ⊕ Fin n → Bool :=
    Sum.elim (fun c => !(((i, true) :: (j, true) :: w).get c).2) fun _ => false
  rw [← skeinValue_closureDiagram_eq ((i, true) :: (j, true) :: w) hg hF (Equiv.refl _) le_rfl
      rfl (o := o) (fun c => rfl),
    ← skeinValue_closureDiagram_eq ((j, true) :: (i, true) :: w) hg hF (Equiv.swap 0 1) le_rfl
      rfl (o := o) (fun c => ?_)]
  · congr 1
    rw [letters_cons, letters_cons, letters_cons, letters_cons]
    have hswap : ∀ c : Fin w.length, Equiv.swap (0 : Fin (w.length + 1 + 1)) 1 c.succ.succ =
        c.succ.succ := fun c => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Fin.ext_iff])
    simp only [List.map_cons, List.map_map, Function.comp_def, Prod.map, Equiv.coe_refl, id,
      hswap, Equiv.swap_apply_left, Fin.succ_zero_eq_one, Equiv.swap_apply_right, closedPerm,
      mul_assoc]
    rw [insertPerm_comm (n := n) (a := ((0 : Fin (w.length + 1 + 1)), i))
      (a' := ((1 : Fin (w.length + 1 + 1)), j)) (by simp) hij]
  · refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun c => ?_) c) c
    · simp [o]
    · simp [o]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Fin.ext_iff])]
      simp [o]

/-- The braid relation at the top, between positive letters. -/
theorem skeinValue_closureDiagram_braid {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    (w : BraidWord n) :
    (closureDiagram ((i, true) :: (j, true) :: (i, true) :: w)).skeinValue hg =
      (closureDiagram ((j, true) :: (i, true) :: (j, true) :: w)).skeinValue hg := by
  classical
  obtain ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂⟩ : ∃ y₀ y₁ y₂ : (Fin (w.length + 1 + 1 + 1)),
      (y₀ : ℕ) = 0 ∧ (y₁ : ℕ) = 1 ∧ (y₂ : ℕ) = 2 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, rfl, rfl, rfl⟩
  obtain ⟨F, hF⟩ := exists_isSkeinFunction (X := (Fin (w.length + 1 + 1 + 1)) ⊕ Fin n) hg
      (w.length + 1 + 1 + 1)
  let o : (Fin (w.length + 1 + 1 + 1)) ⊕ Fin n → Bool :=
    Sum.elim (fun c => !(((i, true) :: (j, true) :: (i, true) :: w).get c).2) fun _ => false
  have hne : (.inl y₂ : (Fin (w.length + 1 + 1 + 1)) ⊕ Fin n) ≠ .inl y₁ ∧
      (.inl y₁ : (Fin (w.length + 1 + 1 + 1)) ⊕ Fin n) ≠ .inl y₀ ∧
      (.inl y₀ : (Fin (w.length + 1 + 1 + 1)) ⊕ Fin n) ≠ .inl y₂ := by
    simp [Fin.ext_iff, hy₀, hy₁, hy₂]
  have ho : o (.inl y₀) = false ∧ o (.inl y₁) = false ∧ o (.inl y₂) = false := by
    simp [o, hy₀, hy₁, hy₂]
  let f : Fin w.length → (Fin (w.length + 1 + 1 + 1)) := fun c => c.succ.succ.succ
  set l : List ((Fin (w.length + 1 + 1 + 1)) × Fin (n - 1)) :=
    (y₀, i) :: (y₁, j) :: (y₂, i) :: w.letters.map (Prod.map f id) with hl
  set l' : List ((Fin (w.length + 1 + 1 + 1)) × Fin (n - 1)) :=
    (y₂, j) :: (y₁, i) :: (y₀, j) :: w.letters.map (Prod.map f id) with hl'
  have hswap : ∀ c, Equiv.swap y₀ y₂ (f c) = f c := fun c =>
    Equiv.swap_apply_of_ne_of_ne (by simp [f, Fin.ext_iff, hy₀]) (by simp [f, Fin.ext_iff, hy₂])
  have e₀ : (0 : Fin (w.length + 1 + 1 + 1)) = y₀ := Fin.ext hy₀.symm
  have e₁ : (0 : Fin (w.length + 1 + 1)).succ = y₁ := Fin.ext hy₁.symm
  have e₂ : (0 : Fin (w.length + 1)).succ.succ = y₂ := Fin.ext hy₂.symm
  have h₁ : l = (letters ((i, true) :: (j, true) :: (i, true) :: w)).map
      (Prod.map (Equiv.refl (Fin (w.length + 1 + 1 + 1))) id) := by
    rw [letters_cons, letters_cons, letters_cons]
    simp only [List.map_cons, List.map_map, Function.comp_def, Prod.map, id, Equiv.refl_apply,
      e₀, e₁, e₂]
    rfl
  have h₂ : l' = (letters ((j, true) :: (i, true) :: (j, true) :: w)).map
      (Prod.map (Equiv.swap y₀ y₂) id) := by
    rw [letters_cons, letters_cons, letters_cons]
    simp only [List.map_cons, List.map_map, Function.comp_def, Prod.map, id, e₀, e₁, e₂,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, hy₀, hy₁])
      (by simp [Fin.ext_iff, hy₁, hy₂] : y₁ ≠ y₂)]
    exact congrArg (_ :: _ :: _ :: ·) (List.map_congr_left fun a _ =>
      Prod.ext (hswap a.1).symm rfl)
  have ho' : ∀ c : (Fin (w.length + 1 + 1 + 1)), o (.inl (Equiv.swap y₀ y₂ c)) =
      !(((j, true) :: (i, true) :: (j, true) :: w).get c).2 := by
    intro c
    refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun c => Fin.cases ?_ (fun c => ?_) c) c) c
    · rw [e₀, Equiv.swap_apply_left, ho.2.2]
      simp [hy₀]
    · rw [e₁, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, hy₀, hy₁])
        (by simp [Fin.ext_iff, hy₁, hy₂] : y₁ ≠ y₂), ho.2.1]
      simp [hy₁]
    · rw [e₂, Equiv.swap_apply_right, ho.1]
      simp [hy₂]
    · rw [show c.succ.succ.succ = f c from rfl, hswap]
      simp [o, f]
  rw [← skeinValue_closureDiagram_eq ((i, true) :: (j, true) :: (i, true) :: w) hg hF
      (Equiv.refl (Fin (w.length + 1 + 1 + 1))) le_rfl h₁ (o := o) (fun c => rfl),
    ← skeinValue_closureDiagram_eq ((j, true) :: (i, true) :: (j, true) :: w) hg hF
      (Equiv.swap y₀ y₂) le_rfl h₂ (o := o) ho']
  have hflat : ∀ (w' : BraidWord n) (e : Fin w'.length ≃ (Fin (w.length + 1 + 1 + 1))),
      IsFlat (closedPerm (w'.letters.map (Prod.map e id))) (Finset.univ.map .inl) := by
    intro w' e
    have h := isFlat_closedPerm (n := n) (l := w'.letters.map (Prod.map e id)) (by
      simpa [List.map_map, Function.comp_def] using (nodup_letters w').map e.injective)
    rwa [show ((w'.letters.map (Prod.map e id)).map Prod.fst).toFinset = Finset.univ from
      Finset.eq_univ_iff_forall.2 fun c => List.mem_toFinset.2 <| List.mem_map.2
        ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange (e.symm c))),
          e.apply_symm_apply c⟩] at h
  set τ := closedPerm (w.letters.map (Prod.map f id))
  have hnot : ∀ c : Fin (w.length + 1 + 1 + 1), (c : ℕ) < 3 →
      c ∉ (w.letters.map (Prod.map f id)).map Prod.fst := fun c hc =>
    notMem_map_succ w fun d hd => by
      rw [← hd] at hc
      simp only [f, Fin.val_succ] at hc
      omega
  have hτ : ∀ c : Fin (w.length + 1 + 1 + 1), (c : ℕ) < 3 → ∀ b, τ (.inl c, b) = (.inl c, b) :=
    fun c hc => closedPerm_apply_of_notMem (hnot c hc)
  have hjr : left j = right i := by simp [left, right, hij]
  set π := slidePerm (.inl y₂ : (Fin (w.length + 1 + 1 + 1)) ⊕ Fin n) (.inl y₁) (.inl y₀) o
  have hπτ : Commute π τ := by
    refine (Equiv.Perm.Disjoint.commute fun u => ?_)
    by_cases hu : u.1 ∈ ({.inl y₂, .inl y₁, .inl y₀} : Finset
      ((Fin (w.length + 1 + 1 + 1)) ⊕ Fin n))
    · refine Or.inr ?_
      obtain ⟨x, b⟩ := u
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact hτ _ (by omega) b
    · exact Or.inl (slidePerm_of_notMem hu)
  refine hF.eq_of_slide hne.1 hne.2.1 hne.2.2 (o := o) (fun a => ?_)
      (h₁ ▸ hflat ((i, true) :: (j, true) :: (i, true) :: w) (Equiv.refl _))
    (h₂ ▸ hflat ((j, true) :: (i, true) :: (j, true) :: w) (Equiv.swap y₀ y₂)) (by simp) ?_ ?_ ?_
  · have e : closedPerm l' * π = π * closedPerm l := by
      simp only [hl, hl', closedPerm, mul_assoc]
      rw [← mul_assoc π, hπτ.eq, mul_assoc]
      simpa only [mul_assoc] using congrArg (τ * ·)
        (insertPerm_slide hij hne.1 hne.2.1 hne.2.2 ho.1 ho.2.1 ho.2.2)
    exact congrArg (· a) e
  all_goals
    refine Or.inr ?_
    rw [ho.1, ho.2.1, ho.2.2] at *
  · rw [hl, closedPerm_cons_of_ne _ _ (by simp [Fin.ext_iff, hy₀, hy₁]) (by simp) (by simp),
      closedPerm_cons_visit (y₁, j), if_neg Bool.false_ne_true, hjr,
      closedPerm_cons_right (a := (y₂, i)) (hnot y₂ (by omega))]
  · rw [hl, Bool.not_false, closedPerm_cons_visit (y₀, i), if_neg Bool.false_ne_true,
      closedPerm_cons_of_ne _ _ (by simp) (by simp [left, Fin.ext_iff]; omega)
        (by simp [left, right, Fin.ext_iff]; omega),
      closedPerm_cons_left (a := (y₂, i)) (hnot y₂ (by omega))]
  · rw [hl, Bool.not_false, closedPerm_cons_visit (y₀, i), if_pos rfl, ← hjr,
      closedPerm_cons_left (a := (y₁, j))]
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨by simp [Fin.ext_iff, hy₁, hy₂], hnot y₁ (by omega)⟩

end BraidWord

end Canon
