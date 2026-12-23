import Canon.Lemmas.Tangle.Symmetric.Counts
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Every scheme of arcs and circles belongs to a morphism

## Main results

* `TangleB.SymCat.exists_count_eq`: for ends that are joined in pairs, with a sign for each pair and
  numbers of circles, there is a morphism with the corresponding numbers of colourings.
-/

open CategoryTheory MonoidalCategory SymmetricStrands

namespace SymmetricStrands

/-- The places of the letters of a word other than the first one and another one, in the word
without these two letters. -/
theorem getElem?_cons_insertIdx {α : Type*} (a b : α) (y : List α) {k r : ℕ} (h0 : r ≠ 0)
    (h1 : r ≠ k + 1) : (a :: y.insertIdx k b)[r]? = y[if r ≤ k then r - 1 else r - 2]? := by
  obtain _ | r := r
  · exact absurd rfl h0
  rw [List.getElem?_cons_succ, List.getElem?_insertIdx]
  split_ifs <;> first | rfl | omega

theorem Ins.insertIdx_pos {t : Bool} {w u : List Bool} (i : Ins t w u) :
    w.insertIdx i.pos t = u := by
  induction i with
  | here w => rfl
  | there a i ih => exact congrArg (a :: ·) ih

theorem exists_ins {u : List Bool} {k : ℕ} (hk : k < u.length) :
    ∃ (w : List Bool) (i : Ins u[k] w u), i.pos = k := by
  induction u generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons a u ih =>
    cases k with
    | zero => exact ⟨u, .here u, rfl⟩
    | succ k =>
      obtain ⟨w, i, hi⟩ := ih (Nat.lt_of_succ_lt_succ hk)
      exact ⟨a :: w, .there a i, congrArg (· + 1) hi⟩

theorem exists_sign_eq (s : Bool) (ω : ℤˣ) : ∃ e, sign (xor s e) = ω := by
  obtain rfl | rfl := Int.units_eq_one_or ω
  · exact ⟨!s, by cases s <;> rfl⟩
  · exact ⟨s, by cases s <;> rfl⟩

end SymmetricStrands

namespace TangleB.SymCat

open Counts

open Classical in
/-- **Every way to join the letters of a word in pairs belongs to a code.** -/
theorem exists_code (p q : ℕ) {n : ℕ} {u : List Bool} (hu : u.length = n) {ι : Type}
    (e : ι → Bool → ℕ) (he : ∀ r < n, ∃! z : ι × Bool, e z.1 z.2 = r) (hn : ∀ i ε, e i ε < n)
    (ω : ι → ℤˣ) (hs : ∀ i, u[e i true]? = (u[e i false]?).map (!·)) :
    ∃ c : Code u, ∀ (S : Type) [Finite S] [MulAction ℤˣ S] (C : Counts S) (x : List S),
      x.length = n → C.count (u := []) (strands.val c) [] x =
        if ∀ i, x[e i true]? = (x[e i false]?).map (ω i • ·) then
          Nat.card {a : S // sign true • a = a} ^ p * Nat.card {a : S // sign false • a = a} ^ q
        else 0 := by
  induction n using Nat.strong_induction_on generalizing u ι with
  | _ n ih =>
  cases u with
  | nil =>
    obtain rfl : n = 0 := hu.symm
    refine ⟨.loops q p, fun S _ _ C x hx => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hx
    rw [if_pos fun i => absurd (hn i true) (Nat.not_lt_zero _), mul_comm]
    exact count_circles q p
  | cons s u =>
    obtain rfl : n = u.length + 1 := hu.symm
    obtain ⟨⟨i₀, ε₀⟩, h₀, -⟩ := he 0 (Nat.succ_pos _)
    have hne : e i₀ (!ε₀) ≠ 0 := by
      intro h
      have := (he 0 (Nat.succ_pos _)).unique (y₁ := (i₀, ε₀)) (y₂ := (i₀, !ε₀)) h₀ h
      exact absurd (Prod.mk.inj this).2 (Bool.self_ne_not ε₀)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hk' : k < u.length := by
      have := hn i₀ (!ε₀)
      omega
    have hi₀ : ∀ ε, e i₀ ε = 0 ∨ e i₀ ε = k + 1 := by
      intro ε
      obtain rfl | rfl := Bool.eq_or_eq_not ε ε₀
      · exact .inl h₀
      · exact .inr hk
    obtain ⟨w, j, hj⟩ := exists_ins hk'
    have hst : s ≠ u[k] := by
      have h1 := hs i₀
      cases ε₀ with
      | true =>
        rw [h₀, show e i₀ false = k + 1 from hk, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hk'] at h1
        exact fun h => Bool.self_ne_not _ (h.symm.trans (Option.some.inj h1))
      | false =>
        rw [h₀, show e i₀ true = k + 1 from hk, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hk'] at h1
        exact fun h => Bool.self_ne_not _ (h.trans (Option.some.inj h1))
    have hw : u.length = w.length + 1 := j.length_eq
    have hu : u = w.insertIdx k u[k] := j.insertIdx_pos.symm.trans (congrArg (w.insertIdx · _) hj)
    have hinj {z z' : ι × Bool} (h : e z.1 z.2 = e z'.1 z'.2) : z = z' :=
      (he _ (hn z'.1 z'.2)).unique h rfl
    have hi (i : {i // i ≠ i₀}) (ε : Bool) : e i ε ≠ 0 ∧ e i ε ≠ k + 1 := by
      refine ⟨fun h => i.2 ?_, fun h => i.2 ?_⟩
      · exact congrArg Prod.fst (hinj (z := (i, ε)) (z' := (i₀, ε₀)) (h.trans h₀.symm))
      · exact congrArg Prod.fst (hinj (z := (i, ε)) (z' := (i₀, !ε₀)) (h.trans hk.symm))
    obtain ⟨c, hc⟩ := ih w.length (by omega) (u := w) rfl (ι := {i // i ≠ i₀})
      (fun i ε => if e i ε ≤ k then e i ε - 1 else e i ε - 2) (fun r hr => by
        obtain ⟨⟨i, ε⟩, hz, -⟩ := he (if r < k then r + 1 else r + 2) (by split_ifs <;> omega)
        have hii : i ≠ i₀ := by
          rintro rfl
          obtain h | h := hi₀ ε
          · simp only [h] at hz; split_ifs at hz
          · simp only [h] at hz; split_ifs at hz <;> omega
        refine ⟨(⟨i, hii⟩, ε), ?_, fun ⟨i', ε'⟩ h' => ?_⟩
        · simp only [hz]; split_ifs <;> omega
        · have : ((i' : ι), ε') = (i, ε) := hinj (by
            have h2 := hi i' ε'
            simp only [hz] at h' ⊢
            split_ifs at h' ⊢ <;> omega)
          exact Prod.ext (Subtype.ext (Prod.mk.inj this).1) (Prod.mk.inj this).2)
      (fun i ε => by
        have h1 := hi i ε
        have h2 := hn i ε
        split_ifs <;> omega) (fun i => ω i) (fun i => by
        have h1 := hs i
        rwa [hu, getElem?_cons_insertIdx _ _ _ (hi i _).1 (hi i _).2,
          getElem?_cons_insertIdx _ _ _ (hi i _).1 (hi i _).2] at h1)
    obtain ⟨d, hd⟩ := exists_sign_eq s (ω i₀)
    refine ⟨.arc hst d j c, fun S _ _ C x hx => ?_⟩
    obtain ⟨a, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
    have hx' : k < x.length := by simpa using hx.trans_gt (Nat.succ_lt_succ hk')
    have hy : (x.eraseIdx k).length = w.length := by
      rw [List.length_eraseIdx_of_lt hx']
      simp only [List.length_cons] at hx
      omega
    have h1 := count_arc (C := C) hst d j c a x[k] hy
    rw [hj, List.insertIdx_eraseIdx_getElem hx', hc S C _ hy, ← ite_and, hd] at h1
    have key : (a :: x)[e i₀ true]? = ((a :: x)[e i₀ false]?).map (ω i₀ • ·) ↔
        ω i₀ • a = x[k] := by
      cases ε₀ with
      | true =>
        rw [h₀, show e i₀ false = k + 1 from hk, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hx', Option.map_some, Option.some.injEq,
          ← inv_smul_eq_iff, Int.units_inv_eq_self]
      | false =>
        rw [h₀, show e i₀ true = k + 1 from hk, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hx', Option.map_some, Option.some.injEq, eq_comm]
    rw [h1]
    refine if_congr ⟨fun h i => ?_, fun h => ⟨key.1 (h i₀), fun i => ?_⟩⟩ rfl rfl
    · by_cases hi' : i = i₀
      · exact hi' ▸ key.2 h.1
      · have h2 := hi ⟨i, hi'⟩
        have h3 := h.2 ⟨i, hi'⟩
        rwa [← List.insertIdx_eraseIdx_getElem hx',
          getElem?_cons_insertIdx _ _ _ (h2 _).1 (h2 _).2,
          getElem?_cons_insertIdx _ _ _ (h2 _).1 (h2 _).2]
    · have h2 := h i
      rwa [← List.insertIdx_eraseIdx_getElem hx',
        getElem?_cons_insertIdx _ _ _ (hi i _).1 (hi i _).2,
        getElem?_cons_insertIdx _ _ _ (hi i _).1 (hi i _).2] at h2

end TangleB.SymCat

namespace TangleB.SymCat

open Counts

namespace Counts

variable {S : Type} [MulAction ℤˣ S] {C : Counts S}

/-- The colourings of a morphism whose first upper strand is bent down. -/
theorem count_comp_cap {s t : Bool} (h : s ≠ t) {u v : List Bool}
    (g : strands.obj u ⟶ strands.obj (t :: v)) (d : S) (x : List S) {y : List S}
    (hy : y.length = v.length) :
    C.count (u := s :: u) (v := v) (strands.X s ◁ g ≫ close (strands.cap h) (strands.obj v))
      (d :: x) y = C.count (v := t :: v) g x (sign t • d :: y) := by
  classical
  refine (C.count_comp (u := s :: u) (v := s :: t :: v) (w := v) _ _ (d :: x) y).trans ?_
  rw [finsum_eq_single _ (d :: sign t • d :: y) fun z hz => ?_, (sends_cap h hy d).1, mul_one,
    C.count_whiskerLeft s (v := t :: v), if_pos rfl]
  by_contra h3
  have h4 := left_ne_zero_of_mul h3
  have h5 := right_ne_zero_of_mul h3
  obtain ⟨d', c, z, rfl, hz'⟩ := exists_cons_cons (s := s) (t := t) (u := s :: u) _ h4
  rw [C.count_whiskerLeft s (v := t :: v)] at h4
  obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 h4
  obtain rfl := eq_of_count_cap h hz' h5
  rw [(sends_cap h hz' d).2 _ h5] at hz
  exact hz rfl

end Counts

/-- The first strands of a word are bent down. -/
theorem exists_bend {a b : List Bool}
    (f : strands.obj [] ⟶ strands.obj ((a.map (!·)).reverseAux b)) :
    ∃ g : strands.obj a ⟶ strands.obj b, ∀ (S : Type) [MulAction ℤˣ S] (C : Counts S)
      (x y : List S), x.length = a.length → y.length = b.length → C.count g x y = C.count f []
        ((List.zipWith (fun s d => sign (!s) • d) a x).reverseAux y) := by
  induction a generalizing b with
  | nil =>
    refine ⟨f, fun S _ C x y hx _ => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hx
    rfl
  | cons s a ih =>
    obtain ⟨g, hg⟩ := ih (b := (!s) :: b) f
    refine ⟨strands.X s ◁ g ≫ close (strands.cap (Bool.self_ne_not s)) (strands.obj b),
      fun S _ C x y hx hy => ?_⟩
    obtain ⟨d, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
    exact (count_comp_cap (Bool.self_ne_not s) g d x hy).trans
      (hg S C x _ (Nat.succ.inj hx) (congrArg (· + 1) hy))

end TangleB.SymCat

namespace TangleB.SymCat

open Counts

/-- The places of the letters of two words when the first one is read backwards. -/
def place (m n : ℕ) : Fin m ⊕ Fin n → ℕ :=
  Sum.elim (fun r => m - 1 - r) fun r => m + r

theorem place_lt {m n : ℕ} (w : Fin m ⊕ Fin n) : place m n w < m + n := by
  obtain r | r := w <;> simp only [place, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem existsUnique_place {m n r : ℕ} (hr : r < m + n) : ∃! w, place m n w = r := by
  by_cases h : r < m
  · refine ⟨.inl ⟨m - 1 - r, by omega⟩, ?_, ?_⟩
    · simp only [place, Sum.elim_inl]; omega
    · rintro (w | w) hw <;> simp only [place, Sum.elim_inl, Sum.elim_inr] at hw
      · exact congrArg _ (Fin.ext (by simp only; omega))
      · omega
  · refine ⟨.inr ⟨r - m, by omega⟩, ?_, ?_⟩
    · simp only [place, Sum.elim_inr]; omega
    · rintro (w | w) hw <;> simp only [place, Sum.elim_inl, Sum.elim_inr] at hw
      · omega
      · exact congrArg _ (Fin.ext (by simp only; omega))

theorem getElem?_place {α : Type*} {l l' : List α} {m n : ℕ} (hl : l.length = m) {x : Fin m → α}
    {y : Fin n → α} (hx : ∀ r : Fin m, l[(r : ℕ)]? = some (x r))
    (hy : ∀ r : Fin n, l'[(r : ℕ)]? = some (y r)) (w : Fin m ⊕ Fin n) :
    (l.reverseAux l')[place m n w]? = some (Sum.elim x y w) := by
  rw [List.reverseAux_eq]
  obtain r | r := w
  · rw [place, Sum.elim_inl, Sum.elim_inl, List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by omega), ← hx r]
    congr 1
    omega
  · rw [place, Sum.elim_inr, Sum.elim_inr, List.getElem?_append_right (by simp [hl]),
      List.length_reverse, hl, Nat.add_sub_cancel_left, hy]

open Classical in
/-- **Every scheme of arcs and circles belongs to a morphism.** -/
theorem exists_count_eq (C : ∀ (S : Type) [Finite S] [MulAction ℤˣ S], Counts S) {a b : List Bool}
    {m : ℕ} (e : Fin m × Bool ≃ Fin a.length ⊕ Fin b.length) (ω : Fin m → ℤˣ) (o : Bool)
    (h : ∀ i ε, (e (i, ε)).elim (fun r => a.get r) (fun r => !b.get r) = xor ε o) (p q : ℕ) :
    ∃ f : strands.obj a ⟶ strands.obj b, ∀ (S : Type) [Finite S] [MulAction ℤˣ S]
      (x : Fin a.length → S) (y : Fin b.length → S),
      (C S).count f (List.ofFn x) (List.ofFn y) =
        if ∀ i, Sum.elim x y (e (i, true)) = ω i • Sum.elim x y (e (i, false)) then
          Nat.card S ^ p * Nat.card (MulAction.fixedPoints ℤˣ S) ^ q else 0 := by
  set τ : Fin a.length ⊕ Fin b.length → ℤˣ := Sum.elim (fun r => sign (!a.get r)) fun _ => 1 with hτ
  have he : ∀ r < a.length + b.length, ∃! z : Fin m × Bool, place _ _ (e (z.1, z.2)) = r := by
    intro r hr
    obtain ⟨w, hw, hu⟩ := existsUnique_place hr
    refine ⟨e.symm w, by simpa using hw, fun z hz => ?_⟩
    rw [← hu _ hz, Prod.mk.eta, Equiv.symm_apply_apply]
  have hs : ∀ i ε, ((a.map (!·)).reverseAux b)[place a.length b.length (e (i, ε))]? =
      some (!(xor ε o)) := by
    intro i ε
    rw [getElem?_place (x := fun r => !a.get r) (y := fun r => b.get r) (by simp) (by simp)
      (by simp), ← h i ε]
    obtain r | r := e (i, ε) <;> simp
  obtain ⟨c, hc⟩ := exists_code p q (u := (a.map (!·)).reverseAux b) (n := a.length + b.length)
    (by simp) (fun i ε => place _ _ (e (i, ε))) he (fun i ε => place_lt _)
    (fun i => τ (e (i, true)) * ω i * τ (e (i, false))) (fun i => by rw [hs, hs]; simp)
  obtain ⟨f, hf⟩ := exists_bend (strands.val c)
  refine ⟨f, fun S _ _ x y => ?_⟩
  rw [hf S (C S) _ _ (by simp) (by simp), hc S (C S) _ (by simp)]
  have key : ∀ w, ((List.zipWith (fun s d => sign (!s) • d) a (List.ofFn x)).reverseAux
      (List.ofFn y))[place a.length b.length w]? = some (τ w • Sum.elim x y w) := by
    intro w
    rw [getElem?_place (x := fun r => sign (!a.get r) • x r) (y := y) (by simp) (by simp) (by simp)]
    obtain r | r := w <;> simp [hτ]
  have h1 : Nat.card {c : S // sign true • c = c} = Nat.card S :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun c => one_smul _ c)
  have h2 : Nat.card {c : S // sign false • c = c} = Nat.card (MulAction.fixedPoints ℤˣ S) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ⟨fun h r => ?_, fun h => h _⟩)
    obtain rfl | rfl := Int.units_eq_one_or r
    · exact one_smul _ c
    · exact h
  simp only [key, Option.map_some, Option.some.injEq, mul_smul, smul_left_cancel_iff, h1, h2,
    smul_smul (τ _) (τ _), Int.units_mul_self, one_smul]

end TangleB.SymCat
