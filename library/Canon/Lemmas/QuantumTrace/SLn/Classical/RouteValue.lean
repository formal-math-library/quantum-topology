/-
The invariant of a cut closed curve at q = 1 and its reduction.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.OrderParity
import Canon.Lemmas.QuantumTrace.SLn.Classical.PieceKernel
import Canon.Lemmas.QuantumTrace.SLn.Classical.ConjugateWords

/-!
# The value of a cut closed curve

The value of a closed curve cut at the edges is the trace of the product of the kernels of its
pieces, with the sign of the order parity of the ends and of the number of steps `a ≤ b`.  It
does not change when a returning piece is removed, so it only depends on the conjugacy class of
the word of the crossed sides, and it is `(-1) ^ (n - 1) n` when that class is trivial.

## Main statements

* `Skein.SnakePaths.routeValue_eq_of_isConj`: curves with conjugate words have equal values.
* `Skein.SnakePaths.routeValue_eq_of_word_eq_one`: the value of a trivial word.
* `Skein.SnakePaths.trace_prod_pieceMatrix`: the state sum of the pieces and the value.
-/

open Finset Surface

noncomputable section

namespace Skein.SnakePaths

variable {A : Type*} [CommRing A] {n : ℕ} {F : Type*} (y : F → SmallVertex n → Aˣ)

/-- **The value of a cut closed curve.** -/
def routeValue (L : List (PlacedStep F)) : A :=
  signPow n (orderParity (ends L) + (L.map fun s => sideLE s.1.2.1 s.1.2.2).sum) *
    Matrix.trace (L.map fun s => cornerKernel y s.1).prod

/-- The value does not depend on the first piece. -/
theorem routeValue_rotate (s : PlacedStep F) (l : List (PlacedStep F))
    (hnd : (ends (s :: l)).Nodup) : routeValue y (s :: l) = routeValue y (l ++ [s]) := by
  simp only [routeValue, List.map_cons, List.map_append, List.prod_append, List.sum_cons,
    List.sum_append, List.prod_cons, List.map_nil, List.prod_nil, List.sum_nil, mul_one, add_zero]
  rw [orderParity_ends_rotate s l hnd, Matrix.trace_mul_comm, add_comm (sideLE _ _)]

variable {M : F × Fin 3 → F × Fin 3 → Prop}

/-- **Removing a piece which returns to its side keeps the value.** -/
theorem routeValue_merge (hM : IsPairing M) {f g : F} {a b c d : Fin 3} {v u u' : ℝ}
    {l : List (PlacedStep F)} (hbc : M (f, b) (g, c)) (hl : Follows M (f, b, d) l (f, a))
    (hnd : (ends (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l)).Nodup) :
    routeValue y (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l) =
      routeValue y (((f, a, d), v) :: l) := by
  simp only [routeValue, List.map_cons, List.prod_cons, List.sum_cons,
    orderParity_ends_merge hM hbc hl hnd, cornerKernel_self]
  have hcc : sideLE c c = 1 := by simp [sideLE]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cornerKernel_mul_turn_mul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← mul_assoc, ← signPow_add, hcc]
  congr 2
  generalize orderParity (ends (((f, a, d), v) :: l)) = p,
    (l.map fun s => sideLE s.1.2.1 s.1.2.2).sum = q,
    sideLE a b = i, sideLE b d = j, sideLE a d = k
  revert p q i j k
  decide

/-- **The value depends on the steps only.** -/
theorem routeValue_congr (hM : IsPairing M) {L L' : List (PlacedStep F)}
    (hL : L.map Prod.fst = L'.map Prod.fst) (h : IsClosedRoute M L) (hnd : (ends L).Nodup)
    (hnd' : (ends L').Nodup) : routeValue y L = routeValue y L' := by
  have h1 : (L.map fun s => sideLE s.1.2.1 s.1.2.2) = L'.map fun s => sideLE s.1.2.1 s.1.2.2 := by
    simpa [List.map_map, Function.comp_def] using
      congrArg (List.map fun s : F × Fin 3 × Fin 3 => sideLE s.2.1 s.2.2) hL
  have h2 : (L.map fun s => cornerKernel y s.1) = L'.map fun s => cornerKernel y s.1 := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map (cornerKernel y)) hL
  rw [routeValue, routeValue, h1, h2, orderParity_ends_congr hM hL h hnd hnd']

/-- The value of a curve of two pieces which both return. -/
theorem routeValue_two (hM : IsPairing M) {f g : F} {b c : Fin 3} {u u' : ℝ}
    (h : M (f, b) (g, c)) (hnd : (ends [((f, b, b), u'), ((g, c, c), u)]).Nodup) :
    routeValue y [((f, b, b), u'), ((g, c, c), u)] = signPow n 1 * n := by
  simp only [routeValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero, cornerKernel_self, orderParity_ends_two hM h hnd]
  rw [turnKernel_mul_turnKernel, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, show (0 + (sideLE b b + sideLE c c) : ZMod 2) = 0 by simp [sideLE]; decide,
    signPow_zero, one_mul]

/-! ### Rotations -/

/-- A rotation keeps a curve closed with different ends and keeps its value. -/
theorem rotate_invariance (L : List (PlacedStep F)) (h : IsClosedRoute M L)
    (hnd : (ends L).Nodup) : ∀ k, IsClosedRoute M (L.rotate k) ∧ (ends (L.rotate k)).Nodup ∧
      routeValue y (L.rotate k) = routeValue y L := by
  intro k
  induction k with
  | zero => simp [h, hnd]
  | succ k ih =>
    rw [← List.rotate_rotate]
    obtain ⟨h1, h2, h3⟩ := ih
    obtain hnil | ⟨s, l, hsl⟩ : L.rotate k = [] ∨ ∃ s l, L.rotate k = s :: l := by
      cases L.rotate k with
      | nil => exact Or.inl rfl
      | cons s l => exact Or.inr ⟨s, l, rfl⟩
    · rw [hnil] at h1 h2 h3 ⊢
      simpa using ⟨h1, h2, h3⟩
    · rw [hsl] at h1 h2 h3 ⊢
      rw [show (s :: l).rotate 1 = l ++ [s] by simp]
      exact ⟨h1.rotate, (ends_rotate_perm s l).nodup_iff.1 h2,
        by rw [← routeValue_rotate y s l h2, h3]⟩

/-! ### The word of the crossed sides -/

/-- A labelling of the sides by oriented letters, opposite on glued sides. -/
structure IsSideLabel (M : F × Fin 3 → F × Fin 3 → Prop) {J : Type*}
    (lab : F × Fin 3 → J × Bool) : Prop where
  /-- Glued sides carry opposite letters. -/
  opp : ∀ {p q}, M p q → lab q = ((lab p).1, !(lab p).2)
  /-- Different sides carry different letters. -/
  inj : ∀ {p p' q q'}, M p q → M p' q' → lab p = lab p' → p = p'

/-- The word of the sides through which a curve enters the faces. -/
def entryWord {J : Type*} (lab : F × Fin 3 → J × Bool) (L : List (PlacedStep F)) :
    List (J × Bool) :=
  L.map fun s => lab (s.1.1, s.1.2.1)

variable {J : Type*} {lab : F × Fin 3 → J × Bool}

/-- The word of a rotation is conjugate. -/
theorem isConj_word_rotate (L : List (PlacedStep F)) (k : ℕ) :
    IsConj (FreeGroup.mk (entryWord lab L)) (FreeGroup.mk (entryWord lab (L.rotate k))) := by
  have hL : L.rotate k = L.drop (k % L.length) ++ L.take (k % L.length) :=
    List.rotate_eq_drop_append_take_mod
  rw [hL, entryWord, entryWord, List.map_append, ← FreeGroup.mul_mk]
  nth_rewrite 1 [← List.take_append_drop (k % L.length) L]
  rw [List.map_append, ← FreeGroup.mul_mk, isConj_iff]
  exact ⟨FreeGroup.mk ((L.drop (k % L.length)).map fun s => lab (s.1.1, s.1.2.1)), by group⟩

/-- Removing a returning piece keeps the element of the word. -/
theorem mk_entryWord_merge (hlab : IsSideLabel M lab) {f g : F} {a b c d : Fin 3} {v u u' : ℝ}
    {l : List (PlacedStep F)} (hgc : M (g, c) (f, b)) :
    FreeGroup.mk (entryWord lab (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l)) =
      FreeGroup.mk (entryWord lab (((f, a, d), v) :: l)) := by
  simp only [entryWord, List.map_cons, hlab.opp hgc]
  exact Quot.sound (FreeGroup.Red.Step.not (L₁ := [lab (f, a)])
    (L₂ := l.map fun s : PlacedStep F => lab (s.1.1, s.1.2.1))
    (x := (lab (g, c)).1) (b := (lab (g, c)).2))

/-- A closed curve without returning pieces has a cyclically reduced word. -/
theorem isCyclicallyReduced_entryWord (hM : IsPairing M) (hlab : IsSideLabel M lab) :
    ∀ (L : List (PlacedStep F)), IsClosedRoute M L → (∀ s ∈ L, s.1.2.1 ≠ s.1.2.2) →
      FreeGroup.IsCyclicallyReduced (entryWord lab L) := by
  have hne : ∀ {p q : F × Fin 3 × Fin 3} {t : F × Fin 3}, p.2.1 ≠ p.2.2 → M (p.1, p.2.2) t →
      (∃ r, M r (p.1, p.2.1)) → q.1 = t.1 → q.2.1 = t.2 →
      (lab (p.1, p.2.1)).1 = (lab (q.1, q.2.1)).1 →
      (lab (p.1, p.2.1)).2 = (lab (q.1, q.2.1)).2 := by
    intro p q t hp ht ⟨r, hr⟩ h1 h2 he
    rw [show (q.1, q.2.1) = t from Prod.ext h1 h2, hlab.opp ht] at he ⊢
    by_contra hb
    refine hp ?_
    have := hlab.inj (hM.symm hr) ht (Prod.ext he (by
      revert hb
      cases (lab (p.1, p.2.1)).2 <;> cases (lab (p.1, p.2.2)).2 <;> simp))
    exact (Prod.ext_iff.1 this).2
  intro L h hne'
  obtain _ | ⟨s, l⟩ := L
  · exact FreeGroup.IsCyclicallyReduced.nil
  have hfol : ∀ (l : List (PlacedStep F)) (s : F × Fin 3 × Fin 3) (t : F × Fin 3),
      Follows M s l t → ∀ r ∈ l, ∃ q, M q (r.1.1, r.1.2.1) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro s t h r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨_, h.1⟩
      · exact ih _ _ h.2 r hr
  have hlast : ∀ (l : List (PlacedStep F)) (s : F × Fin 3 × Fin 3) (t : F × Fin 3),
      Follows M s l t →
        M (((l.map Prod.fst).getLastD s).1, ((l.map Prod.fst).getLastD s).2.2) t := by
    intro l
    induction l with
    | nil => exact fun s t h => h
    | cons a l ih =>
      intro s t h
      rw [List.map_cons, List.getLastD_cons]
      exact ih _ _ h.2
  have hpred : ∀ r ∈ s :: l, ∃ q, M q (r.1.1, r.1.2.1) := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨_, hlast _ _ _ h⟩
    · exact hfol _ _ _ h r hr
  refine ⟨?_, ?_⟩
  · suffices ∀ (l : List (PlacedStep F)) (s : PlacedStep F) (t : F × Fin 3),
        Follows M s.1 l t → (∀ r ∈ s :: l, r.1.2.1 ≠ r.1.2.2 ∧ ∃ q, M q (r.1.1, r.1.2.1)) →
        FreeGroup.IsReduced (entryWord lab (s :: l)) from
      this l s _ h fun r hr => ⟨hne' r hr, hpred r hr⟩
    intro l
    induction l with
    | nil => intro s t _ _; exact List.isChain_singleton _
    | cons a l ih =>
      intro s t h hall
      refine FreeGroup.isReduced_cons_cons.2 ⟨?_,
        ih a t h.2 fun r hr => hall r (List.mem_cons_of_mem _ hr)⟩
      exact hne (hall s (by simp)).1 h.1 (hall s (by simp)).2 rfl rfl
  · intro z hz y hy
    obtain rfl : lab (s.1.1, s.1.2.1) = y := by simpa [entryWord] using hy
    set e := (l.map Prod.fst).getLastD s.1 with he
    have hmem : ∃ r ∈ s :: l, r.1 = e := by
      rw [he, List.getLastD_eq_getLast?]
      rcases hq : (l.map Prod.fst).getLast? with _ | w
      · exact ⟨s, by simp, rfl⟩
      · obtain ⟨r, hr, hr'⟩ := List.mem_map.1 (List.mem_of_getLast? hq)
        exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩
    obtain ⟨r, hr, hre⟩ := hmem
    have hz' : lab (e.1, e.2.1) = z := by
      rw [he, List.getLastD_eq_getLast?]
      simp only [entryWord, List.map_cons, Option.mem_def] at hz
      rw [List.getLast?_cons, Option.some.injEq, List.getLast?_map] at hz
      rw [List.getLast?_map]
      rcases hq : l.getLast? with _ | w <;> simpa [hq] using hz
    subst hz'
    exact hne (hre ▸ hne' r hr) (hlast l s.1 _ h) (hre ▸ hpred r hr) rfl rfl

/-- Closed curves without returning pieces with the same entries have the same steps. -/
theorem map_fst_eq_of_entries (hM : IsPairing M) : ∀ (l l' : List (PlacedStep F))
    (s s' : F × Fin 3 × Fin 3) (t : F × Fin 3), Follows M s l t → Follows M s' l' t →
    (s.1, s.2.1) = (s'.1, s'.2.1) →
    l.map (fun r => (r.1.1, r.1.2.1)) = l'.map (fun r => (r.1.1, r.1.2.1)) →
    s = s' ∧ l.map Prod.fst = l'.map Prod.fst
  | [], [], s, s', t, h, h', e, _ => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have := hM.unique (hM.symm h) (hM.symm h')
    exact ⟨Prod.ext e1 (Prod.ext e2 (Prod.ext_iff.1 this).2), rfl⟩
  | r :: l, r' :: l', s, s', t, h, h', e, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl
    obtain ⟨h1, h2⟩ := map_fst_eq_of_entries hM l l' r.1 r'.1 t h.2 h'.2 hl.1 hl.2
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have := hM.unique (hM.symm h.1) (hl.1 ▸ hM.symm h'.1)
    exact ⟨Prod.ext e1 (Prod.ext e2 (Prod.ext_iff.1 this).2), by simp [h1, h2]⟩
  | [], _ :: _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl => by simp at hl

/-- **The reduction of a closed curve.** -/
theorem exists_reduced_route (hM : IsPairing M) (hlab : IsSideLabel M lab) :
    ∀ (m : ℕ) (L : List (PlacedStep F)), L.length = m → L ≠ [] → IsClosedRoute M L →
      (ends L).Nodup →
      (FreeGroup.mk (entryWord lab L) = 1 ∧ routeValue y L = signPow n 1 * n) ∨
      ∃ L' : List (PlacedStep F), L' ≠ [] ∧ IsClosedRoute M L' ∧ (ends L').Nodup ∧
        (∀ s ∈ L', s.1.2.1 ≠ s.1.2.2) ∧ routeValue y L' = routeValue y L ∧
        IsConj (FreeGroup.mk (entryWord lab L)) (FreeGroup.mk (entryWord lab L')) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L hm hL h hnd
    by_cases hT : ∀ s ∈ L, s.1.2.1 ≠ s.1.2.2
    · exact Or.inr ⟨L, hL, h, hnd, hT, rfl, IsConj.refl _⟩
    push Not at hT
    obtain ⟨t, ht, htt⟩ := hT
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem ht
    obtain ⟨h1, hnd1, hv1⟩ := rotate_invariance y (P ++ t :: Q) h hnd P.length
    have hconj := isConj_word_rotate (lab := lab) (P ++ t :: Q) P.length
    rw [List.rotate_append_length_eq, List.cons_append] at h1 hnd1 hv1 hconj
    obtain ⟨⟨g, c, c'⟩, u⟩ := t
    obtain rfl : c = c' := htt
    rcases (Q ++ P).eq_nil_or_concat' with hQP | ⟨R, s, hQP⟩
    · rw [hQP] at h1
      exact absurd rfl (hM.ne (h1 : M (g, c) (g, c)))
    rw [hQP] at h1 hnd1 hv1 hconj
    have h2 := rotate_invariance y _ h1 hnd1 (((g, c, c), u) :: R).length
    have hconj2 := hconj.trans (isConj_word_rotate _ (((g, c, c), u) :: R).length)
    rw [show ((g, c, c), u) :: (R ++ [s]) = (((g, c, c), u) :: R) ++ [s] from rfl,
      List.rotate_append_length_eq, List.singleton_append] at h2
    rw [show ((g, c, c), u) :: (R ++ [s]) = (((g, c, c), u) :: R) ++ [s] from rfl,
      List.rotate_append_length_eq, List.singleton_append] at hconj2
    obtain ⟨h2, hnd2, hv2⟩ := h2
    replace hv2 := hv2.trans hv1
    have hlen : m = R.length + 2 := by
      have := congrArg List.length hQP
      simp only [List.length_append, List.length_cons, List.length_nil] at this hm
      omega
    obtain ⟨⟨f, a, b⟩, v⟩ := s
    obtain _ | ⟨⟨⟨f', b', d⟩, u'⟩, l⟩ := R
    · obtain ⟨hbc, hca⟩ : M (f, b) (g, c) ∧ M (g, c) (f, a) := h2
      obtain rfl : b = a := (Prod.ext_iff.1 (hM.unique (hM.symm hbc) hca)).2
      refine Or.inl ⟨?_, by rw [← hv2, routeValue_two y hM hbc hnd2]⟩
      have h1' : FreeGroup.mk (entryWord lab [((f, b, b), v), ((g, c, c), u)]) = 1 := by
        simp only [entryWord, List.map_cons, List.map_nil, hlab.opp hbc]
        rw [FreeGroup.one_eq_mk]
        exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
      rwa [h1', isConj_one_left] at hconj2
    obtain ⟨hbc, hcb, hl⟩ : M (f, b) (g, c) ∧ M (g, c) (f', b') ∧
        Follows M (f', b', d) l (f, a) := h2
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hM.unique (hM.symm hbc) hcb)
    have hv3 := routeValue_merge y hM hbc hl hnd2
    have hmk := mk_entryWord_merge (a := a) (d := d) (v := v) (u := u) (u' := u') (l := l)
      hlab hcb
    rw [hmk] at hconj2
    have hclosed : IsClosedRoute M (((f, a, d), v) :: l) := by
      cases l with
      | nil => exact hl
      | cons r l => exact ⟨hl.1, hl.2⟩
    simp only [List.length_cons] at hlen
    rcases ih (l.length + 1) (by omega) (((f, a, d), v) :: l) (by simp) (by simp) hclosed
      (nodup_ends_merge hnd2) with ⟨hw, hv⟩ | ⟨L', hL', hc', hn', hT', hv', hj'⟩
    · rw [hw, isConj_one_left] at hconj2
      exact Or.inl ⟨hconj2, by rw [← hv2, hv3, hv]⟩
    · exact Or.inr ⟨L', hL', hc', hn', hT', by rw [hv', ← hv3, hv2], hconj2.trans hj'⟩

/-- **A curve with a trivial word** has the value of a simple contractible one. -/
theorem routeValue_eq_of_word_eq_one (hM : IsPairing M) (hlab : IsSideLabel M lab)
    {L : List (PlacedStep F)} (hL : L ≠ []) (h : IsClosedRoute M L) (hnd : (ends L).Nodup)
    (hw : FreeGroup.mk (entryWord lab L) = 1) : routeValue y L = signPow n 1 * n := by
  classical
  rcases exists_reduced_route y hM hlab _ L rfl hL h hnd with
    ⟨-, hv⟩ | ⟨L', hL', hc', -, hT', -, hj⟩
  · exact hv
  · rw [hw, isConj_one_right, FreeGroup.one_eq_mk] at hj
    have h' := FreeGroup.reduce.sound hj
    rw [FreeGroup.IsReduced.nil.reduce_eq,
      (isCyclicallyReduced_entryWord hM hlab L' hc' hT').isReduced.reduce_eq] at h'
    exact absurd (List.map_eq_nil_iff.1 (show L'.map (fun s => lab (s.1.1, s.1.2.1)) = [] from h'))
      hL'

/-- **Curves with conjugate words**, the second without returning pieces, have equal values. -/
theorem routeValue_eq_of_isConj (hM : IsPairing M) (hlab : IsSideLabel M lab)
    {L L₁ : List (PlacedStep F)} (hL : L ≠ []) (h : IsClosedRoute M L) (hnd : (ends L).Nodup)
    (hL₁ : L₁ ≠ []) (h₁ : IsClosedRoute M L₁) (hnd₁ : (ends L₁).Nodup)
    (hT₁ : ∀ s ∈ L₁, s.1.2.1 ≠ s.1.2.2)
    (hw : IsConj (FreeGroup.mk (entryWord lab L)) (FreeGroup.mk (entryWord lab L₁))) :
    routeValue y L = routeValue y L₁ := by
  classical
  rcases exists_reduced_route y hM hlab _ L rfl hL h hnd with
    ⟨hw1, -⟩ | ⟨L', -, hc', hn', hT', hv', hj⟩
  · rw [hw1, isConj_one_right, FreeGroup.one_eq_mk] at hw
    have h' := FreeGroup.reduce.sound hw
    rw [FreeGroup.IsReduced.nil.reduce_eq,
      (isCyclicallyReduced_entryWord hM hlab L₁ h₁ hT₁).isReduced.reduce_eq] at h'
    exact absurd (List.map_eq_nil_iff.1 (show L₁.map (fun s => lab (s.1.1, s.1.2.1)) = [] from h'))
      hL₁
  · obtain ⟨k, hk⟩ := (isCyclicallyReduced_entryWord hM hlab L' hc' hT').isRotated_of_isConj
      (isCyclicallyReduced_entryWord hM hlab L₁ h₁ hT₁) (hj.symm.trans hw)
    obtain ⟨hc2, hn2, hv2⟩ := rotate_invariance y L' hc' hn' k
    rw [← hv', ← hv2]
    refine routeValue_congr y hM ?_ hc2 hn2 hnd₁
    rw [entryWord, entryWord, ← List.map_rotate] at hk
    generalize L'.rotate k = L'' at hc2 hn2 hk
    obtain _ | ⟨s', l'⟩ := L''
    · exact absurd (List.map_eq_nil_iff.1 hk.symm) hL₁
    obtain _ | ⟨s₁, l₁⟩ := L₁
    · exact absurd rfl hL₁
    have hpred : ∀ (l : List (PlacedStep F)) (s : F × Fin 3 × Fin 3) (t : F × Fin 3),
        Follows M s l t → (∀ r ∈ l, ∃ q, M (r.1.1, r.1.2.1) q) ∧ ∃ q, M t q := by
      intro l
      induction l with
      | nil => exact fun s t hf => ⟨by simp, _, hM.symm hf⟩
      | cons r l ih =>
        intro s t hf
        obtain ⟨h3, h4⟩ := ih _ _ hf.2
        refine ⟨fun r' hr' => ?_, h4⟩
        rcases List.mem_cons.1 hr' with rfl | hr'
        exacts [⟨_, hM.symm hf.1⟩, h3 r' hr']
    simp only [List.map_cons, List.cons.injEq] at hk ⊢
    obtain ⟨hp', q', hq'⟩ := hpred _ _ _ hc2
    obtain ⟨hp₁, q₁, hq₁⟩ := hpred _ _ _ h₁
    have he := hlab.inj hq' hq₁ hk.1
    have hl : l'.map (fun r => (r.1.1, r.1.2.1)) = l₁.map (fun r => (r.1.1, r.1.2.1)) := by
      have hk2 := hk.2
      clear hc2 hn2 hn' hk h₁ hnd₁ hT₁ hw hL₁ hv2
      induction l' generalizing l₁ with
      | nil => cases l₁ with
        | nil => rfl
        | cons r l => simp at hk2
      | cons r l ihl => cases l₁ with
        | nil => simp at hk2
        | cons r₁ l₁ =>
          simp only [List.map_cons, List.cons.injEq] at hk2 ⊢
          obtain ⟨q, hq⟩ := hp' r (by simp)
          obtain ⟨q₁, hq₁⟩ := hp₁ r₁ (by simp)
          exact ⟨hlab.inj hq hq₁ hk2.1, ihl _
            (fun r' hr' => hp' r' (List.mem_cons_of_mem _ hr'))
            (fun r' hr' => hp₁ r' (List.mem_cons_of_mem _ hr')) hk2.2⟩
    exact map_fst_eq_of_entries hM l' l₁ s'.1 s₁.1 _
      (show Follows M s'.1 l' (s'.1.1, s'.1.2.1) from hc2)
      (he ▸ h₁) he hl

/-! ### The state sum -/

/-- The two ends of each piece of a chain followed by an entry at the position `w`. -/
def piecesFrom : List (PlacedStep F) → ℝ → List (PieceEnd F × PieceEnd F)
  | [], _ => []
  | s :: l, w => (startEnd s, stopEnd s (nextPos l w)) :: piecesFrom l w

/-- The two ends of each piece of a closed curve. -/
def pieces (L : List (PlacedStep F)) : List (PieceEnd F × PieceEnd F) :=
  piecesFrom L (nextPos L 0)

/-- The parity of the crossings of straight pieces. -/
def chordParity : List (PieceEnd F × PieceEnd F) → ZMod 2
  | [] => 0
  | p :: P => (P.map fun q => crossParity [p.1, p.2] [q.1, q.2]).sum + chordParity P

/-- **The matrix of a simple piece**, rows for the state at its tail. -/
def pieceMatrix (p : PieceEnd F × PieceEnd F) : Matrix (Fin n) (Fin n) A :=
  (signPow n (endLT p.1 p.2 + sideLE p.1.1.2 p.2.1.2) : A) •
    (cornerKernel y (p.1.1.1, p.1.1.2, p.2.1.2)).submatrix Fin.rev Fin.rev

/-- A piece which returns to its side has the values of the wall, by the order of its ends. -/
theorem pieceMatrix_turn (f : F) (a : Fin 3) (u v : ℝ) (r c : Fin n) :
    pieceMatrix y (((f, a), u), ((f, a), v)) r c =
      if c = r.rev then (if u < v then 1 else signPow n 1) * (-1 : A) ^ (r : ℕ) else 0 := by
  simp only [pieceMatrix, cornerKernel_self, turnKernel, uTurn, Matrix.smul_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.rev_rev, smul_eq_mul, endLT_self_side, sideLE,
    le_refl, if_true]
  by_cases h : c = r.rev
  · subst h
    rw [Fin.rev_rev, if_pos rfl, if_pos rfl, neg_one_pow_rev, ← signPow_one, ← mul_assoc,
      ← mul_assoc, ← signPow_add, ← signPow_add]
    split_ifs
    · rw [show ((1 : ZMod 2) + 1 + 1 + 1) = 0 by decide, signPow_zero]
    · rw [show ((0 : ZMod 2) + 1 + 1 + 1) = 1 by decide]
  · rw [if_neg (fun e : c.rev = r => h (by rw [← e, Fin.rev_rev])), if_neg h, mul_zero, mul_zero]

/-- A piece between two sides has the entries of the step, numbered backwards. -/
theorem pieceMatrix_exitSide (f : F) (a : Fin 3) (left : Bool) (u v : ℝ) (r c : Fin n) :
    pieceMatrix y (((f, a), u), ((f, exitSide a left), v)) r c =
      stepMatrix (y f) a left r.rev c.rev := by
  have h : endLT ((f, a), u) ((f, exitSide a left), v) = sideLE a (exitSide a left) := by
    have hab : ∀ (a : Fin 3) (left : Bool), a ≠ exitSide a left := by decide
    simp only [endLT, sideLE, hab a left, false_and, or_false, true_and]
    exact if_congr ⟨le_of_lt, fun h => lt_of_le_of_ne h (hab a left)⟩ rfl rfl
  rw [pieceMatrix, h, CharTwo.add_self_eq_zero, signPow_zero, one_smul, Matrix.submatrix_apply,
    cornerKernel_exitSide]

/-- The order parity of the ends is the crossing parity and the number of upward pieces. -/
theorem orderParity_endsFrom (l : List (PlacedStep F)) (w : ℝ) :
    orderParity (endsFrom l w) = chordParity (piecesFrom l w) +
      ((piecesFrom l w).map fun p => endLT p.1 p.2).sum := by
  induction l with
  | nil => simp [endsFrom, piecesFrom, orderParity, chordParity]
  | cons s l ih =>
    have h : ∀ (a b : PieceEnd F) (l : List (PlacedStep F)), crossParity [a, b] (endsFrom l w) =
        ((piecesFrom l w).map fun q => crossParity [a, b] [q.1, q.2]).sum := by
      intro a b l
      induction l with
      | nil => simp [endsFrom, piecesFrom, crossParity]
      | cons r l ihl =>
        simp only [crossParity, endsFrom, piecesFrom, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero] at ihl ⊢
        rw [← ihl]
        abel
    simp only [endsFrom, piecesFrom, chordParity, List.map_cons, List.sum_cons]
    rw [show startEnd s :: stopEnd s (nextPos l w) :: endsFrom l w =
        [startEnd s, stopEnd s (nextPos l w)] ++ endsFrom l w from rfl,
      orderParity_append, ih, h]
    simp only [orderParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    abel

/-- The product of the matrices of the pieces. -/
theorem prod_map_pieceMatrix (l : List (PlacedStep F)) (w : ℝ) :
    ((piecesFrom l w).map (pieceMatrix y)).prod =
      (signPow n (((piecesFrom l w).map fun p => endLT p.1 p.2).sum +
          (l.map fun s => sideLE s.1.2.1 s.1.2.2).sum) : A) •
        ((l.map fun s => cornerKernel y s.1).map fun X => X.submatrix Fin.rev Fin.rev).prod := by
  induction l with
  | nil => simp [piecesFrom]
  | cons s l ih =>
    simp only [piecesFrom, List.map_cons, List.prod_cons, List.sum_cons, ih]
    rw [pieceMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← signPow_add]
    simp only [startEnd, stopEnd]
    congr 2
    abel

/-- **The state sum of the pieces** is the value with the sign of their crossings. -/
theorem trace_prod_pieceMatrix (L : List (PlacedStep F)) :
    Matrix.trace ((pieces L).map (pieceMatrix y)).prod =
      signPow n (chordParity (pieces L)) * routeValue y L := by
  rw [pieces, prod_map_pieceMatrix, Matrix.trace_smul, smul_eq_mul, trace_prod_submatrix_rev,
    routeValue, ← mul_assoc,
    ← signPow_add, ends, orderParity_endsFrom]
  congr 2
  rw [add_assoc, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The value of a curve without returning pieces is the trace of the steps of the monodromy,
with the sign of the crossings of its pieces. -/
theorem routeValue_eq_trace_stepMatrix (L : List (PlacedStep F)) (steps : List (F × Fin 3 × Bool))
    (hL : L.map Prod.fst = steps.map fun t => (t.1, t.2.1, exitSide t.2.1 t.2.2)) :
    routeValue y L = signPow n (chordParity (pieces L)) *
      Matrix.trace (steps.map fun t => stepMatrix (y t.1) t.2.1 t.2.2).prod := by
  have hk : (L.map fun s => cornerKernel y s.1) =
      steps.map fun t => stepMatrix (y t.1) t.2.1 t.2.2 := by
    have := congrArg (List.map (cornerKernel y)) hL
    simpa [List.map_map, Function.comp_def, cornerKernel_exitSide] using this
  have hne : ∀ s ∈ L, s.1.2.1 ≠ s.1.2.2 := by
    intro s hs
    have : s.1 ∈ L.map Prod.fst := List.mem_map_of_mem hs
    rw [hL, List.mem_map] at this
    obtain ⟨⟨g, a, left⟩, -, h⟩ := this
    rw [← h]
    exact (by decide : ∀ (a : Fin 3) (left : Bool), a ≠ exitSide a left) a left
  have hup : ∀ (l : List (PlacedStep F)) (w : ℝ), (∀ s ∈ l, s.1.2.1 ≠ s.1.2.2) →
      ((piecesFrom l w).map fun p => endLT p.1 p.2).sum +
        (l.map fun s => sideLE s.1.2.1 s.1.2.2).sum = 0 := by
    intro l w
    induction l with
    | nil => simp [piecesFrom]
    | cons s l ih =>
      intro hl
      have h0 := hl s (by simp)
      have : endLT (startEnd s) (stopEnd s (nextPos l w)) = sideLE s.1.2.1 s.1.2.2 := by
        simp only [endLT, startEnd, stopEnd, sideLE, h0, false_and, or_false, true_and]
        exact if_congr ⟨le_of_lt, fun h => lt_of_le_of_ne h h0⟩ rfl rfl
      simp only [piecesFrom, List.map_cons, List.sum_cons, this]
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
      exact ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
  rw [routeValue, hk, ends, orderParity_endsFrom, add_assoc,
    hup L _ hne, add_zero, pieces]

end Skein.SnakePaths
