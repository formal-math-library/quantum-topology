import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.JuxtaposeInjective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleWords
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Shuffles are independent over juxtapositions

A word of a shuffle has no proper subword that sends the same strands to the left, and no shorter
shuffle has one either. An evaluation that is symmetric in each block separates the sets of
strands sent to the left, so the words of shuffles are independent over juxtapositions.

## Main statements

* `Canon.KLR.eq_zero_of_sum_shuffle_eq_zero`: the independence, on each colour sequence.
-/

noncomputable section

namespace Canon.KLR

universe u v

open MvPolynomial DividedDifference

open scoped TensorProduct

section lists

/-- The strands among the first `L` that a word of crossings sends to the first `n` places. -/
def leftTargets (L n : ℕ) (u : List ℕ) : List Bool :=
  List.ofFn fun q : Fin L => decide (wordPerm u q < n)

lemma getElem?_leftTargets {L n q : ℕ} (u : List ℕ) (hq : q < L) :
    (leftTargets L n u)[q]? = some (decide (wordPerm u q < n)) := by
  simp [leftTargets, hq]

lemma wordPerm_eq_self_of_lt {o : ℕ} {u : List ℕ} (h : ∀ b ∈ u, o ≤ b) {q : ℕ} (hq : q < o) :
    wordPerm u q = q := by
  induction u with
  | nil => simp [wordPerm]
  | cons b u ih =>
    have := h b (List.mem_cons_self ..)
    rw [wordPerm, Equiv.Perm.mul_apply, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

lemma wordPerm_eq_self_of_ge {L : ℕ} {u : List ℕ} (h : ∀ b ∈ u, b + 1 < L) {q : ℕ} (hq : L ≤ q) :
    wordPerm u q = q := by
  induction u with
  | nil => simp [wordPerm]
  | cons b u ih =>
    have := h b (List.mem_cons_self ..)
    rw [wordPerm, Equiv.Perm.mul_apply, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

lemma wordPerm_passLetters : ∀ (T o q : ℕ), wordPerm (passLetters o T) q =
    if q = o then o + T else if o < q ∧ q ≤ o + T then q - 1 else q
  | 0, o, q => by
    simp only [passLetters, wordPerm, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | T + 1, o, q => by
    rw [passLetters, wordPerm_append, Equiv.Perm.mul_apply]
    simp only [wordPerm, mul_one, Equiv.swap_apply_def]
    rw [wordPerm_passLetters T (o + 1)]
    split_ifs <;> omega

/-- The word of a shuffle sends to the left exactly the strands marked `true`. -/
lemma wordPerm_shuffleLetters_lt : ∀ (f : List Bool) (o q : ℕ), q < f.length →
    (wordPerm (shuffleLetters o f) (o + q) < o + f.count true ↔ f[q]? = some true)
  | [], _, q, hq => by simp at hq
  | b :: f, o, q, hq => by
    have hfix : wordPerm (shuffleLetters (o + 1) f) o = o :=
      wordPerm_eq_self_of_lt (fun c hc => (mem_shuffleLetters hc).1) (Nat.lt_succ_self o)
    cases b with
    | true =>
      simp only [shuffleLetters, List.count_cons_self]
      cases q with
      | zero => simp [hfix]
      | succ q =>
        rw [List.getElem?_cons_succ, ← wordPerm_shuffleLetters_lt f (o + 1) q (by simpa using hq),
          show o + (q + 1) = o + 1 + q by omega]
        omega
    | false =>
      rw [shuffleLetters, wordPerm_append, Equiv.Perm.mul_apply, wordPerm_passLetters,
        List.count_cons_of_ne (by simp)]
      cases q with
      | zero => simp [hfix]
      | succ q =>
        have hge : o + 1 ≤ wordPerm (shuffleLetters (o + 1) f) (o + 1 + q) := by
          by_contra hlt
          have h1 := (wordPerm (shuffleLetters (o + 1) f)).injective
            (wordPerm_eq_self_of_lt (fun c hc => (mem_shuffleLetters hc).1)
              (by omega : wordPerm (shuffleLetters (o + 1) f) (o + 1 + q) < o + 1))
          omega
        rw [List.getElem?_cons_succ, ← wordPerm_shuffleLetters_lt f (o + 1) q (by simpa using hq),
          show o + (q + 1) = o + 1 + q by omega]
        split_ifs <;> omega

lemma leftTargets_shuffleLetters (f : List Bool) :
    leftTargets f.length (f.count true) (shuffleLetters 0 f) = f := by
  refine List.ext_getElem? fun q => ?_
  rcases lt_or_ge q f.length with hq | hq
  · have h := wordPerm_shuffleLetters_lt f 0 q hq
    rw [Nat.zero_add, Nat.zero_add] at h
    rw [getElem?_leftTargets _ hq]
    obtain ⟨b, hb⟩ : ∃ b, f[q]? = some b := ⟨_, List.getElem?_eq_getElem hq⟩
    rw [hb] at h ⊢
    cases b <;> simpa using h
  · rw [List.getElem?_eq_none hq, List.getElem?_eq_none (by simpa [leftTargets] using hq)]

lemma length_shuffleLetters_swapAt_le (f : List Bool) (a : ℕ) :
    (shuffleLetters 0 (swapAt f a)).length ≤ (shuffleLetters 0 f).length + 1 := by
  rcases lt_or_ge (a + 1) f.length with h | h
  swap
  · rw [swapAt_of_length_le h]
    omega
  obtain ⟨h1, h2⟩ := (swapAt_getElem?_self f a).resolve_right fun h' => by
    simp [List.getElem?_eq_getElem h] at h'
  obtain ⟨u, hu⟩ : ∃ u, f[a]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w, hw⟩ : ∃ w, f[a + 1]? = some w := ⟨_, List.getElem?_eq_getElem h⟩
  rcases eq_or_ne u w with rfl | huw
  · rw [show swapAt f a = f from List.ext_getElem? fun q => ?_]
    · omega
    rcases eq_or_ne q a with rfl | hqa
    · rw [h1, hu, hw]
    rcases eq_or_ne q (a + 1) with rfl | hqa'
    · rw [h2, hu, hw]
    · exact swapAt_getElem? f hqa hqa'
  cases u with
  | false =>
    obtain rfl : w = true := by simpa using huw.symm
    have := length_shuffleLetters_of_descent f a 0 ⟨hu, hw⟩
    omega
  | true =>
    obtain rfl : w = false := by simpa using huw.symm
    have := length_shuffleLetters_of_descent (swapAt f a) a 0 ⟨h1.trans hw, h2.trans hu⟩
    rw [swapAt_swapAt] at this
    omega

/-- A word sends to the left a set of strands whose shuffle is no longer than the word. -/
lemma leftTargets_spec {L n : ℕ} (hn : n ≤ L) : ∀ (u : List ℕ), (∀ b ∈ u, b + 1 < L) →
    (leftTargets L n u).count true = n ∧
      (shuffleLetters 0 (leftTargets L n u)).length ≤ u.length := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro _
    rw [show leftTargets L n [] = List.replicate n true ++ List.replicate (L - n) false from
      List.ext_getElem (by simp [leftTargets]; omega) fun q h1 h2 => by
        by_cases hq : q < n <;> simp [leftTargets, wordPerm, List.getElem_append, hq]]
    simp [List.count_replicate, shuffleLetters_replicate_append_replicate]
  | append_singleton u a ih =>
    intro hu
    obtain ⟨hc, hl⟩ := ih fun b hb => hu b (List.mem_append_left _ hb)
    have ha : a + 1 < L := hu a (by simp)
    have e : leftTargets L n (u ++ [a]) = swapAt (leftTargets L n u) a := by
      have hlen : (leftTargets L n u).length = L := by simp [leftTargets]
      refine List.ext_getElem? fun q => ?_
      rcases lt_or_ge q L with hq | hq
      · rw [getElem?_leftTargets _ hq, wordPerm_append, Equiv.Perm.mul_apply]
        simp only [wordPerm, mul_one]
        rcases swapAt_getElem?_self (leftTargets L n u) a with ⟨h1, h2⟩ | ⟨-, h2⟩
        swap
        · simp [getElem?_leftTargets _ ha] at h2
        rcases eq_or_ne q a with rfl | hqa
        · rw [h1, getElem?_leftTargets _ ha, Equiv.swap_apply_left]
        rcases eq_or_ne q (a + 1) with rfl | hqa'
        · rw [h2, getElem?_leftTargets _ (by omega), Equiv.swap_apply_right]
        · rw [swapAt_getElem? _ hqa hqa', getElem?_leftTargets _ hq,
            Equiv.swap_apply_of_ne_of_ne hqa hqa']
      · rw [List.getElem?_eq_none (by simpa [leftTargets] using hq),
          List.getElem?_eq_none (by rw [(swapAt_perm _ a).length_eq, hlen]; exact hq)]
    have := length_shuffleLetters_swapAt_le (leftTargets L n u) a
    rw [e, count_swapAt, List.length_append, List.length_singleton]
    exact ⟨hc, by omega⟩

lemma eq_of_forall_getElem?_true : ∀ {f h : List Bool}, f.length = h.length →
    (∀ q : ℕ, f[q]? = some true → h[q]? = some true) → h.count true ≤ f.count true → f = h
  | [], [], _, _, _ => rfl
  | b :: f, c :: h, hl, hsub, hc => by
    have h0 := hsub 0
    have hs : ∀ q, f[q]? = some true → h[q]? = some true := fun q => hsub (q + 1)
    have hle : f.count true ≤ h.count true := by
      clear hc hsub h0
      have hl' : f.length = h.length := by simpa using hl
      clear hl
      induction f generalizing h with
      | nil => simp
      | cons b f ih =>
        cases h with
        | nil => simp at hl'
        | cons c h =>
          have := ih (h := h) (fun q => hs (q + 1)) (by simpa using hl')
          have := hs 0
          cases b <;> cases c <;> simp_all
          omega
    cases b <;> cases c <;> simp at h0 hc ⊢
    · exact eq_of_forall_getElem?_true (by simpa using hl) hs hc
    · omega
    · exact eq_of_forall_getElem?_true (by simpa using hl) hs hc

/-- A subword of a shuffle word that sends the strands of `f` to the left is as long as that of
`f`; it is the whole word only for the shuffle `f` itself. -/
lemma eq_of_sublist_of_targets {f g : List Bool} {u : List ℕ} (hlen : g.length = f.length)
    (hcount : g.count true = f.count true) (hu : u.Sublist (shuffleLetters 0 g))
    (hle : (shuffleLetters 0 g).length ≤ (shuffleLetters 0 f).length)
    (hT : ∀ q, f[q]? = some true → wordPerm u q < f.count true) :
    u = shuffleLetters 0 g ∧ g = f := by
  have hb : ∀ b ∈ u, b + 1 < f.length := fun b hb => by
    have := mem_shuffleLetters (hu.subset hb)
    omega
  obtain ⟨hc, hl⟩ := leftTargets_spec (L := f.length) (n := f.count true)
    (List.count_le_length) u hb
  have hf : f = leftTargets f.length (f.count true) u :=
    eq_of_forall_getElem?_true (by simp [leftTargets]) (fun q hq => by
      have hql : q < f.length := by
        by_contra h
        simp [List.getElem?_eq_none (not_lt.1 h)] at hq
      rw [getElem?_leftTargets _ hql, decide_eq_true (hT q hq)]) hc.le
  rw [← hf] at hl
  have hu' := hu.eq_of_length (le_antisymm hu.length_le (hle.trans hl))
  refine ⟨hu', ?_⟩
  rw [hu', ← hlen, ← hcount, leftTargets_shuffleLetters] at hf
  exact hf.symm

end lists

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ν ν' : I →₀ ℕ}

/-- An evaluation that fixes the variables of the strands and sends the others to polynomials
symmetric in each block commutes with juxtapositions. -/
lemma map_polynomialRepresentation_juxtapose (ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k)
    (hfix : ∀ q < size (ν + ν'), ev (X q) = X q)
    (hsym : ∀ a, a + 1 < size (ν + ν') → a + 1 ≠ size ν → ∀ q, size (ν + ν') ≤ q →
      swapVars a (a + 1) (ev (X q)) = ev (X q))
    (z : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') (v : PolySpace k (ν + ν')) :
    (fun t => ev (polynomialRepresentation P (ν + ν') (juxtapose P ν ν' z) v t)) =
      polynomialRepresentation P (ν + ν') (juxtapose P ν ν' z) fun t => ev (v t) := by
  classical
  let Q : KLRAlgebra P (ν + ν') → Prop := fun r => ∀ v : PolySpace k (ν + ν'),
    (fun t => ev (polynomialRepresentation P (ν + ν') r v t)) =
      polynomialRepresentation P (ν + ν') r fun t => ev (v t)
  have hadd : ∀ r r', Q r → Q r' → Q (r + r') := fun r r' hr hr' v => by
    simp only [map_add, LinearMap.add_apply, ← hr v, ← hr' v]
    funext t
    simp
  have hmul : ∀ r r', Q r → Q r' → Q (r * r') := fun r r' hr hr' v => by
    simp only [map_mul, Module.End.mul_apply]
    rw [← hr' v, ← hr]
  have hzero : Q 0 := fun v => by
    funext t
    simp
  have hscal : ∀ (c : k) r, Q r → Q (c • r) := fun c r hr v => by
    simp only [map_smul, LinearMap.smul_apply, ← hr v]
    funext t
    simp
  have he : ∀ s : Seq (ν + ν'), Q (e P s) := fun s v => by
    funext t
    rcases eq_or_ne t s with rfl | h <;> simp [polynomialRepresentation, e, polyGen, *]
  have hU : Q (concatUnit P ν ν') := by
    unfold concatUnit
    refine Finset.sum_induction _ Q hadd hzero fun p _ => ?_
    exact Finset.sum_induction _ Q hadd hzero fun q _ => he _
  have hx : ∀ a, Q (x P (ν + ν') a * concatUnit P ν ν') := fun a => hmul _ _ (fun v => by
    funext t
    rcases lt_or_ge a (size (ν + ν')) with h | h
    · simp [polynomialRepresentation, x, polyGen, if_pos h, hfix a h, -size_add]
    · simp [x_out P h]) hU
  have hswap : ∀ a, a + 1 < size (ν + ν') → a + 1 ≠ size ν → ∀ p : MvPolynomial ℕ k,
      ev (swapVars a (a + 1) p) = swapVars a (a + 1) (ev p) := fun a ha ha' p => by
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun q => ?_ :
      ev.comp (swapVars a (a + 1)) = (swapVars a (a + 1)).comp ev) p
    rw [AlgHom.comp_apply, AlgHom.comp_apply, swapVars_X]
    rcases lt_or_ge q (size (ν + ν')) with hq | hq
    · rw [hfix q hq, swapVars_X, hfix]
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · rw [hsym a ha ha' q hq, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have htau : ∀ a, a + 1 ≠ size ν → Q (tau P (ν + ν') a * concatUnit P ν ν') := fun a ha =>
    hmul _ _ (fun v => by
      funext t
      rcases lt_or_ge (a + 1) (size (ν + ν')) with h | h
      · simp only [polynomialRepresentation, tau, lift_mk]
        show ev (tauEntry P a t.1 (v (t.swap a))) = tauEntry P a t.1 (ev (v (t.swap a)))
        obtain ⟨l₁, l₂, j, i, hs, hl⟩ := t.exists_split₂ h
        have he : tauEntry P a t.1 = tauLocal P a i j := by
          subst hl
          simp [tauEntry, hs]
        rw [he]
        rcases eq_or_ne i j with rfl | hij
        · simp only [tauLocal, if_true]
          refine mul_left_cancel₀ (sub_ne_zero.2 fun e : X a = X (a + 1) =>
            absurd (X_injective (R := k) e) (by omega)) ?_
          have e₁ := congrArg ev (eq_swapVars_add a (a + 1) (v (t.swap a)))
          have e₂ := eq_swapVars_add a (a + 1) (ev (v (t.swap a)))
          rw [map_add, map_mul, map_sub, hfix a (by omega), hfix (a + 1) h, hswap a h ha] at e₁
          linear_combination e₂ - e₁
        · simp only [tauLocal, if_neg hij, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            LinearMap.mulLeft_apply, map_mul, hswap a h ha]
          congr 1
          induction orientedFactor P i j using MvPolynomial.induction_on with
          | C c => simp [pairEval]
          | add p q hp hq => simp only [pairEval, map_add] at *; rw [hp, hq]
          | mul_X p q hp =>
            simp only [pairEval, map_mul, aeval_X] at *
            fin_cases q <;> simp [hp, hfix a (by omega), hfix (a + 1) h]
      · simp [tau_out P h]) hU
  suffices h : Q (juxtapose P ν ν' z) from h v
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact hzero
  | add y z hy hz => rw [map_add]; exact hadd _ _ hy hz
  | tmul a b =>
    rw [← mul_one a, ← one_mul b, juxtapose_mul_mul]
    refine hmul _ _ ?_ ?_
    · induction a using KLR.induction with
      | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, juxtapose_one]
        exact hscal r _ hU
      | e s =>
        rw [← sum_e P (ν := ν'), TensorProduct.tmul_sum, map_sum]
        exact Finset.sum_induction _ Q hadd hzero fun t _ => by rw [juxtapose_e]; exact he _
      | x c =>
        rcases lt_or_ge c (size ν) with hc | hc
        · rw [juxtapose_x_one P hc]; exact hx c
        · rw [x_out P hc, TensorProduct.zero_tmul, map_zero]; exact hzero
      | tau c =>
        rcases lt_or_ge (c + 1) (size ν) with hc | hc
        · rw [juxtapose_tau_one P hc]; exact htau c (by omega)
        · rw [tau_out P hc, TensorProduct.zero_tmul, map_zero]; exact hzero
      | add p q hp hq => rw [TensorProduct.add_tmul, map_add]; exact hadd _ _ hp hq
      | mul p q hp hq =>
        rw [← one_mul (1 : KLRAlgebra P ν'), juxtapose_mul_mul]; exact hmul _ _ hp hq
    · induction b using KLR.induction with
      | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul, juxtapose_one]
        exact hscal r _ hU
      | e t =>
        rw [← sum_e P (ν := ν), TensorProduct.sum_tmul, map_sum]
        exact Finset.sum_induction _ Q hadd hzero fun s _ => by rw [juxtapose_e]; exact he _
      | x c => rw [juxtapose_one_x]; exact hx _
      | tau c => rw [juxtapose_one_tau]; exact htau _ (by omega)
      | add p q hp hq => rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ hp hq
      | mul p q hp hq =>
        rw [← one_mul (1 : KLRAlgebra P ν), juxtapose_mul_mul]; exact hmul _ _ hp hq

open scoped Classical in
/-- The words of the shuffles of a colour sequence are independent over juxtapositions. -/
theorem eq_zero_of_sum_shuffle_eq_zero (s : Seq (ν + ν'))
    (z : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν')
    (h : ∑ f, juxtapose P ν ν' (z f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
      (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) = 0) :
    ∀ f, z f * e P f.leftSeq ⊗ₜ e P f.rightSeq = 0 := by
  set y := fun f => z f * e P f.leftSeq ⊗ₜ e P f.rightSeq with hy
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun f => y f ≠ 0)
    (fun f => (shuffleLetters 0 f.1).length) ⟨hne.choose, by simpa [hy] using hne.choose_spec⟩
  rw [Finset.mem_filter] at hf
  refine hf.2 (juxtapose_injective P ν ν' ?_)
  rw [map_zero]
  -- the colours on top of the words
  have htop : ∀ g : Shuffle ν ν' s,
      wordSeq (shuffleLetters 0 g.1) s = g.leftSeq.append g.rightSeq :=
    fun g => Seq.ext (by
      have := (crossingWord_shuffleLetters_mem_degreePiece P g.1 s.1 [] s g.length_eq rfl).1
      simpa [Shuffle.leftSeq, Shuffle.rightSeq] using this)
  refine polynomialRepresentation_injective P (polyGen_ext fun t' g => ?_)
  rw [map_zero, LinearMap.zero_apply]
  set t := wordSeq (shuffleLetters 0 f.1) s with ht
  rcases eq_or_ne t t' with rfl | htt
  swap
  · have e₁ : juxtapose P ν ν' (y f) * e P t = juxtapose P ν ν' (y f) := by
      rw [ht, htop, ← juxtapose_e, ← map_mul, hy, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        e_mul_self, e_mul_self]
    rw [← e₁, map_mul, Module.End.mul_apply, polynomialRepresentation_e, if_neg htt, map_zero]
  -- the evaluation
  set L := size (ν + ν') with hL
  set n := size ν with hn
  set m := size ν' with hm
  have hLnm : L = n + m := by rw [hL, size_add]
  obtain ⟨N, hLN, hgN⟩ : ∃ N, L < N ∧ ∀ q ∈ g.vars, q < N :=
    ⟨max L (g.vars.sup id) + 1, by omega, fun q hq => by
      have := Finset.le_sup (f := id) hq
      simp only [id_eq] at this
      omega⟩
  let R : Polynomial (MvPolynomial ℕ k) :=
    ∏ r ∈ Finset.Ico n L, (Polynomial.X - Polynomial.C (X r))
  let ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k :=
    aeval fun q => if N ≤ q ∧ q ≤ N + m then R.coeff (q - N) else X q
  have hfixX : ∀ q, q < N → ev (X q) = X q := fun q hq => by
    simp [ev, show ¬ N ≤ q by omega]
  have hgen : IsGeneric L ev := fun p q hp hq hpq Q hQ => by
    rw [show ev (pairEval Q p q) = pairEval Q p q from ?_, pairEval_eq_rename]
    · refine fun e => hQ (rename_injective _ ?_ (e.trans (map_zero _).symm))
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [pairEval, ← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp [hfixX p (by omega), hfixX q (by omega)]
  -- substituting one fresh variable for the new ones
  let f₀ : ℕ → ℕ := fun q => if N ≤ q ∧ q ≤ N + m then N + m + 1 else q
  have hRcoeff : ∀ j, rename f₀ (R.coeff j) = R.coeff j := fun j => by
    show (rename f₀).toRingHom (R.coeff j) = _
    rw [← Polynomial.coeff_map]
    refine congrArg (Polynomial.coeff · j) ?_
    simp only [R, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun r hr => ?_
    have := (Finset.mem_Ico.1 hr).2
    simp [f₀, show ¬ N ≤ r by omega]
  have hev₀ : ∀ p, rename f₀ (ev p) = ev p := fun p =>
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun q => ?_ : (rename f₀).comp ev = ev) p
  swap
  · simp only [AlgHom.comp_apply, ev, aeval_X]
    split_ifs with hq
    · exact hRcoeff _
    · simp [f₀, hq]
  have h₀ev : ∀ p, ev (rename f₀ p) = rename f₀ p := fun p =>
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun q => ?_ : ev.comp (rename f₀) = rename f₀) p
  swap
  · simp only [AlgHom.comp_apply, rename_X, ev, aeval_X]
    refine if_neg fun hq => ?_
    simp only [f₀] at hq
    split_ifs at hq <;> omega
  have hsymR : ∀ a, a + 1 < L → a + 1 ≠ n → ∀ q, L ≤ q →
      swapVars a (a + 1) (ev (X q)) = ev (X q) := fun a ha han q hq => by
    simp only [ev, aeval_X]
    split_ifs with hqN
    · show (swapVars a (a + 1)).toRingHom (R.coeff _) = _
      rw [← Polynomial.coeff_map]
      refine congrArg (Polynomial.coeff · _) ?_
      simp only [R, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hmem : ∀ r ∈ Finset.Ico n L, Equiv.swap a (a + 1) r ∈ Finset.Ico n L := fun r hr => by
        rw [Finset.mem_Ico] at hr ⊢
        rw [Equiv.swap_apply_def]
        split_ifs <;> omega
      refine Finset.prod_nbij' (Equiv.swap a (a + 1)) (Equiv.swap a (a + 1)) hmem hmem
        (fun r _ => Equiv.swap_apply_self ..) (fun r _ => Equiv.swap_apply_self ..) fun r _ => ?_
      simp
    · rw [swapVars_X, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  -- the polynomial that separates the left sets
  let T := (Finset.range L).filter fun q => f.1[q]? = some true
  let G : MvPolynomial ℕ k :=
    ∏ q ∈ T, ∑ j ∈ Finset.range (m + 1), X (N + j) * X q ^ j
  have hevG : ∀ u : List ℕ, (∀ b ∈ u, b + 1 < L) →
      ev (rename (wordPerm u) G) = ∏ q ∈ T, ∏ r ∈ Finset.Ico n L, (X (wordPerm u q) - X r) := by
    intro u hu
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqL : wordPerm u q < L := by
      by_contra hge
      have := (wordPerm u).injective (wordPerm_eq_self_of_ge hu (not_lt.1 hge))
      rw [Finset.mem_filter, Finset.mem_range] at hq
      omega
    have hdeg : R.natDegree < m + 1 := by
      simp only [R]
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Nat.card_Ico]
      omega
    have hR : R.eval (X (wordPerm u q)) = ∏ r ∈ Finset.Ico n L, (X (wordPerm u q) - X r) := by
      simp [R, Polynomial.eval_prod]
    rw [← hR, Polynomial.eval_eq_sum_range' hdeg, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [map_mul, map_pow, rename_X, wordPerm_eq_self_of_ge hu (show L ≤ N + j by omega),
      hfixX _ (hqL.trans hLN)]
    simp [ev, show j ≤ m by omega]
  have hlet : ∀ g : Shuffle ν ν' s, ∀ b ∈ shuffleLetters 0 g.1, b + 1 < L := fun g b hb => by
    have := mem_shuffleLetters hb
    rw [g.2.1] at this
    omega
  have hvanish : ∀ (g : Shuffle ν ν' s) (p : MvPolynomial ℕ k) (u : List ℕ),
      u.Sublist (shuffleLetters 0 g.1) →
      (shuffleLetters 0 g.1).length ≤ (shuffleLetters 0 f.1).length →
      ¬ (u = shuffleLetters 0 g.1 ∧ g.1 = f.1) → ev (rename (wordPerm u) (G * p)) = 0 := by
    intro g p u hu hle hnot
    have hub : ∀ b ∈ u, b + 1 < L := fun b hb => hlet g b (hu.subset hb)
    rw [map_mul, map_mul, hevG u hub]
    refine mul_eq_zero_of_left ?_ _
    by_contra hprod
    refine hnot (eq_of_sublist_of_targets (by rw [g.2.1, f.2.1])
      (by rw [g.count_true, f.count_true]) hu hle fun q hq => ?_)
    have hqL : q < L := by
      by_contra hge
      simp [List.getElem?_eq_none (f.2.1.trans_le (not_lt.1 hge))] at hq
    by_contra hge
    rw [f.count_true, ← hn, not_lt] at hge
    have hlt : wordPerm u q < L := by
      by_contra hge'
      have := (wordPerm u).injective (wordPerm_eq_self_of_ge hub (not_lt.1 hge'))
      omega
    exact hprod (Finset.prod_eq_zero (i := q) (by simp [T, hqL, hq])
      (Finset.prod_eq_zero (i := wordPerm u q) (Finset.mem_Ico.2 ⟨hge, hlt⟩) (sub_self _)))
  obtain ⟨F, G', hF, hG', hkey⟩ :=
    exists_eval_wordAction_eq P (shuffleLetters 0 f.1) s hgen (hlet f)
  let π := wordPerm (shuffleLetters 0 f.1)
  let K := ev G' * ev (rename π G)
  have hK : K ≠ 0 := mul_ne_zero hG' (by
    rw [hevG _ (hlet f)]
    refine Finset.prod_ne_zero_iff.2 fun q hq => Finset.prod_ne_zero_iff.2 fun r hr => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hq
    have h1 := (wordPerm_shuffleLetters_lt f.1 0 q (by rw [f.2.1]; exact hq.1)).2 hq.2
    rw [Nat.zero_add, Nat.zero_add, f.count_true, ← hn] at h1
    have := (Finset.mem_Ico.1 hr).1
    refine sub_ne_zero.2 fun e => ?_
    have := X_injective e
    omega)
  have hf₀L : ∀ q < L, f₀ q = q := fun q hq => if_neg fun h' => by omega
  obtain ⟨M, hM, ⟨M', hM'⟩, hfM, hsym⟩ := exists_symmetric_multiple hK L (f := f₀) hf₀L
    (fun q hq => by simp only [f₀]; split_ifs <;> omega)
    (by rw [map_mul]; exact congrArg₂ (· * ·) (hev₀ _) (hev₀ _))
  have hevM : ev M = M := by rw [← hfM, h₀ev]
  have hevg : ev g = g := by
    refine (hom_congr_vars (f₁ := ev.toRingHom) (f₂ := RingHom.id _) ?_ ?_ rfl)
    · ext r; simp [ev]
    · intro q hq _
      simpa using hfixX q (hgN q hq)
  let p := rename π.symm (F * (M' * g))
  have hF' : ev (wordAction P (shuffleLetters 0 f.1) s (G * p)) = M * g := by
    have e := hkey (G * p) fun u hu hu' => hvanish f p u hu le_rfl fun e => hu' e.1
    have hπp : rename π p = F * (M' * g) := by
      rw [rename_rename, Equiv.self_comp_symm, rename_id, AlgHom.id_apply]
    rw [map_mul (rename π), hπp, map_mul ev, map_mul ev F] at e
    refine mul_left_cancel₀ hF ?_
    have h2 : K * ev (M' * g) = M * g := by
      have hKK : ev K = K := by
        rw [show K = ev (G' * rename π G) from (map_mul ev _ _).symm]
        simpa only [hev₀] using h₀ev (ev (G' * rename π G))
      have e1 : ev (M * g) = M * g := by rw [map_mul, hevM, hevg]
      rw [← e1, hM', show K * M' * g = K * (M' * g) from mul_assoc _ _ _, map_mul ev K, hKK]
    rw [← h2]
    linear_combination e
  have h' := congrArg (fun r => fun t => ev (polynomialRepresentation P (ν + ν') r
    (Pi.single s (G * p)) t)) h
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, map_sum, LinearMap.sum_apply,
    Finset.sum_apply] at h'
  have hterm : ∀ g : Shuffle ν ν' s, (fun t => ev (polynomialRepresentation P (ν + ν')
      (juxtapose P ν ν' (y g) * (crossingWord P (ν + ν') (shuffleLetters 0 g.1) * e P s))
      (Pi.single s (G * p)) t)) = polynomialRepresentation P (ν + ν') (juxtapose P ν ν' (y g))
        (Pi.single (wordSeq (shuffleLetters 0 g.1) s)
          (ev (wordAction P (shuffleLetters 0 g.1) s (G * p)))) := fun g => by
    rw [map_mul (polynomialRepresentation P (ν + ν')),
      map_mul (polynomialRepresentation P (ν + ν')), Module.End.mul_apply, Module.End.mul_apply,
      polynomialRepresentation_e,
      if_pos rfl, polynomialRepresentation_crossingWord,
      map_polynomialRepresentation_juxtapose P ev (fun q hq => hfixX q (by omega)) hsymR]
    congr 1
    funext t
    exact Pi.apply_single (fun _ => ev) (fun _ => map_zero _) _ _ t
  have hsum : ∑ g : Shuffle ν ν' s, (fun t => ev (polynomialRepresentation P (ν + ν')
      (juxtapose P ν ν' (y g) * (crossingWord P (ν + ν') (shuffleLetters 0 g.1) * e P s))
      (Pi.single s (G * p)) t)) = 0 := by
    refine Eq.trans ?_ h'
    funext t
    simp [Finset.sum_apply, hy]
  rw [Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_eq_single f] at hsum
  · rw [hF', ← ht, show Pi.single t (M * g) = fun t' => M * (Pi.single t g :
      PolySpace k (ν + ν')) t' from funext fun t' => by
        by_cases h : t' = t <;> simp [h],
      polynomialRepresentation_mul_symmetric P le_rfl hsym
        (by rw [strandAlgebra_eq_top]; exact Algebra.mem_top)] at hsum
    funext t'
    exact (mul_eq_zero.1 (congrFun hsum t')).resolve_left hM
  · intro g' _ hgf
    by_cases hz : y g' = 0
    · rw [hz, map_zero, map_zero, LinearMap.zero_apply]
    · have hle := hmax g' (by simpa using hz)
      rw [eval_wordAction_eq_zero P _ s _ hgen (hlet g') fun u hu => hvanish g' p u hu hle
        fun e => hgf (Subtype.ext e.2), Pi.single_zero, map_zero]
  · simp

end Canon.KLR

end
