import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Idempotented
import Mathlib.Tactic.NoncommRing

/-!
# Triangular spanning of the idempotented quantum group

The weight space `1_mu U̇ 1_lam` of the idempotented quantum group is spanned by the classes of
the sorted words `E_{i₁} ⋯ E_{iₘ} F_{j₁} ⋯ F_{jₙ} 1_lam`, and likewise by the classes of the
words `F_{j₁} ⋯ F_{jₙ} E_{i₁} ⋯ E_{iₘ} 1_lam`: the relation
`(E_i F_j - F_j E_i) 1_λ = δ_ij [⟨h_i, λ⟩]_(q_i) 1_λ` moves the letters of one sign to the left of
the letters of the other sign, at the cost of shorter words.

## Main results

* `QuantumGroup.UdotOver.sortedWord e u v`: the word with the letters `(e, i)`, `i ∈ u`, followed
  by the letters `(-e, j)`, `j ∈ v`.
* `QuantumGroup.UdotOver.mkFrom_swap`: the commutation relation on classes of words.
* `QuantumGroup.UdotOver.homSubmodule_eq_span_sortedWord`: the sorted words of weight
  `mu - lam` span `1_mu U̇ 1_lam`.
-/

namespace QuantumGroup

namespace UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The sorted word of sign `e` on two lists of indices: the letters `(e, i)` for `i` in `u`,
followed by the letters `(-e, j)` for `j` in `v`.  For `e = 1` it is
`E_{i₁} ⋯ E_{iₘ} F_{j₁} ⋯ F_{jₙ}`. -/
def sortedWord (e : ℤˣ) (u v : List I) : List (ℤˣ × I) :=
  u.map (fun i => (e, i)) ++ v.map (fun j => (-e, j))

/-- The weight of a word is the weight of its first letter plus the weight of the rest. -/
theorem wt_cons (s : ℤˣ × I) (w : List (ℤˣ × I)) :
    wt α (s :: w) = ((s.1 : ℤˣ) : ℤ) • α s.2 + wt α w := by
  simp [wt]

/-- The monomial of a word is its first letter times the monomial of the rest. -/
theorem word_cons (s : ℤˣ × I) (w : List (ℤˣ × I)) :
    word k (s :: w) = FreeAlgebra.ι k s * word k w := by
  simp [word]

/-- A sorted word whose first list begins with `i` begins with the letter `(e, i)`. -/
theorem sortedWord_cons (e : ℤˣ) (i : I) (u v : List I) :
    sortedWord e (i :: u) v = (e, i) :: sortedWord e u v :=
  rfl

/-- A sorted word with empty first list whose second list begins with `j` begins with the letter
`(-e, j)`. -/
theorem sortedWord_nil_cons (e : ℤˣ) (j : I) (v : List I) :
    sortedWord e [] (j :: v) = (-e, j) :: sortedWord e [] v :=
  rfl

/-- The length of a sorted word is the sum of the lengths of its two lists. -/
theorem length_sortedWord (e : ℤˣ) (u v : List I) :
    (sortedWord e u v).length = u.length + v.length := by
  simp [sortedWord]

/-- The class of a word that begins with the letter `s` is the letter acting on the class of the
rest. -/
theorem mkFrom_word_cons (lam : X) (s : ℤˣ × I) (w : List (ℤˣ × I)) :
    mkFrom C α h k q lam (word k (s :: w)) =
      FreeAlgebra.ι k s • mkFrom C α h k q lam (word k w) := by
  rw [word_cons, smul_mkFrom]

/-- The commutation relation of `U̇` on classes of words: for letters `(e, i)` and `(-e, j)`,
`E_{-e j} E_{e i} w 1_lam = E_{e i} E_{-e j} w 1_lam - e δ_ij [⟨h_i, lam + wt w⟩]_(q_i) w 1_lam`.
For `e = 1` this is `F_j E_i = E_i F_j - δ_ij [⟨h_i, ·⟩]`. -/
theorem mkFrom_swap [DecidableEq I] (lam : X) (e : ℤˣ) (i j : I) (w : List (ℤˣ × I)) :
    mkFrom C α h k q lam (word k ((-e, j) :: (e, i) :: w)) =
      mkFrom C α h k q lam (word k ((e, i) :: (-e, j) :: w)) -
        (if i = j then (((e : ℤˣ) : ℤ) : k) * qInt (q ^ C.d i) (h i (lam + wt α w)) else 0) •
          mkFrom C α h k q lam (word k w) := by
  rw [← mkFrom_smul, ← map_sub, ← sub_eq_zero, ← map_sub, mkFrom_eq_zero_iff]
  rcases Int.units_eq_one_or e with rfl | rfl
  · by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hmem : (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
          FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
          algebraMap k (FreeAlgebra k (ℤˣ × I)) (qInt (q ^ C.d i) (h i (lam + wt α w)))) *
            word k w ∈ relIdeal C α h k q lam :=
        Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨i, w, rfl⟩)))
      have heq : word k ((-1, i) :: (1, i) :: w) -
          (word k ((1, i) :: (-1, i) :: w) -
            ((((1 : ℤˣ) : ℤ) : k) * qInt (q ^ C.d i) (h i (lam + wt α w))) • word k w) =
          -((FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
            FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
            algebraMap k (FreeAlgebra k (ℤˣ × I)) (qInt (q ^ C.d i) (h i (lam + wt α w)))) *
              word k w) := by
        simp only [word_cons, Algebra.smul_def, Units.val_one, Int.cast_one, one_mul]
        noncomm_ring
      rw [heq]
      exact Submodule.neg_mem _ hmem
    · rw [if_neg hij, zero_smul, sub_zero]
      have hmem : (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
          FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i)) * word k w ∈
            relIdeal C α h k q lam :=
        Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨i, j, w, hij, rfl⟩)))
      have heq : word k ((-1, j) :: (1, i) :: w) - word k ((1, i) :: (-1, j) :: w) =
          -((FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
            FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i)) * word k w) := by
        simp only [word_cons]
        noncomm_ring
      rw [heq]
      exact Submodule.neg_mem _ hmem
  · rw [neg_neg]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hmem : (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
          FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
          algebraMap k (FreeAlgebra k (ℤˣ × I)) (qInt (q ^ C.d i) (h i (lam + wt α w)))) *
            word k w ∈ relIdeal C α h k q lam :=
        Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨i, w, rfl⟩)))
      have heq : word k ((1, i) :: (-1, i) :: w) -
          (word k ((-1, i) :: (1, i) :: w) -
            ((((-1 : ℤˣ) : ℤ) : k) * qInt (q ^ C.d i) (h i (lam + wt α w))) • word k w) =
          (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
            FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
            algebraMap k (FreeAlgebra k (ℤˣ × I)) (qInt (q ^ C.d i) (h i (lam + wt α w)))) *
              word k w := by
        simp only [word_cons, Algebra.smul_def, Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, neg_mul, one_mul, map_neg]
        noncomm_ring
      rw [heq]
      exact hmem
    · rw [if_neg hij, zero_smul, sub_zero]
      have hmem : (FreeAlgebra.ι k (1, j) * FreeAlgebra.ι k (-1, i) -
          FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, j)) * word k w ∈
            relIdeal C α h k q lam :=
        Submodule.subset_span
          (Or.inl (Or.inl (Or.inr ⟨j, i, w, fun hji => hij hji.symm, rfl⟩)))
      have heq : word k ((1, j) :: (-1, i) :: w) - word k ((-1, i) :: (1, j) :: w) =
          (FreeAlgebra.ι k (1, j) * FreeAlgebra.ι k (-1, i) -
            FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, j)) * word k w := by
        simp only [word_cons]
        noncomm_ring
      rw [heq]
      exact hmem

/-- The span of the classes of the sorted words of sign `e`, of length at most `n` and of weight
`mu - lam`. -/
noncomputable def sortedSpan (lam mu : X) (e : ℤˣ) (n : ℕ) : Submodule k (From C α h k q lam) :=
  Submodule.span k {x | ∃ u v : List I, u.length + v.length ≤ n ∧
    lam + wt α (sortedWord e u v) = mu ∧ x = mkFrom C α h k q lam (word k (sortedWord e u v))}

/-- The class of a sorted word lies in the span of the sorted words of its weight and of at
least its length. -/
theorem mkFrom_sortedWord_mem (lam : X) (e : ℤˣ) (u v : List I) {n : ℕ}
    (hn : u.length + v.length ≤ n) :
    mkFrom C α h k q lam (word k (sortedWord e u v)) ∈
      sortedSpan C α h k q lam (lam + wt α (sortedWord e u v)) e n :=
  Submodule.subset_span ⟨u, v, hn, rfl, rfl⟩

/-- A letter of the leading sign maps the span of sorted words into the span of sorted words
that are one letter longer. -/
theorem smul_mem_sortedSpan (lam mu : X) (e : ℤˣ) (i : I) {n : ℕ}
    {x : From C α h k q lam} (hx : x ∈ sortedSpan C α h k q lam mu e n) :
    FreeAlgebra.ι k (e, i) • x ∈
      sortedSpan C α h k q lam (mu + ((e : ℤˣ) : ℤ) • α i) e (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, hl, hw, rfl⟩ := hx
    rw [← mkFrom_word_cons, ← sortedWord_cons]
    refine Submodule.subset_span ⟨i :: u, v, ?_, ?_, rfl⟩
    · rw [List.length_cons]; omega
    · rw [sortedWord_cons, wt_cons, ← hw]; abel
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

/-- The class of every word lies in the span of the classes of the sorted words of the same
weight that are not longer. -/
theorem mkFrom_word_mem_sortedSpan (lam : X) (e : ℤˣ) :
    ∀ (n : ℕ) (w : List (ℤˣ × I)), w.length ≤ n →
      mkFrom C α h k q lam (word k w) ∈ sortedSpan C α h k q lam (lam + wt α w) e n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    rcases w with _ | ⟨s, w⟩
    · exact mkFrom_sortedWord_mem C α h k q lam e [] [] (Nat.zero_le _)
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rw [List.length_cons] at hw; omega⟩
      have hwn : w.length ≤ n := by rw [List.length_cons] at hw; omega
      have hrest := ih n (Nat.lt_succ_self n) w hwn
      obtain ⟨e', i⟩ := s
      rw [mkFrom_word_cons, wt_cons]
      have he' : e' = e ∨ e' = -e := by
        rcases Int.units_eq_one_or e' with rfl | rfl <;>
          rcases Int.units_eq_one_or e with rfl | rfl <;> simp
      rcases he' with rfl | rfl
      · have := smul_mem_sortedSpan C α h k q lam _ e' i hrest
        rwa [add_assoc, add_comm (wt α w)] at this
      · -- a letter of the other sign: move it to the right of the leading letters
        have key : ∀ x ∈ sortedSpan C α h k q lam (lam + wt α w) e n,
            FreeAlgebra.ι k (-e, i) • x ∈
              sortedSpan C α h k q lam (lam + (((-e : ℤˣ) : ℤ) • α i + wt α w)) e (n + 1) := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨u, v, hl, hwt, rfl⟩ := hx
            have hwt0 : wt α w = wt α (sortedWord e u v) := (add_left_cancel hwt).symm
            rcases u with _ | ⟨j, u⟩
            · rw [← mkFrom_word_cons, ← sortedWord_nil_cons]
              refine Submodule.subset_span ⟨[], i :: v, ?_, ?_, rfl⟩
              · rw [List.length_cons]; simpa using hl
              · rw [sortedWord_nil_cons, wt_cons, hwt0]
            · rw [sortedWord_cons, wt_cons] at hwt0
              rw [sortedWord_cons, ← mkFrom_word_cons, mkFrom_swap]
              have hlen : u.length + v.length + 1 ≤ n := by
                rw [List.length_cons] at hl; omega
              refine Submodule.sub_mem _ ?_ ?_
              · rw [mkFrom_word_cons]
                have h1 := ih n (Nat.lt_succ_self n) ((-e, i) :: sortedWord e u v)
                  (by rw [List.length_cons, length_sortedWord]; exact hlen)
                have h2 := smul_mem_sortedSpan C α h k q lam _ e j h1
                have hwt' : lam + wt α ((-e, i) :: sortedWord e u v) + ((e : ℤˣ) : ℤ) • α j =
                    lam + (((-e : ℤˣ) : ℤ) • α i + wt α w) := by
                  rw [wt_cons, hwt0]
                  abel
                rwa [hwt'] at h2
              · by_cases hji : j = i
                · subst hji
                  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, v, by omega, ?_, rfl⟩)
                  rw [hwt0, Units.val_neg, neg_smul]
                  abel
                · rw [if_neg hji, zero_smul]
                  exact Submodule.zero_mem _
          | zero => rw [smul_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
          | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
        exact key _ hrest

/-- The sorted words of sign `e` and of weight `mu - lam` span the weight space `1_mu U̇ 1_lam`:
for `e = 1` these are the words `E_{i₁} ⋯ E_{iₘ} F_{j₁} ⋯ F_{jₙ} 1_lam`, for `e = -1` the words
`F_{j₁} ⋯ F_{jₙ} E_{i₁} ⋯ E_{iₘ} 1_lam`. -/
theorem homSubmodule_eq_span_sortedWord (lam mu : X) (e : ℤˣ) :
    homSubmodule C α h k q lam mu = Submodule.span k {x | ∃ u v : List I,
      lam + wt α (sortedWord e u v) = mu ∧
        x = mkFrom C α h k q lam (word k (sortedWord e u v))} := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro x ⟨w, hw, rfl⟩
    have hmem := mkFrom_word_mem_sortedSpan C α h k q lam e w.length w le_rfl
    rw [hw] at hmem
    refine Submodule.span_mono (fun x hx => ?_) hmem
    obtain ⟨u, v, _, hwt, hx'⟩ := hx
    exact ⟨u, v, hwt, hx'⟩
  · apply Submodule.span_mono
    rintro x ⟨u, v, hw, rfl⟩
    exact ⟨sortedWord e u v, hw, rfl⟩

/-- Induction principle for the weight spaces of `U̇`: a property of the elements of `U̇ 1_lam`
that holds for the classes of the sorted words of sign `e` and weight `mu - lam` and is stable
under sums and scalar multiples holds on all of `1_mu U̇ 1_lam`. -/
theorem sortedWord_induction (lam mu : X) (e : ℤˣ) {P : From C α h k q lam → Prop}
    (hword : ∀ u v : List I, lam + wt α (sortedWord e u v) = mu →
      P (mkFrom C α h k q lam (word k (sortedWord e u v))))
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : k) x, P x → P (c • x))
    {x : From C α h k q lam} (hx : x ∈ homSubmodule C α h k q lam mu) : P x := by
  rw [homSubmodule_eq_span_sortedWord C α h k q lam mu e] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, hw, rfl⟩ := hx
    exact hword u v hw
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

end UdotOver

end QuantumGroup

