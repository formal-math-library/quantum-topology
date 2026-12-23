/-
The trace of a braid word to first order in the deformation parameter.
-/
import Canon.Lemmas.QuantumInvariant.MarkovTrace
import Canon.Lemmas.QuantumInvariant.FlipValue
import Canon.Lemmas.QuantumInvariant.PermTensor
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.ReshetikhinTuraev.LabelledLinking
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The trace of a braid word to first order

Let a matrix of power series on the tensor square be the flip times `1 + h M` modulo `h²`, and let
`G` be `1 + h G₁` with `G₁` of trace `0`.  The trace of a braid word for this matrix, against the
tensor power of `G`, is the number of the states fixed by the permutation of the word modulo `h`,
and its coefficient of `h` is a multiple of the twisted trace of `M`: each crossing of a component
with itself adds it with the sign of the crossing, and, when `M` has trace `0`, a crossing of two
components adds nothing.

## Main results

* `QuantumInvariant.card_mul_trace_pair_mul_permTensor`: the trace of a matrix on two sites
  followed by a permutation of the sites.
* `QuantumInvariant.coeff_trace_wordProd`: the coefficient of `h`.
-/

open PowerSeries

namespace QuantumInvariant

open SiteMatrix IsLinkValue

section Cycles

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : Equiv.Perm κ) {a b : κ}

/-- The orbit of `x` under `σ` meets `a` before it meets `b`. -/
def Hits (a b x : κ) : Prop := ∃ k : ℕ, (σ ^ k) x = a ∧ ∀ l < k, (σ ^ l) x ≠ b

omit [Fintype κ] [DecidableEq κ] in
/-- Outside `a` and `b` the relation is invariant under `σ`. -/
theorem hits_apply_iff {x : κ} (hxa : x ≠ a) (hxb : x ≠ b) :
    Hits σ a b (σ x) ↔ Hits σ a b x := by
  constructor
  · rintro ⟨k, hk, hl⟩
    refine ⟨k + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hk], fun l hlk => ?_⟩
    rcases l with _ | l
    · exact hxb
    · rw [pow_succ, Equiv.Perm.mul_apply]
      exact hl l (by omega)
  · rintro ⟨_ | k, hk, hl⟩
    · exact absurd hk hxa
    · refine ⟨k, by rw [← hk, pow_succ, Equiv.Perm.mul_apply], fun l hlk => ?_⟩
      have h := hl (l + 1) (by omega)
      rwa [pow_succ, Equiv.Perm.mul_apply] at h

omit [Fintype κ] [DecidableEq κ] in
/-- A function fixed by `σ` outside `a` and `b` takes on `x` its value at the first of these in
the orbit of `x`. -/
theorem eq_of_hits {ι : Type*} {f : κ → ι} (hf : ∀ l, l ≠ a → l ≠ b → f l = f (σ l)) {x : κ}
    (h : Hits σ a b x) : f x = f a := by
  obtain ⟨k, hk, hl⟩ := h
  induction k generalizing x with
  | zero => rw [show x = a from hk]
  | succ k ih =>
    by_cases hxa : x = a
    · rw [hxa]
    · rw [hf x hxa (hl 0 (Nat.succ_pos k))]
      refine ih (by rw [← hk, pow_succ, Equiv.Perm.mul_apply]) fun l hlk => ?_
      have h := hl (l + 1) (by omega)
      rwa [pow_succ, Equiv.Perm.mul_apply] at h

/-- When `a` and `b` lie in one cycle, the orbit of `σ a` meets `b` first. -/
theorem hits_apply_of_sameCycle (h : σ.SameCycle a b) : Hits σ b a (σ a) := by
  classical
  have hex : ∃ k : ℕ, (σ ^ k) (σ a) = b :=
    ((Equiv.Perm.sameCycle_apply_left).2 h).exists_nat_pow_eq
  refine ⟨Nat.find hex, Nat.find_spec hex, fun l hl hla => ?_⟩
  refine Nat.find_min hex (m := Nat.find hex - (l + 1)) (by omega) ?_
  conv_rhs => rw [← Nat.find_spec hex,
    show Nat.find hex = (Nat.find hex - (l + 1) + 1) + l from by omega, pow_add,
    Equiv.Perm.mul_apply, hla, pow_succ, Equiv.Perm.mul_apply]

omit [DecidableEq κ] in
/-- When `a` and `b` lie in different cycles, the orbit of `σ a` meets `a` first. -/
theorem hits_apply_of_not_sameCycle (h : ¬ σ.SameCycle a b) : Hits σ a b (σ a) := by
  obtain ⟨k, hk⟩ := ((Equiv.Perm.sameCycle_apply_left).2
    (Equiv.Perm.SameCycle.refl σ a)).exists_nat_pow_eq
  exact ⟨k, hk, fun l _ hl =>
    h ((Equiv.Perm.sameCycle_apply_left).1 ⟨(l : ℤ), by rw [zpow_natCast, hl]⟩)⟩

end Cycles

section Trace

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The number of states fixed by `σ` outside `a` and `b` does not depend on their values
there. -/
theorem card_filter_eq {a b : κ} (hab : a ≠ b) (σ : Equiv.Perm κ) (p q : ι × ι) :
    (Finset.univ.filter fun f : κ → ι =>
        (∀ l, l ≠ a → l ≠ b → f l = f (σ l)) ∧ (f a, f b) = p).card =
      (Finset.univ.filter fun f : κ → ι =>
        (∀ l, l ≠ a → l ≠ b → f l = f (σ l)) ∧ (f a, f b) = q).card := by
  classical
  have hb : ¬ Hits σ a b b := by
    rintro ⟨_ | k, hk, hl⟩
    · exact hab hk.symm
    · exact hl 0 (Nat.succ_pos k) rfl
  have ha : Hits σ a b a := ⟨0, rfl, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
  let T : (κ → ι) → κ → ι := fun f j =>
    if Hits σ a b j then Equiv.swap p.1 q.1 (f j) else Equiv.swap p.2 q.2 (f j)
  have hT : ∀ f, T (T f) = f := fun f => funext fun j => by
    simp only [T]
    split_ifs <;> simp
  have hS : ∀ f, (∀ l, l ≠ a → l ≠ b → f l = f (σ l)) →
      ∀ l, l ≠ a → l ≠ b → T f l = T f (σ l) := fun f hf l hla hlb => by
    simp only [T, hits_apply_iff σ hla hlb, ← hf l hla hlb]
  refine Finset.card_bij' (fun f _ => T f) (fun f _ => T f) ?_ ?_ (fun f _ => hT f)
    (fun f _ => hT f)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hf ⊢
    refine ⟨hS f hf.1, ?_, ?_⟩
    · simp [T, ha, hf.2.1]
    · simp [T, hb, hf.2.2]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hf ⊢
    refine ⟨hS f hf.1, ?_, ?_⟩
    · simp [T, ha, hf.2.1]
    · simp [T, hb, hf.2.2]

/-- The trace of a matrix on two sites followed by a permutation: a multiple of the twisted trace
when the two sites lie in one cycle, and of the trace when they do not. -/
theorem exists_trace_pair_mul_permTensor {a b : κ} (hab : a ≠ b) (π : Equiv.Perm κ) :
    ∃ N : K, ∀ M : Matrix (ι × ι) (ι × ι) K,
      (pair a b M * permTensor π fun _ => (1 : Matrix ι ι K)).trace =
        (if π.SameCycle a b then ∑ p, M p p.swap else M.trace) * N := by
  classical
  set S : Finset (κ → ι) :=
    Finset.univ.filter fun f => ∀ l, l ≠ a → l ≠ b → f l = f (π⁻¹ l) with hS
  have hdiag : ∀ (M : Matrix (ι × ι) (ι × ι) K) (f : κ → ι),
      (pair a b M * permTensor π fun _ => (1 : Matrix ι ι K)) f f =
        pair a b M f (f ∘ ⇑π⁻¹) := by
    intro M f
    rw [Matrix.mul_apply, Finset.sum_eq_single (f ∘ ⇑π⁻¹)]
    · rw [permTensor_apply, Finset.prod_eq_one, mul_one]
      intro l _
      rw [Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Matrix.one_apply_eq]
    · intro g _ hg
      rw [permTensor_apply]
      obtain ⟨l, hl⟩ : ∃ l, g l ≠ f (π⁻¹ l) := Function.ne_iff.1 hg
      rw [Finset.prod_eq_zero (Finset.mem_univ (π⁻¹ l)), mul_zero]
      rw [Equiv.Perm.inv_def] at hl ⊢
      rw [Equiv.apply_symm_apply]
      exact Matrix.one_apply_ne hl
    · simp
  rcases isEmpty_or_nonempty (ι × ι) with h0 | ⟨⟨p₀⟩⟩
  · refine ⟨0, fun M => ?_⟩
    have : IsEmpty (κ → ι) := ⟨fun f => h0.false (f a, f b)⟩
    simp [Matrix.trace]
  refine ⟨((Finset.univ.filter fun f : κ → ι =>
    (∀ l, l ≠ a → l ≠ b → f l = f (π⁻¹ l)) ∧ (f a, f b) = p₀).card : K), fun M => ?_⟩
  let F : ι × ι → K := fun p => if π.SameCycle a b then M p p.swap else M p p
  have hF : ∀ f ∈ S, pair a b M f (f ∘ ⇑π⁻¹) = F (f a, f b) := by
    intro f hf
    rw [hS, Finset.mem_filter] at hf
    rw [pair_apply, if_pos (fun l h1 h2 => by simpa using hf.2 l h1 h2)]
    have hf' : ∀ l, l ≠ b → l ≠ a → f l = f (π⁻¹ l) := fun l h1 h2 => hf.2 l h2 h1
    simp only [F, Function.comp_apply]
    split_ifs with h
    · rw [eq_of_hits _ hf' (hits_apply_of_sameCycle _ (Equiv.Perm.sameCycle_inv.2 h)),
        eq_of_hits _ hf.2 (hits_apply_of_sameCycle _ (Equiv.Perm.sameCycle_inv.2 h).symm)]
      rfl
    · rw [eq_of_hits _ hf.2 (hits_apply_of_not_sameCycle _ fun hh =>
          h (Equiv.Perm.sameCycle_inv.1 hh)),
        eq_of_hits _ hf' (hits_apply_of_not_sameCycle _ fun hh =>
          h (Equiv.Perm.sameCycle_inv.1 hh.symm))]
  rw [Matrix.trace, ← Finset.sum_subset (Finset.subset_univ S) fun f _ hf => ?_,
    Finset.sum_congr rfl (g := fun f => F (f a, f b)) fun f hf =>
      (Matrix.diag_apply _ f).trans ((hdiag M f).trans (hF f hf)),
    ← Finset.sum_fiberwise S (fun f => (f a, f b)) fun f => F (f a, f b)]
  · rw [← show ∑ p, F p = if π.SameCycle a b then ∑ p, M p p.swap else M.trace by
      simp only [F]; split_ifs <;> rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun f hf => congrArg F (Finset.mem_filter.1 hf).2, Finset.sum_const,
      nsmul_eq_mul, hS, Finset.filter_filter, card_filter_eq hab π⁻¹ p p₀, mul_comm]
  · rw [Matrix.diag_apply, hdiag, pair_apply, if_neg]
    intro h
    exact hf (by rw [hS, Finset.mem_filter]
                 exact ⟨Finset.mem_univ f, fun l h1 h2 => by simpa using h l h1 h2⟩)

/-- **Crossings seen to first order.**  When `M` has trace zero, the trace of `M` on two sites
followed by a permutation is, up to the factor of the dimension, the twisted trace of `M` times
the trace of the permutation if the sites lie in one cycle, and zero otherwise. -/
theorem card_mul_trace_pair_mul_permTensor {a b : κ} (hab : a ≠ b) (π : Equiv.Perm κ)
    {M : Matrix (ι × ι) (ι × ι) K} (hM : M.trace = 0) :
    (Fintype.card ι : K) * (pair a b M * permTensor π fun _ => (1 : Matrix ι ι K)).trace =
      if π.SameCycle a b then
        (∑ p, M p p.swap) * (permTensor π fun _ => (1 : Matrix ι ι K)).trace
      else 0 := by
  obtain ⟨N, hN⟩ := exists_trace_pair_mul_permTensor (K := K) (ι := ι) hab π
  rw [hN M]
  split_ifs with h
  · have h1 := hN 1
    rw [if_pos h, pair_one, one_mul] at h1
    have h2 : ∑ p : ι × ι, (1 : Matrix (ι × ι) (ι × ι) K) p p.swap = Fintype.card ι := by
      rw [Fintype.sum_prod_type]
      have h3 : ∀ x y : ι, (1 : Matrix (ι × ι) (ι × ι) K) (x, y) (x, y).swap =
          if x = y then 1 else 0 := fun x y => by
        rw [Prod.swap_prod_mk, Matrix.one_apply]
        exact if_congr ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]⟩ rfl rfl
      simp [h3]
    rw [h1, h2]
    ring
  · rw [hM, zero_mul, mul_zero]

end Trace

section Word

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The operator of a braid word over a commutative ring, for a matrix `M` at the letters and
`M'` at their inverses. -/
def wordProd (M M' : Matrix (ι × ι) (ι × ι) R) :
    List (Fin (n - 1) × Bool) → Matrix (Fin n → ι) (Fin n → ι) R
  | [] => 1
  | l :: w => wordProd M M' w * pair (fstSlot l.1) (sndSlot l.1) (if l.2 then M else M')

omit [Fintype ι] in
/-- The operator on two sites commutes with a ring map applied to the entries. -/
theorem map_pair {S : Type*} [CommRing S] (φ : R →+* S) (a b : Fin n)
    (X : Matrix (ι × ι) (ι × ι) R) : (pair a b X).map φ = pair a b (X.map φ) := by
  ext f g
  rw [Matrix.map_apply, pair_apply, pair_apply]
  split_ifs <;> simp

/-- A ring map carries the operator of a word to that of the mapped matrices. -/
theorem map_wordProd {S : Type*} [CommRing S] (φ : R →+* S) (M M' : Matrix (ι × ι) (ι × ι) R)
    (w : List (Fin (n - 1) × Bool)) :
    (wordProd M M' w).map φ = wordProd (M.map φ) (M'.map φ) w := by
  induction w with
  | nil => exact Matrix.map_one φ (map_zero φ) (map_one φ)
  | cons l w ih =>
    rw [wordProd, wordProd, Matrix.map_mul, ih, map_pair]
    split_ifs <;> rfl

/-- Over a field the operator of a word is that of the link invariant. -/
theorem wordOp_eq_wordProd {K : Type*} [Field K] (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (n - 1) × Bool)) : IsLinkValue.wordOp c w = wordProd c c⁻¹ w := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [IsLinkValue.wordOp, wordProd, ih, siteOp_eq_pair]

omit [Fintype ι] in
/-- The sites of the exchange of the factors in a letter: the transposition of the letter. -/
theorem pair_flipMatrix_eq_permTensor {K : Type*} [Field K] (i : Fin (n - 1)) :
    pair (fstSlot i) (sndSlot i) (flipMatrix ι K) =
      permTensor (Braid.BraidGroup.adjSwap n i) fun _ => (1 : Matrix ι ι K) := by
  have h : flipMatrix ι K = Matrix.of fun a b : ι × ι =>
      (1 : Matrix ι ι K) a.1 b.2 * (1 : Matrix ι ι K) a.2 b.1 := by
    ext a b
    rw [flipMatrix_apply, Matrix.of_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  rw [h, pair_eq_permTensor (fstSlot_ne_sndSlot i)]
  congr
  funext m
  split_ifs <;> rfl

/-- For the exchange of the factors the operator of a word is the permutation of the word. -/
theorem wordProd_flipMatrix {K : Type*} [Field K] (w : List (Fin (n - 1) × Bool)) :
    wordProd (flipMatrix ι K) (flipMatrix ι K) w =
      permTensor (Braid.strandPerm w) fun _ => (1 : Matrix ι ι K) := by
  induction w with
  | nil => rw [wordProd, Braid.strandPerm_nil, permTensor_one]
  | cons l w ih =>
    rw [wordProd, ite_self, ih, pair_flipMatrix_eq_permTensor, permTensor_mul,
      Braid.strandPerm_cons]
    simp

end Word

section Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {M M' : Matrix (ι × ι) (ι × ι) ℂ⟦X⟧} {A : Matrix (ι × ι) (ι × ι) ℂ}

/-- The coefficient of `h` of a product of matrices of series. -/
theorem map_coeff_one_mul {κ : Type*} [Fintype κ] (P Q : Matrix κ κ ℂ⟦X⟧) :
    (P * Q).map (coeff 1) =
      P.map constantCoeff * Q.map (coeff 1) + P.map (coeff 1) * Q.map constantCoeff := by
  ext a b
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
    coeff_one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

omit [Fintype ι] in
/-- The coefficient of `h` of an operator on two sites. -/
theorem map_coeff_one_pair (a b : Fin n) (X : Matrix (ι × ι) (ι × ι) ℂ⟦X⟧) :
    (pair a b X).map (coeff 1) = pair a b (X.map (coeff 1)) := by
  ext f g
  rw [Matrix.map_apply, pair_apply, pair_apply]
  split_ifs <;> simp

/-- **The trace of a word to first order.**  Let `M` be the flip times `1 + h A` modulo `h²` and
`M'` its inverse, `(1 - h A)` times the flip, with `A` of trace zero.  Then `card ι` times the
coefficient of `h` of the trace of a word followed by a permutation `σ` of the sites is the
twisted trace of `A` times the signed count of the crossings in which the two strands lie on one
cycle, times the trace of the whole permutation. -/
theorem card_mul_trace_map_coeff_one_wordProd_mul
    (hM : M.map constantCoeff = flipMatrix ι ℂ) (hM' : M'.map constantCoeff = flipMatrix ι ℂ)
    (h₁ : M.map (coeff 1) = flipMatrix ι ℂ * A) (h₁' : M'.map (coeff 1) = -(A * flipMatrix ι ℂ))
    (hA : A.trace = 0) {W : Type*} [DecidableEq W] (w : List (Fin (n - 1) × Bool))
    (σ : Equiv.Perm (Fin n)) (lab : Fin n → W)
    (hlab : ∀ x y, (σ * Braid.strandPerm w).SameCycle x y ↔ lab x = lab y) :
    (Fintype.card ι : ℂ) * (((wordProd M M' w).map (coeff 1)) *
        permTensor σ fun _ => (1 : Matrix ι ι ℂ)).trace =
      (Braid.weightedExponent (fun x y => if x = y then 1 else 0) w lab : ℤ) *
        ((∑ p, A p p.swap) *
          (permTensor (σ * Braid.strandPerm w) fun _ => (1 : Matrix ι ι ℂ)).trace) := by
  induction w generalizing σ lab with
  | nil =>
    have h : ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ⟦X⟧).map (coeff 1)) = 0 := by
      ext f g
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs <;> simp
    rw [wordProd, h, zero_mul, Matrix.trace_zero, mul_zero, Braid.weightedExponent_nil]
    simp
  | cons l w ih =>
    obtain ⟨i, ε⟩ := l
    have hsw : (Braid.BraidGroup.adjSwap n i) * Braid.BraidGroup.adjSwap n i = 1 :=
      Equiv.swap_mul_self _ _
    have hconj : ∀ a b c : Equiv.Perm (Fin n),
        (permTensor (a * b * c) fun _ => (1 : Matrix ι ι ℂ)).trace =
          (permTensor (c * a * b) fun _ => (1 : Matrix ι ι ℂ)).trace := fun a b c => by
      have e : ∀ p q : Equiv.Perm (Fin n), (permTensor (p * q) fun _ => (1 : Matrix ι ι ℂ)) =
          (permTensor p fun _ => (1 : Matrix ι ι ℂ)) *
            permTensor q fun _ => (1 : Matrix ι ι ℂ) := fun p q => by
        rw [permTensor_mul]; simp
      rw [e, Matrix.trace_mul_comm, ← e, mul_assoc]
    have hW : (wordProd M M' w).map constantCoeff =
        permTensor (Braid.strandPerm w) fun _ => (1 : Matrix ι ι ℂ) := by
      rw [map_wordProd, hM, hM', wordProd_flipMatrix]
    rw [wordProd, map_coeff_one_mul, hW, map_coeff_one_pair, map_pair, Matrix.add_mul,
      Matrix.trace_add, mul_add, Braid.weightedExponent_cons, Braid.strandPerm_cons]
    have hX : (if ε then M else M').map constantCoeff = flipMatrix ι ℂ := by
      split_ifs <;> assumption
    rw [hX, pair_flipMatrix_eq_permTensor,
      Matrix.mul_assoc ((wordProd M M' w).map (coeff 1)), permTensor_mul]
    simp only [mul_one]
    have hlab2 : ∀ x y, ((Braid.BraidGroup.adjSwap n i * σ) * Braid.strandPerm w).SameCycle x y ↔
        (lab ∘ Braid.BraidGroup.adjSwap n i) x = (lab ∘ Braid.BraidGroup.adjSwap n i) y := by
      intro x y
      have e : Braid.BraidGroup.adjSwap n i * σ * Braid.strandPerm w =
          Braid.BraidGroup.adjSwap n i * (σ * (Braid.strandPerm w *
            Braid.BraidGroup.adjSwap n i)) * (Braid.BraidGroup.adjSwap n i)⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel, mul_one]
      rw [Function.comp_apply, Function.comp_apply, ← hlab, Braid.strandPerm_cons, e,
        Equiv.Perm.sameCycle_conj]
      simp [Braid.BraidGroup.adjSwap]
    rw [ih _ _ hlab2, Int.cast_add, add_mul]
    have htot : (permTensor (Braid.BraidGroup.adjSwap n i * σ * Braid.strandPerm w)
          fun _ => (1 : Matrix ι ι ℂ)).trace =
        (permTensor (σ * (Braid.strandPerm w * Braid.BraidGroup.adjSwap n i))
          fun _ => (1 : Matrix ι ι ℂ)).trace := by
      rw [← mul_assoc, hconj σ]
    rw [htot]
    congr 1
    simp only [Braid.strandPerm_cons] at hlab
    cases ε with
    | true =>
      simp only [if_true]
      rw [h₁, pair_mul (fstSlot_ne_sndSlot i), pair_flipMatrix_eq_permTensor,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        permTensor_mul, permTensor_mul, Matrix.trace_mul_comm]
      simp only [mul_one]
      rw [card_mul_trace_pair_mul_permTensor (fstSlot_ne_sndSlot i) _ hA, mul_assoc σ]
      have hs : (σ * (Braid.strandPerm w * Braid.BraidGroup.adjSwap n i)).SameCycle
            (fstSlot i) (sndSlot i) ↔ lab (fstSlot i) = lab (sndSlot i) := hlab _ _
      change _ = ((if lab (fstSlot i) = lab (sndSlot i) then (1 : ℤ) else 0 : ℤ) : ℂ) * _
      simp only [hs]
      split_ifs <;> simp
    | false =>
      simp only [if_false, Bool.false_eq_true]
      rw [h₁', show -(A * flipMatrix ι ℂ) = (-A) * flipMatrix ι ℂ by simp,
        pair_mul (fstSlot_ne_sndSlot i), pair_flipMatrix_eq_permTensor]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, permTensor_mul, Matrix.trace_mul_comm,
        Matrix.mul_assoc, permTensor_mul]
      simp only [mul_one]
      rw [card_mul_trace_pair_mul_permTensor (fstSlot_ne_sndSlot i) _
        (by rw [Matrix.trace_neg, hA, neg_zero])]
      have hs : (Braid.BraidGroup.adjSwap n i * σ * Braid.strandPerm w).SameCycle
            (fstSlot i) (sndSlot i) ↔ lab (sndSlot i) = lab (fstSlot i) := by
        rw [hlab2]
        simp [Braid.BraidGroup.adjSwap, fstSlot, sndSlot]
      change _ = ((-(if lab (sndSlot i) = lab (fstSlot i) then (1 : ℤ) else 0) : ℤ) : ℂ) * _
      simp only [hs, htot]
      split_ifs <;> simp [Matrix.neg_apply, Finset.sum_neg_distrib]

omit [DecidableEq ι] in
/-- The coefficient of `h` of a product of series with constant terms `c`. -/
theorem coeff_one_prod {κ : Type*} [DecidableEq κ] (S : Finset κ) (f : κ → ℂ⟦X⟧) :
    coeff 1 (∏ j ∈ S, f j) =
      ∑ j ∈ S, coeff 1 (f j) * ∏ l ∈ S.erase j, constantCoeff (f l) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, coeff_one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      map_prod, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hja : a ≠ j := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hja, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- The tensor power of `1 + h G₁`, with `G₁` of trace zero, adds nothing to first order. -/
theorem trace_map_coeff_one_prod_mul_permTensor {G : Matrix ι ι ℂ⟦X⟧}
    (hG : G.map constantCoeff = 1) (hG₁ : (G.map (coeff 1)).trace = 0)
    (π : Equiv.Perm (Fin n)) :
    (((Matrix.of fun f g : Fin n → ι => ∏ j, G (f j) (g j)).map (coeff 1)) *
      permTensor π fun _ => (1 : Matrix ι ι ℂ)).trace = 0 := by
  classical
  have hGc : ∀ x y, constantCoeff (G x y) = if x = y then 1 else 0 := fun x y => by
    rw [← Matrix.map_apply (f := constantCoeff), hG, Matrix.one_apply]
  have hd : ∀ f : Fin n → ι, ((((Matrix.of fun f g : Fin n → ι => ∏ j, G (f j) (g j)).map
      (coeff 1)) * permTensor π fun _ => (1 : Matrix ι ι ℂ))) f f =
      ∑ j, (if ∀ l, f l = f (π⁻¹ l) then coeff 1 (G (f j) (f j)) else 0) := by
    intro f
    rw [Matrix.mul_apply, Finset.sum_eq_single (f ∘ ⇑π⁻¹)]
    · rw [permTensor_apply, Finset.prod_eq_one (fun l _ => by
        rw [Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
          Matrix.one_apply_eq]),
        mul_one, Matrix.map_apply, Matrix.of_apply, coeff_one_prod]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, hGc, Finset.prod_boole, Finset.mem_erase, Finset.mem_univ,
        and_true]
      by_cases h : ∀ l, l ≠ j → f l = f (π⁻¹ l)
      · have hj : f (π⁻¹ j) = f j := eq_of_hits π⁻¹ (fun l h1 _ => h l h1)
          (hits_apply_of_sameCycle π⁻¹ (Equiv.Perm.SameCycle.refl π⁻¹ j))
        rw [if_pos h, if_pos (fun l => (em (l = j)).elim (fun e => by rw [e, hj]) (h l)), hj,
          mul_one]
      · rw [if_neg h, if_neg (fun h' => h fun l _ => h' l), mul_zero]
    · intro g _ hg
      obtain ⟨l, hl⟩ : ∃ l, g l ≠ f (π⁻¹ l) := Function.ne_iff.1 hg
      rw [permTensor_apply, Finset.prod_eq_zero (Finset.mem_univ (π⁻¹ l)), mul_zero]
      rw [Equiv.Perm.inv_def] at hl ⊢
      rw [Equiv.apply_symm_apply]
      exact Matrix.one_apply_ne hl
    · simp
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hd]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise _ (fun f => f j)]
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨a₀⟩⟩
  · simp
  have hcard : ∀ a, ((Finset.univ.filter fun f : Fin n → ι => ∀ l, f l = f (π⁻¹ l)).filter
      fun f => f j = a).card = ((Finset.univ.filter fun f : Fin n → ι =>
        ∀ l, f l = f (π⁻¹ l)).filter fun f => f j = a₀).card := fun a => by
    refine Finset.card_bij' (fun f _ => Equiv.swap a a₀ ∘ f) (fun f _ => Equiv.swap a a₀ ∘ f)
      ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hf ⊢
      exact ⟨fun l => congrArg _ (hf.1 l), by rw [hf.2, Equiv.swap_apply_left]⟩
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hf ⊢
      exact ⟨fun l => congrArg _ (hf.1 l), by rw [hf.2, Equiv.swap_apply_right]⟩
    · intro f _; funext l; simp
    · intro f _; funext l; simp
  calc _ = ∑ a, coeff 1 (G a a) * (((Finset.univ.filter fun f : Fin n → ι =>
        ∀ l, f l = f (π⁻¹ l)).filter fun f => f j = a₀).card : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.1 hf).2],
          Finset.sum_const, nsmul_eq_mul, hcard a, mul_comm]
    _ = 0 := by
        rw [← Finset.sum_mul, show ∑ a, coeff 1 (G a a) = 0 from hG₁, zero_mul]

/-- The trace of a permutation of the tensor factors by a word: a factor of the dimension for each
component of the closure. -/
theorem trace_permTensor_strandPerm (w : List (Fin (n - 1) × Bool)) :
    (permTensor (Braid.strandPerm w) fun _ => (1 : Matrix ι ι ℂ)).trace =
      (Fintype.card ι : ℂ) ^ Fintype.card (ReshetikhinTuraev.Component w) := by
  have h := sum_mul_wordOp_flipMatrix (ι := ι) (K := ℂ) w fun _ => 1
  simp only [one_mul, wordOp_eq_wordProd, flipMatrix_inv, wordProd_flipMatrix] at h
  rw [Matrix.trace]
  refine h.trans ?_
  simp

/-- **The trace of a closed braid to first order.**  Let `M` and `M'` be inverse to each other to
first order, the flip times `1 + h A` and `(1 - h A)` times the flip, with `A` of trace zero, and
let `G` be `1 + h G₁` with `G₁` of trace zero.  The trace of a braid word is `card ι` to the number
of components modulo `h`, and `card ι` times its coefficient of `h` is that number times the
twisted trace of `A` times the signed count of the crossings of components with themselves. -/
theorem coeff_trace_wordProd {G : Matrix ι ι ℂ⟦X⟧}
    (hG : G.map constantCoeff = 1) (hG₁ : (G.map (coeff 1)).trace = 0)
    (hM : M.map constantCoeff = flipMatrix ι ℂ) (hM' : M'.map constantCoeff = flipMatrix ι ℂ)
    (h₁ : M.map (coeff 1) = flipMatrix ι ℂ * A) (h₁' : M'.map (coeff 1) = -(A * flipMatrix ι ℂ))
    (hA : A.trace = 0) (w : List (Fin (n - 1) × Bool)) :
    constantCoeff ((Matrix.of fun f g : Fin n → ι => ∏ j, G (f j) (g j)) *
        wordProd M M' w).trace =
        (Fintype.card ι : ℂ) ^ Fintype.card (ReshetikhinTuraev.Component w) ∧
      (Fintype.card ι : ℂ) * coeff 1 ((Matrix.of fun f g : Fin n → ι => ∏ j, G (f j) (g j)) *
          wordProd M M' w).trace =
        (Braid.weightedExponent (fun x y => if x = y then 1 else 0) w
            (ReshetikhinTuraev.Component.mk w) : ℤ) *
          ((∑ p, A p p.swap) *
            (Fintype.card ι : ℂ) ^ Fintype.card (ReshetikhinTuraev.Component w)) := by
  have hW : (wordProd M M' w).map constantCoeff =
      permTensor (Braid.strandPerm w) fun _ => (1 : Matrix ι ι ℂ) := by
    rw [map_wordProd, hM, hM', wordProd_flipMatrix]
  have hP : (Matrix.of fun f g : Fin n → ι => ∏ j, G (f j) (g j)).map constantCoeff = 1 := by
    have hGc : ∀ x y, constantCoeff (G x y) = if x = y then 1 else 0 := fun x y => by
      rw [← Matrix.map_apply (f := constantCoeff), hG, Matrix.one_apply]
    ext f g
    rw [Matrix.map_apply, Matrix.of_apply, map_prod]
    simp only [hGc, Fintype.prod_boole, Matrix.one_apply, funext_iff]
    congr
  constructor
  · rw [AddMonoidHom.map_trace, Matrix.map_mul, hP, hW, one_mul, trace_permTensor_strandPerm]
  · have h := card_mul_trace_map_coeff_one_wordProd_mul hM hM' h₁ h₁' hA w 1
      (ReshetikhinTuraev.Component.mk w) (fun x y => by
        rw [one_mul]; exact (Quotient.eq (r := Equiv.Perm.SameCycle.setoid _)).symm)
    simp only [one_mul, ← trace_permTensor_strandPerm, permTensor_one, mul_one] at h ⊢
    rw [← h, AddMonoidHom.map_trace, map_coeff_one_mul, Matrix.trace_add, hP, hW, one_mul,
      trace_map_coeff_one_prod_mul_permTensor hG hG₁, add_zero]

end Expansion

end QuantumInvariant
