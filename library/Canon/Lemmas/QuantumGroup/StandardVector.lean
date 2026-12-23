/-
The standard vectors of a tensor product of integrable highest weight modules.
-/
import Canon.QuantumGroup.StandardVector
import Canon.KLR.StrandAddition
import Canon.Lemmas.KLR.Concat
import Canon.Lemmas.QuantumGroup.TensorLowerFormula
import Canon.Lemmas.QuantumGroup.TensorRaiseFormula

/-!
# Standard vectors

Properties of the vectors `QuantumGroup.IntegrableModule.Carrier.standardVector C lam s` attached to
Stendhal triples.

## Main results

* `standardVector_of_last_black`, `standardVector_of_last_red`, `isEmptyEquiv_standardVector`:
  the recursion on the rightmost strand that defines the standard vectors in the source.
* `standardVector_addStrand`: adding a black strand with label `j` on the right applies `F_j`.
* `standardVector_eq_zero_of_isViolated`: the standard vector of a violated triple is zero.
* `subsingletonEquiv_standardVector`: one red strand.
* `standardVector_singleton_between`, `standardVector_singleton_right`: two red strands and one
  black strand.
* `standardVector_addStrand_addStrand_two`, `standardVector_addStrand_addStrand_two_self`: two
  red strands and two black strands on their right.
* `standardVector_mem_piTensorIntegralForm`: the standard vectors are integral.
* `standardVector_of_last_black_oriented`, `standardVector_of_last_red_oriented`: the recursion
  on the rightmost strand for double Stendhal triples, where a black strand oriented upwards
  applies `E_j`.
* `standardVector_eq_zero_of_first_up`: the vector is zero if the leftmost black strand is
  oriented upwards.
* `standardVector_addStrand_addStrand_down_up`: `E_j F_j` on the highest weight vectors.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

section Fold

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The vector obtained from `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}` by applying, for `a = 0, …, n - 1` in
turn, the operator `F_{i a}` on the factors `m` with `κ m ≤ a`. -/
noncomputable def standardFold (n : ℕ) (i : Fin n → I) (κ : Fin l → ℕ) :
    ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m) :=
  Fin.foldl n (fun x a => lowerGen C lam (Finset.card {m : Fin l | κ m ≤ a.val}) (i a) x)
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))

/-- The standard vector of a Stendhal triple is the fold over its black strands. -/
theorem standardVector_eq_standardFold {ν : Multiset I} (s : KLR.StendhalTriple lam ν) :
    Carrier.standardVector C lam s =
      standardFold C lam (Multiset.card ν) s.seq fun m => (s.kappa m).val :=
  rfl

/-- Without black strands the fold is `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}`. -/
theorem standardFold_zero (i : Fin 0 → I) (κ : Fin l → ℕ) :
    standardFold C lam 0 i κ = PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  Fin.foldl_zero _ _

/-- The last step of the fold. -/
theorem standardFold_succ (n : ℕ) (i : Fin (n + 1) → I) (κ : Fin l → ℕ) :
    standardFold C lam (n + 1) i κ =
      lowerGen C lam (Finset.card {m : Fin l | κ m ≤ n}) (i (Fin.last n))
        (standardFold C lam n (fun a => i a.castSucc) κ) :=
  Fin.foldl_succ_last _ _

/-- The fold does not depend on how the number of black strands is written. -/
theorem standardFold_cast {n n' : ℕ} (h : n = n') (i : Fin n' → I) (κ : Fin l → ℕ) :
    standardFold C lam n' i κ = standardFold C lam n (fun a => i (Fin.cast h a)) κ := by
  subst h
  rfl

/-- A black strand on the left of all red strands makes the fold vanish. -/
theorem standardFold_eq_zero (n : ℕ) (i : Fin n → I) (κ : Fin l → ℕ)
    (h : ∃ a : Fin n, ∀ m, a.val < κ m) : standardFold C lam n i κ = 0 := by
  induction n with
  | zero =>
    obtain ⟨a, _⟩ := h
    exact a.elim0
  | succ n ih =>
    rw [standardFold_succ]
    obtain ⟨a, ha⟩ := h
    cases a using Fin.lastCases with
    | last =>
      have h0 : Finset.card {m : Fin l | κ m ≤ n} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _
        have := ha m
        rw [Fin.val_last] at this
        exact not_le.mpr this
      rw [h0, lowerGen_zero, LinearMap.zero_apply]
    | cast a =>
      rw [ih (fun a => i a.castSucc) ⟨a, ha⟩, map_zero]

/-- The standard vector of a violated Stendhal triple is zero. -/
theorem standardVector_eq_zero_of_isViolated {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (h : s.IsViolated) : Carrier.standardVector C lam s = 0 :=
  standardFold_eq_zero C lam _ _ _ h

/-- Adding a black strand with label `j` on the far right applies `F_j`: if the triple `t`
arises from `s` in this way, then `p_t = F_j p_s`. -/
theorem standardVector_of_last_black {ν ν' : Multiset I} (s : KLR.StendhalTriple lam ν)
    (t : KLR.StendhalTriple lam ν') (j : I) (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val) :
    Carrier.standardVector C lam t = Carrier.piTensorF C lam j (Carrier.standardVector C lam s) :=
        by
  rw [standardVector_eq_standardFold, standardVector_eq_standardFold,
    standardFold_cast C lam hcard.symm, standardFold_succ, hlast]
  have h1 : Finset.card {m : Fin l | (t.kappa m).val ≤ Multiset.card ν} = l := by
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro m _
    rw [hκ]
    exact Nat.lt_succ_iff.mp (s.kappa m).isLt
  rw [h1, lowerGen_eq_piTensorF C lam le_rfl j]
  congr 2
  · funext a
    exact hseq a
  · funext m
    exact hκ m

/-- Adding a black strand with label `j` on the right of all strands applies `F_j`:
`p_{(ij, κ)} = F_j p_{(i, κ)}`. -/
theorem standardVector_addStrand {ν : Multiset I} (s : KLR.StendhalTriple lam ν) (j : I) :
    Carrier.standardVector C lam (s.addStrand j) = Carrier.piTensorF C lam j (Carrier.standardVector
        C lam s) := by
  have hcard : Multiset.card (ν + {j}) = Multiset.card ν + 1 := by
    rw [Multiset.card_add, Multiset.card_singleton]
  refine standardVector_of_last_black C lam s (s.addStrand j) j hcard (fun a => ?_) ?_
    fun m => rfl
  · have h : Fin.cast hcard.symm a.castSucc = KLRAlgebra.posLeft ν {j} a := Fin.ext rfl
    rw [h]
    exact KLR.StendhalTriple.addStrand_seq_posLeft j s a
  · have h : Fin.cast hcard.symm (Fin.last _) =
        KLRAlgebra.posRight ν {j} ⟨0, by rw [Multiset.card_singleton]; exact Nat.one_pos⟩ :=
      Fin.ext rfl
    rw [h]
    exact KLRAlgebra.Seq.append_posRight s.seq (KLRAlgebra.Seq.single j) _

end Fold

section FoldSnoc

variable {l : ℕ} (lam : Fin (l + 1) → I → ℕ)

/-- If the last red strand is on the right of all black strands, the fold is the fold for the
other red strands, tensored with the highest weight vector of the last factor. -/
theorem standardFold_snoc (n : ℕ) (i : Fin n → I) (κ : Fin (l + 1) → ℕ)
    (h : n ≤ κ (Fin.last l)) :
    standardFold C lam n i κ =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (standardFold C (fun m => lam m.castSucc) n i fun m => κ m.castSucc)
        (vector C (lam (Fin.last l))) := by
  induction n with
  | zero =>
    rw [standardFold_zero, standardFold_zero, PiTensorProduct.snocTensor_tprod]
    congr 1
    funext m
    cases m using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast k => simp only [Fin.snoc_castSucc]
  | succ n ih =>
    rw [standardFold_succ, standardFold_succ, ih _ (Nat.le_of_succ_le h)]
    have h1 : Finset.card {m : Fin (l + 1) | κ m ≤ n} =
        Finset.card {m : Fin l | κ m.castSucc ≤ n} := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc,
        if_neg (not_le.mpr h), add_zero]
    rw [h1]
    refine lowerGen_snocTensor C lam _ ?_ _ _
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin l)

/-- If the rightmost strand of a Stendhal triple `s` is red, its standard vector is that of
the triple `s'` without this red strand, tensored with the highest weight vector of the last
factor. -/
theorem standardVector_of_last_red {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (s' : KLR.StendhalTriple (fun m => lam m.castSucc) ν) (hseq : s'.seq = s.seq)
    (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    Carrier.standardVector C lam s =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (Carrier.standardVector C (fun m => lam m.castSucc) s') (vector C (lam (Fin.last l))) := by
  rw [standardVector_eq_standardFold, standardVector_eq_standardFold,
    standardFold_snoc C lam _ _ _ hlast.ge, hseq]
  congr 3
  funext m
  rw [hκ]

end FoldSnoc

section Oriented

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The vector obtained from `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}` by applying, for `a = 0, …, n - 1` in
turn, on the factors `m` with `κ m ≤ a` the operator `E_{i a}` if `up a` is true and the
operator `F_{i a}` otherwise. -/
noncomputable def orientedFold (n : ℕ) (i : Fin n → I) (κ : Fin l → ℕ) (up : Fin n → Bool) :
    ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m) :=
  Fin.foldl n
    (fun x a => (if up a then raiseGen C lam else lowerGen C lam)
      (Finset.card {m : Fin l | κ m ≤ a.val}) (i a) x)
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))

/-- The standard vector of a double Stendhal triple is the fold over its black strands. -/
theorem standardVector_eq_orientedFold {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (up : Fin (Multiset.card ν) → Bool) :
    Carrier.standardVector C lam s up =
      orientedFold C lam (Multiset.card ν) s.seq (fun m => (s.kappa m).val) up :=
  rfl

/-- Without black strands the fold is `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}`. -/
theorem orientedFold_zero (i : Fin 0 → I) (κ : Fin l → ℕ) (up : Fin 0 → Bool) :
    orientedFold C lam 0 i κ up =
      PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  Fin.foldl_zero _ _

/-- The last step of the fold. -/
theorem orientedFold_succ (n : ℕ) (i : Fin (n + 1) → I) (κ : Fin l → ℕ)
    (up : Fin (n + 1) → Bool) :
    orientedFold C lam (n + 1) i κ up =
      (if up (Fin.last n) then raiseGen C lam else lowerGen C lam)
        (Finset.card {m : Fin l | κ m ≤ n}) (i (Fin.last n))
        (orientedFold C lam n (fun a => i a.castSucc) κ fun a => up a.castSucc) :=
  Fin.foldl_succ_last _ _

/-- The fold does not depend on how the number of black strands is written. -/
theorem orientedFold_cast {n n' : ℕ} (h : n = n') (i : Fin n' → I) (κ : Fin l → ℕ)
    (up : Fin n' → Bool) :
    orientedFold C lam n' i κ up =
      orientedFold C lam n (fun a => i (Fin.cast h a)) κ fun a => up (Fin.cast h a) := by
  subst h
  rfl

/-- If the leftmost black strand is oriented upwards, the fold is zero: `E_i` kills the tensor
product of the highest weight vectors. -/
theorem orientedFold_eq_zero_of_first_up (n : ℕ) (i : Fin (n + 1) → I) (κ : Fin l → ℕ)
    (up : Fin (n + 1) → Bool) (h : up 0 = true) : orientedFold C lam (n + 1) i κ up = 0 := by
  induction n with
  | zero =>
    have h' : up (Fin.last 0) = true := h
    rw [orientedFold_succ, orientedFold_zero, if_pos h', raiseGen_tprod_vector]
  | succ n ih =>
    rw [orientedFold_succ, ih (fun a => i a.castSucc) (fun a => up a.castSucc) h, map_zero]

/-- If the leftmost black strand of a double Stendhal triple is oriented upwards, its standard
vector is zero. -/
theorem standardVector_eq_zero_of_first_up {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (up : Fin (Multiset.card ν) → Bool) (a : Fin (Multiset.card ν)) (ha : a.val = 0)
    (h : up a = true) : Carrier.standardVector C lam s up = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, Multiset.card ν = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp a.pos)
  rw [standardVector_eq_orientedFold, orientedFold_cast C lam hn.symm]
  refine orientedFold_eq_zero_of_first_up C lam n _ _ _ ?_
  have h0 : Fin.cast hn.symm (0 : Fin (n + 1)) = a := Fin.ext ha.symm
  rw [h0, h]

/-- Adding a black strand with label `j` on the far right applies `E_j` if the new strand is
oriented upwards and `F_j` if it is oriented downwards: if the double triple `(t, up')` arises
from `(s, up)` in this way, then `p_t = E_j p_s` or `p_t = F_j p_s`. -/
theorem standardVector_of_last_black_oriented {ν ν' : Multiset I}
    (s : KLR.StendhalTriple lam ν) (t : KLR.StendhalTriple lam ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a) :
    Carrier.standardVector C lam t up' =
      (if up' (Fin.cast hcard.symm (Fin.last _)) then Carrier.piTensorE C lam j
        else Carrier.piTensorF C lam j) (Carrier.standardVector C lam s up) := by
  rw [standardVector_eq_orientedFold, standardVector_eq_orientedFold,
    orientedFold_cast C lam hcard.symm, orientedFold_succ, hlast]
  have h1 : Finset.card {m : Fin l | (t.kappa m).val ≤ Multiset.card ν} = l := by
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro m _
    rw [hκ]
    exact Nat.lt_succ_iff.mp (s.kappa m).isLt
  have h2 : orientedFold C lam (Multiset.card ν)
      (fun a => t.seq (Fin.cast hcard.symm a.castSucc)) (fun m => (t.kappa m).val)
      (fun a => up' (Fin.cast hcard.symm a.castSucc)) =
      orientedFold C lam (Multiset.card ν) s.seq (fun m => (s.kappa m).val) up := by
    congr 1
    · funext a
      exact hseq a
    · funext m
      exact hκ m
    · funext a
      exact hup a
  rw [h1, h2]
  by_cases hu : up' (Fin.cast hcard.symm (Fin.last _)) = true
  · rw [if_pos hu, if_pos hu, raiseGen_eq_piTensorE C lam le_rfl j]
  · rw [if_neg hu, if_neg hu, lowerGen_eq_piTensorF C lam le_rfl j]

end Oriented

section OrientedSnoc

variable {l : ℕ} (lam : Fin (l + 1) → I → ℕ)

/-- If the last red strand is on the right of all black strands, the fold is the fold for the
other red strands, tensored with the highest weight vector of the last factor. -/
theorem orientedFold_snoc (n : ℕ) (i : Fin n → I) (κ : Fin (l + 1) → ℕ) (up : Fin n → Bool)
    (h : n ≤ κ (Fin.last l)) :
    orientedFold C lam n i κ up =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (orientedFold C (fun m => lam m.castSucc) n i (fun m => κ m.castSucc) up)
        (vector C (lam (Fin.last l))) := by
  induction n with
  | zero =>
    rw [orientedFold_zero, orientedFold_zero, PiTensorProduct.snocTensor_tprod]
    congr 1
    funext m
    cases m using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast k => simp only [Fin.snoc_castSucc]
  | succ n ih =>
    rw [orientedFold_succ, orientedFold_succ, ih _ _ (Nat.le_of_succ_le h)]
    have h1 : Finset.card {m : Fin (l + 1) | κ m ≤ n} =
        Finset.card {m : Fin l | κ m.castSucc ≤ n} := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc,
        if_neg (not_le.mpr h), add_zero]
    have h2 : Finset.card {m : Fin l | κ m.castSucc ≤ n} ≤ l :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin l)
    rw [h1]
    by_cases hu : up (Fin.last n) = true
    · rw [if_pos hu, if_pos hu]
      exact raiseGen_snocTensor C lam _ h2 _ _
    · rw [if_neg hu, if_neg hu]
      exact lowerGen_snocTensor C lam _ h2 _ _

/-- If the rightmost strand of a double Stendhal triple `(s, up)` is red, its standard vector
is that of the double triple `(s', up)` without this red strand, tensored with the highest
weight vector of the last factor. -/
theorem standardVector_of_last_red_oriented {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (s' : KLR.StendhalTriple (fun m => lam m.castSucc) ν) (up : Fin (Multiset.card ν) → Bool)
    (hseq : s'.seq = s.seq) (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    Carrier.standardVector C lam s up =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (Carrier.standardVector C (fun m => lam m.castSucc) s' up) (vector C (lam (Fin.last l))) :=
            by
  rw [standardVector_eq_orientedFold, standardVector_eq_orientedFold,
    orientedFold_snoc C lam _ _ _ _ hlast.ge, hseq]
  congr 3
  funext m
  rw [hκ]

end OrientedSnoc

section Small

/-- Without strands the standard vector is `1`. -/
theorem isEmptyEquiv_standardVector (lam : Fin 0 → I → ℕ)
    (s : KLR.StendhalTriple lam (0 : Multiset I)) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (Carrier.standardVector C lam s) = 1 := by
  rw [standardVector_eq_standardFold]
  have h : standardFold C lam (Multiset.card (0 : Multiset I)) s.seq
      (fun m => (s.kappa m).val) =
      PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
    standardFold_zero C lam _ _
  rw [h, PiTensorProduct.isEmptyEquiv_apply_tprod]

/-- For one red strand on the left of all black strands, the fold is `F_{i_n} ⋯ F_{i_1} v_λ`. -/
theorem subsingletonEquiv_standardFold (lam : Fin 1 → I → ℕ) (n : ℕ) (i : Fin n → I)
    (κ : Fin 1 → ℕ) (h : κ 0 = 0) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (standardFold C lam n i κ) =
      Fin.foldl n (fun x a => opF C (lam 0) (i a) x) (vector C (lam 0)) := by
  induction n with
  | zero =>
    rw [standardFold_zero, PiTensorProduct.subsingletonEquiv_apply_tprod, Fin.foldl_zero]
  | succ n ih =>
    rw [standardFold_succ, Fin.foldl_succ_last]
    have h1 : Finset.card {m : Fin 1 | κ m ≤ n} = 1 := by
      rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
      intro m _
      obtain rfl : m = 0 := Subsingleton.elim _ _
      rw [h]
      exact Nat.zero_le _
    rw [h1, lowerGen_eq_piTensorF C lam le_rfl _, subsingletonEquiv_piTensorF, ih]

/-- For one red strand on the left of all black strands, the standard vector is
`F_{i_n} ⋯ F_{i_1} v_λ`. -/
theorem subsingletonEquiv_standardVector (lam : Fin 1 → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (h : (s.kappa 0).val = 0) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (Carrier.standardVector C lam s) =
      Fin.foldl (Multiset.card ν) (fun x a => opF C (lam 0) (s.seq a) x) (vector C (lam 0)) :=
  subsingletonEquiv_standardFold C lam _ _ _ h

end Small

section Integral

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The folds lie in the integral form of the tensor product. -/
theorem standardFold_mem_piTensorIntegralForm (n : ℕ) (i : Fin n → I) (κ : Fin l → ℕ) :
    standardFold C lam n i κ ∈ Carrier.piTensorIntegralForm C lam := by
  induction n with
  | zero =>
    rw [standardFold_zero]
    exact tprod_vector_mem_piTensorIntegralForm C lam
  | succ n ih =>
    rw [standardFold_succ]
    exact lowerGen_mem_piTensorIntegralForm C lam _ _ (ih _)

/-- The standard vectors lie in the integral form of the tensor product. -/
theorem standardVector_mem_piTensorIntegralForm {ν : Multiset I} (s : KLR.StendhalTriple lam ν) :
    Carrier.standardVector C lam s ∈ Carrier.piTensorIntegralForm C lam :=
  standardFold_mem_piTensorIntegralForm C lam _ _ _

end Integral

section OneStrand

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- Without black strands the standard vector is `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}`. -/
theorem standardVector_of_no_black (s : KLR.StendhalTriple lam (0 : Multiset I)) :
    Carrier.standardVector C lam s = PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  standardFold_zero C lam _ _

/-- For one black strand with label `j`, the standard vector is `F_j` applied to
`v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}` on the factors of the red strands on the left of the black strand. -/
theorem standardVector_singleton (j : I) (s : KLR.StendhalTriple lam ({j} : Multiset I)) :
    Carrier.standardVector C lam s =
      lowerGen C lam (Finset.card {m : Fin l | (s.kappa m).val ≤ 0}) j
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) := by
  rw [standardVector_eq_standardFold,
    standardFold_cast C lam (Multiset.card_singleton j).symm, standardFold_succ,
    standardFold_zero, KLR.TensorProductAlgebra.seq_singleton_apply]

end OneStrand

section TwoRed

variable (lam : Fin 2 → I → ℕ)

/-- Two red strands and one black strand with label `j` between them: the standard vector is
`F_j v ⊗ v'`. -/
theorem standardVector_singleton_between (j : I)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0)
    (h1 : (s.kappa 1).val = 1) :
    Carrier.standardVector C lam s =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
        (opF C (lam 0) j (vector C (lam 0)))) := by
  have hc : Finset.card {m : Fin 2 | (s.kappa m).val ≤ 0} = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two, h0, h1]
    rfl
  rw [standardVector_singleton, hc, lowerGen_tprod, Finset.sum_filter, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.lt_one_iff, if_true, Fin.val_one, one_ne_zero, if_false, add_zero]
  congr 1
  funext m'
  fin_cases m'
  · simp
  · simp

/-- Two red strands and one black strand with label `j` on their right: the standard vector
is `F_j (v ⊗ v')`. -/
theorem standardVector_singleton_right (j : I)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0)
    (h1 : (s.kappa 1).val = 0) :
    Carrier.standardVector C lam s =
      Carrier.piTensorF C lam j (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) := by
  have hc : Finset.card {m : Fin 2 | (s.kappa m).val ≤ 0} = 2 := by
    rw [Finset.card_filter, Fin.sum_univ_two, h0, h1]
    rfl
  rw [standardVector_singleton, hc, lowerGen_eq_piTensorF C lam le_rfl j]

/-- Two red strands and, on their right, two black strands with labels `i` and then `j`: the
standard vector is `F_j F_i (v ⊗ v')`, expanded in the tensors of the vectors `F_j F_i v`,
`F_i v`, `F_j v`, `v` and `v'`, `F_j v'`, `F_i v'`, `F_j F_i v'`. -/
theorem standardVector_addStrand_addStrand_two (s : KLR.StendhalTriple lam (0 : Multiset I))
    (i j : I) :
    Carrier.standardVector C lam ((s.addStrand i).addStrand j) =
      (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d j * lam 1 j))⁻¹) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) j (opF C (lam 0) i (vector C (lam 0))))) +
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) i (vector C (lam 0)))) 1 (opF C (lam 1) j (vector C (lam 1)))) +
        ((RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * lam 1 j - C.pairing j i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) j (vector C (lam 0)))) 1 (opF C (lam 1) i (vector C (lam 1)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) j (opF C (lam 1) i (vector C (lam 1))))) := by
  rw [standardVector_addStrand, standardVector_addStrand, standardVector_of_no_black,
    piTensorF_tprod_vector_two, map_add, map_smul, piTensorF_tprod_update_zero,
    piTensorF_tprod_update_one, smul_add, smul_smul, add_assoc, add_assoc, add_assoc]

/-- Two red strands and, on their right, two black strands with the same label `i`: the
standard vector is `F_i² (v ⊗ v') = q_i ^ (-2 ⟨h_i, λ₂⟩) • F_i² v ⊗ v' +
q_i ^ (-⟨h_i, λ₂⟩) (1 + q_i²) • F_i v ⊗ F_i v' + v ⊗ F_i² v'`. -/
theorem standardVector_addStrand_addStrand_two_self (s : KLR.StendhalTriple lam (0 : Multiset I))
    (i : I) :
    Carrier.standardVector C lam ((s.addStrand i).addStrand i) =
      (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ ^ 2) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            ((opF C (lam 0) i ^ 2) (vector C (lam 0)))) +
        (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ *
            (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * C.d i))) •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) i (vector C (lam 0)))) 1 (opF C (lam 1) i (vector C (lam 1)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          ((opF C (lam 1) i ^ 2) (vector C (lam 1)))) := by
  have hp : C.pairing i i = 2 * (C.d i : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag, mul_comm]
  have h1 : (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * lam 1 i - 2 * (C.d i : ℤ)) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) / (RatFunc.X : RatFunc ℚ) ^ (2 * C.d i) := by
    rw [zpow_sub₀ RatFunc.X_ne_zero]
    norm_cast
  have h2 : ∀ (n : I → ℕ) (x : IntegrableModule.RootForm C n),
      (opF C n i ^ 2) x = opF C n i (opF C n i x) := fun n x => by
    rw [pow_two, Module.End.mul_apply]
  rw [standardVector_addStrand_addStrand_two, hp, h1, h2, h2, inv_div, div_eq_mul_inv, pow_two,
    mul_add, mul_one, add_smul, ← add_assoc, mul_comm ((RatFunc.X : RatFunc ℚ) ^ (2 * C.d i))]

end TwoRed

section OneRed

/-- One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one black strand with label `j` on its
right: the standard vector is not zero. -/
theorem standardVector_singleton_ne_zero (lam : Fin 1 → I → ℕ) (j : I) (hj : 1 ≤ lam 0 j)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0) :
    Carrier.standardVector C lam s ≠ 0 := by
  intro h
  have hc : Finset.card {m : Fin 1 | (s.kappa m).val ≤ 0} = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_one, h0]
    rfl
  rw [standardVector_singleton, hc, lowerGen_eq_piTensorF C lam le_rfl j] at h
  have h1 := subsingletonEquiv_piTensorF C lam j
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
  rw [h, map_zero, PiTensorProduct.subsingletonEquiv_apply_tprod] at h1
  exact theta_smul_vector_ne_zero C (lam 0) hj h1.symm

end OneRed

section OrientedValues

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The folds with both orientations lie in the integral form of the tensor product. -/
theorem orientedFold_mem_piTensorIntegralForm (n : ℕ) (i : Fin n → I) (κ : Fin l → ℕ)
    (up : Fin n → Bool) : orientedFold C lam n i κ up ∈ Carrier.piTensorIntegralForm C lam := by
  induction n with
  | zero =>
    rw [orientedFold_zero]
    exact tprod_vector_mem_piTensorIntegralForm C lam
  | succ n ih =>
    rw [orientedFold_succ]
    by_cases hu : up (Fin.last n) = true
    · rw [if_pos hu]
      exact raiseGen_mem_piTensorIntegralForm C lam _ _ (ih _ _)
    · rw [if_neg hu]
      exact lowerGen_mem_piTensorIntegralForm C lam _ _ (ih _ _)

/-- The standard vectors of double Stendhal triples lie in the integral form of the tensor
product. -/
theorem standardVector_oriented_mem_piTensorIntegralForm {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (up : Fin (Multiset.card ν) → Bool) :
    Carrier.standardVector C lam s up ∈ Carrier.piTensorIntegralForm C lam :=
  orientedFold_mem_piTensorIntegralForm C lam _ _ _ _

/-- Adding a black strand with label `j` on the right of all strands, oriented upwards if `b`
is true and downwards otherwise, applies `E_j` or `F_j`. -/
theorem standardVector_addStrand_oriented {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (j : I) (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card (ν + {j})) → Bool)
    (b : Bool)
    (hup : ∀ (a : Fin (Multiset.card ν)) (a' : Fin (Multiset.card (ν + {j}))),
      a'.val = a.val → up' a' = up a)
    (hlast : ∀ a' : Fin (Multiset.card (ν + {j})), a'.val = Multiset.card ν → up' a' = b) :
    Carrier.standardVector C lam (s.addStrand j) up' =
      (if b then Carrier.piTensorE C lam j else Carrier.piTensorF C lam j) (Carrier.standardVector C
          lam s up) := by
  have hcard : Multiset.card (ν + {j}) = Multiset.card ν + 1 := by
    rw [Multiset.card_add, Multiset.card_singleton]
  refine (standardVector_of_last_black_oriented C lam s (s.addStrand j) j up up' hcard
    (fun a => ?_) ?_ (fun m => rfl) (fun a => hup a _ rfl)).trans ?_
  · have h : Fin.cast hcard.symm a.castSucc = KLRAlgebra.posLeft ν {j} a := Fin.ext rfl
    rw [h]
    exact KLR.StendhalTriple.addStrand_seq_posLeft j s a
  · have h : Fin.cast hcard.symm (Fin.last _) =
        KLRAlgebra.posRight ν {j} ⟨0, by rw [Multiset.card_singleton]; exact Nat.one_pos⟩ :=
      Fin.ext rfl
    rw [h]
    exact KLRAlgebra.Seq.append_posRight s.seq (KLRAlgebra.Seq.single j) _
  · rw [hlast _ rfl]

/-- No red strand on the left matters here: two black strands with the same label `j` on the
right of all red strands, the first oriented downwards and the second upwards, give
`E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_{q_j} • v ⊗ ⋯ ⊗ v`. -/
theorem standardVector_addStrand_addStrand_down_up (s : KLR.StendhalTriple lam (0 : Multiset I))
    (j : I) :
    Carrier.standardVector C lam ((s.addStrand j).addStrand j) (fun a => decide (a.val = 1)) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, lam m j) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, lam m j))⁻¹)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  have hc : Multiset.card ((0 : Multiset I) + {j}) = 1 := by
    rw [zero_add, Multiset.card_singleton]
  rw [standardVector_addStrand_oriented C lam (s.addStrand j) j (fun _ => false) _ true
    (fun a a' h => ?_) (fun a' h => ?_)]
  · rw [if_pos rfl, standardVector_addStrand, standardVector_of_no_black,
      piTensorE_piTensorF_tprod_vector]
  · have ha : a.val < 1 := lt_of_lt_of_eq a.isLt hc
    exact decide_eq_false (by omega)
  · exact decide_eq_true (h.trans hc)

end OrientedValues

end IntegrableModule.RootForm

end QuantumGroup
