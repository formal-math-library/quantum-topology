import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.BraidPower
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.DoubleBraiding

/-!
# The full twist on highest weight vectors of tensor powers

The product of the positive crossings `s 0 ⋯ s (n - 1)` on the `n + 1` copies of an irreducible
module has as its power `n + 1` the full twist, which is a scalar on the highest weight vectors of
each weight.

## Main results

* `Canon.QHolonomicity.WeightModule.ascProd_pow_mulVec_highest`
-/

noncomputable section

open Matrix Finset Canon.TorusKnotJones
open scoped Kronecker

namespace Canon.QHolonomicity.WeightModule

variable {K : Type*} [Field K] (A : Kˣ)

/-- The positive crossing of the positions `i` and `i + 1` among `n + 1` strands of colour `N`,
the identity when there is no such pair. -/
def crossingOp (N n i : ℕ) : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) K :=
  if h : i < n then localMatrix (crossingMatrix A true (irreducible A N)) ⟨i, h⟩ else 1

/-- The positive braid that moves one strand across all others, `s 0 ⋯ s (n - 1)`. -/
def torusMatrix (N n : ℕ) : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) K :=
  ascProd (crossingOp A N n) 0 n

variable {A} (hA : ∀ k : ℕ, k ≠ 0 → (A : K) ^ k ≠ 1) {N n : ℕ}

theorem crossingOp_commute_of_le (i j : ℕ) (h : i + 2 ≤ j) :
    Commute (crossingOp A N n i) (crossingOp A N n j) := by
  unfold crossingOp
  split_ifs with hi hj hj
  · exact localMatrix_commute_of_le _ _ _ _ h
  all_goals simp [Commute.one_left, Commute.one_right]

include hA in
theorem crossingOp_braid (i : ℕ) (h : i + 1 < n) :
    crossingOp A N n i * crossingOp A N n (i + 1) * crossingOp A N n i =
      crossingOp A N n (i + 1) * crossingOp A N n i * crossingOp A N n (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [crossingOp, dif_pos h, dif_pos (show i < k + 1 by omega)]
  exact localMatrix_braid hA (hasCommutatorRelation_irreducible A N) ⟨i, by omega⟩

include hA in
theorem crossingOp_commute_lower (i : ℕ) :
    Commute (crossingOp A N n i) ((irreducible A N).power A (n + 1)).lower := by
  unfold crossingOp
  split_ifs
  · exact commute_localMatrix_crossingMatrix hA true N _
  · exact Commute.one_left _

include hA in
theorem crossingOp_commute_raise (i : ℕ) :
    Commute (crossingOp A N n i) ((irreducible A N).power A (n + 1)).raise := by
  unfold crossingOp
  split_ifs
  · exact commute_localMatrix_raise (preservesWeight_crossingMatrix A true _)
      (commute_crossingMatrix_raise hA (hasCommutatorRelation_irreducible A N)) _
  · exact Commute.one_left _

theorem preservesWeight_crossingOp (i : ℕ) :
    PreservesWeight ((irreducible A N).power A (n + 1)).wt (crossingOp A N n i) := by
  unfold crossingOp
  split_ifs
  · exact preservesWeight_localMatrix (preservesWeight_crossingMatrix A true _) _
  · exact PreservesWeight.one _

theorem preservesWeight_torusMatrix_pow (m : ℕ) :
    PreservesWeight ((irreducible A N).power A (n + 1)).wt (torusMatrix A N n ^ m) := by
  have h : ∀ k, PreservesWeight ((irreducible A N).power A (n + 1)).wt
      (ascProd (crossingOp A N n) 0 k) := by
    intro k
    induction k with
    | zero => rw [ascProd_zero]; exact PreservesWeight.one _
    | succ k ih => rw [ascProd_succ]; exact ih.mul (preservesWeight_crossingOp _)
  induction m with
  | zero => rw [pow_zero]; exact PreservesWeight.one _
  | succ m ih => rw [pow_succ]; exact ih.mul (h n)

include hA in
theorem torusMatrix_pow_commute_lower (m : ℕ) :
    Commute (torusMatrix A N n ^ m) ((irreducible A N).power A (n + 1)).lower :=
  ((commute_ascProd _ fun i _ _ => (crossingOp_commute_lower hA i).symm).symm).pow_left m

include hA in
theorem torusMatrix_pow_commute_raise (m : ℕ) :
    Commute (torusMatrix A N n ^ m) ((irreducible A N).power A (n + 1)).raise :=
  ((commute_ascProd _ fun i _ _ => (crossingOp_commute_raise hA i).symm).symm).pow_left m

section Chains

/-- One more strand on the right shifts a crossing by one. -/
theorem crossingOp_succ (i : ℕ) :
    crossingOp A N (n + 1) (i + 1) = ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ crossingOp A N n
        i).submatrix
      (Fin.consEquiv fun _ => Fin N).symm (Fin.consEquiv fun _ => Fin N).symm := by
  unfold crossingOp
  by_cases h : i < n
  · rw [dif_pos h, dif_pos (show i + 1 < n + 1 by omega), ← localMatrix_succ]
    rfl
  · rw [dif_neg h, dif_neg (show ¬ i + 1 < n + 1 by omega), one_kronecker_one, submatrix_one_equiv]

theorem ascProd_shift (a k : ℕ) : ascProd (crossingOp A N (n + 1)) (a + 1) k =
    ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ ascProd (crossingOp A N n) a k).submatrix
      (Fin.consEquiv fun _ => Fin N).symm (Fin.consEquiv fun _ => Fin N).symm := by
  induction k with
  | zero => rw [ascProd_zero, ascProd_zero, one_kronecker_one, submatrix_one_equiv]
  | succ k ih =>
    rw [ascProd_succ, ascProd_succ, ih, show a + 1 + k = a + k + 1 by omega, crossingOp_succ,
      submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

theorem descProd_shift (a k : ℕ) : descProd (crossingOp A N (n + 1)) (a + 1) k =
    ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ descProd (crossingOp A N n) a k).submatrix
      (Fin.consEquiv fun _ => Fin N).symm (Fin.consEquiv fun _ => Fin N).symm := by
  induction k with
  | zero => rw [descProd_zero, descProd_zero, one_kronecker_one, submatrix_one_equiv]
  | succ k ih =>
    rw [descProd_succ, descProd_succ, ih, show a + 1 + k = a + k + 1 by omega, crossingOp_succ,
      submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

theorem ascProd_succ' {G : Type*} [Monoid G] (s : ℕ → G) (a k : ℕ) :
    ascProd s a (k + 1) = s a * ascProd s (a + 1) k := by
  rw [add_comm k 1, ascProd_add, ascProd_succ, ascProd_zero, one_mul, add_zero]

theorem descProd_succ' {G : Type*} [Monoid G] (s : ℕ → G) (a k : ℕ) :
    descProd s a (k + 1) = descProd s (a + 1) k * s a := by
  induction k with
  | zero => simp [descProd_succ]
  | succ k ih =>
    rw [descProd_succ, ih, descProd_succ s (a + 1), show a + (k + 1) = a + 1 + k by omega,
        mul_assoc]

include hA

/-- Carrying the rightmost strand to the left end below the others is the braiding with their
product. -/
theorem descProd_apply : ∀ {n : ℕ} (u' x : Fin n → Fin N) (l' a : Fin N),
    descProd (crossingOp A N n) 0 n (Fin.snoc u' l') (Fin.cons a x) =
      rMatrix A ((irreducible A N).power A n) (irreducible A N) x a u' l'
  | 0, u', x, l', a => by
    obtain rfl := Subsingleton.elim u' x
    have h : (Fin.snoc u' l' : Fin 1 → Fin N) = Fin.cons a u' ↔ l' = a := by
      rw [funext_iff, Fin.forall_fin_one]
      simp [Fin.snoc]
    simp [descProd_zero, one_apply, h, rMatrix, power, unit]
  | n + 1, u', x, l', a => by
    set e := (Equiv.prodComm (Fin n → Fin N) (Fin N)).trans (Fin.consEquiv fun _ => Fin N)
    have hu : (Fin.snoc u' l' : Fin (n + 2) → Fin N) =
        Fin.cons (u' 0) (Fin.snoc (Fin.tail u') l') := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    have hb := braiding_reindex_left A true e
      (((irreducible A N).power A n).tensor A (irreducible A N)) (irreducible A N) x u' a l'
    simp only [braiding, if_true] at hb
    rw [show (irreducible A N).power A (n + 1) =
      (((irreducible A N).power A n).tensor A (irreducible A N)).reindex e from rfl, hb,
      rMatrix_tensor_left hA, descProd_succ', descProd_shift, Matrix.mul_apply, hu]
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single (u' 0) (fun c _ hc => Finset.sum_eq_zero fun y _ => by
        simp [Ne.symm hc]) (by simp)]
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (Finset.sum_eq_single (Fin.tail x) (fun y _ hy => mul_eq_zero_of_right _ ?_)
      (by simp)).trans ?_
    · rw [crossingOp, dif_pos (Nat.succ_pos n)]
      simp only [localMatrix, Matrix.of_apply]
      refine if_neg fun h => hy (funext fun j => ?_)
      have := h j.succ.succ (by simp) (by simp [Fin.succ_succ_ne_one])
      simpa [Fin.tail] using this
    · rw [crossingOp, dif_pos (Nat.succ_pos n)]
      simp [e, localMatrix, crossingMatrix, braiding, Fin.forall_fin_succ, Fin.consEquiv,
        Fin.tail, descProd_apply, mul_comm]

/-- Carrying the leftmost strand to the right end above the others is the braiding with their
product. -/
theorem ascProd_apply : ∀ {n : ℕ} (y u' : Fin n → Fin N) (b l' : Fin N),
    ascProd (crossingOp A N n) 0 n (Fin.cons b y) (Fin.snoc u' l') =
      rMatrix A (irreducible A N) ((irreducible A N).power A n) l' u' b y
  | 0, y, u', b, l' => by
    obtain rfl := Subsingleton.elim u' y
    have h : (Fin.cons b u' : Fin 1 → Fin N) = Fin.snoc u' l' ↔ b = l' := by
      rw [funext_iff, Fin.forall_fin_one]
      simp [Fin.snoc]
    rw [ascProd_zero, rMatrix_eq_lower A _ _ l' b u' u' (k := 0) (by simp)]
    simp [one_apply, h, power, unit]
  | n + 1, y, u', b, l' => by
    set e := (Equiv.prodComm (Fin n → Fin N) (Fin N)).trans (Fin.consEquiv fun _ => Fin N)
    have hu : (Fin.snoc u' l' : Fin (n + 2) → Fin N) =
        Fin.cons (u' 0) (Fin.snoc (Fin.tail u') l') := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    have hb := braiding_reindex_right A true e (irreducible A N)
      (((irreducible A N).power A n).tensor A (irreducible A N)) l' b u' y
    simp only [braiding, if_true] at hb
    rw [show (irreducible A N).power A (n + 1) =
      (((irreducible A N).power A n).tensor A (irreducible A N)).reindex e from rfl, hb,
      rMatrix_tensor_right hA, ascProd_succ', ascProd_shift, Matrix.mul_apply, hu]
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single (u' 0) (fun c _ hc => Finset.sum_eq_zero fun w _ => by
        simp [hc]) (by simp)]
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine (Finset.sum_eq_single (Fin.tail y) (fun w _ hw => mul_eq_zero_of_left ?_ _)
      (by simp)).trans ?_
    · rw [crossingOp, dif_pos (show 0 < n + 1 by omega)]
      simp only [localMatrix, Matrix.of_apply]
      refine if_neg fun h => hw (funext fun j => ?_)
      have := h j.succ.succ (by simp) (by simp [Fin.succ_succ_ne_one])
      simpa [Fin.tail] using this.symm
    · rw [crossingOp, dif_pos (show 0 < n + 1 by omega)]
      simp [e, localMatrix, crossingMatrix, braiding, Fin.forall_fin_succ, Fin.consEquiv,
        Fin.tail, ascProd_apply, mul_comm]

/-- The loop of the rightmost strand round the others is the double braiding. -/
theorem ascProd_mul_descProd :
    ascProd (crossingOp A N n) 0 n * descProd (crossingOp A N n) 0 n =
      (doubleBraiding A ((irreducible A N).power A n) (irreducible A N)).submatrix
        ((Equiv.prodComm (Fin n → Fin N) (Fin N)).trans (Fin.consEquiv fun _ => Fin N)).symm
        ((Equiv.prodComm (Fin n → Fin N) (Fin N)).trans (Fin.consEquiv fun _ => Fin N)).symm := by
  refine Matrix.ext fun w' w => ?_
  obtain ⟨⟨b, y⟩, rfl⟩ := (Fin.consEquiv fun _ => Fin N).surjective w'
  obtain ⟨⟨a, x⟩, rfl⟩ := (Fin.consEquiv fun _ => Fin N).surjective w
  simp only [submatrix_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [Matrix.mul_apply, doubleBraiding, Matrix.mul_apply]
  refine (Fintype.sum_equiv
    ((Equiv.prodComm (Fin n → Fin N) (Fin N)).trans (Fin.snocEquiv fun _ => Fin N)) _ _
      fun z => ?_).symm
  simp [rMatrixMap, Fin.snocEquiv, Fin.consEquiv, descProd_apply hA, ascProd_apply hA]

end Chains

include hA

/-- The full twist is a scalar on the highest weight vectors of each weight. -/
theorem ascProd_pow_mulVec_highest (b : ℕ) : ∀ {n : ℕ} {μ : ℤ}
    {x : (Fin (n + 1) → Fin (b + 1)) → K},
    x ∈ ((irreducible A (b + 1)).power A (n + 1)).highest μ →
    (torusMatrix A (b + 1) n ^ (n + 1)) *ᵥ x =
      ((A ^ (μ * (μ + 2) - ((n : ℤ) + 1) * ((b : ℤ) * ((b : ℤ) + 2))) : Kˣ) : K) • x := by
  intro n
  induction n with
  | zero =>
    intro μ x hx
    by_cases hμ : μ = b
    · subst hμ
      simp [torusMatrix]
    set e := (Equiv.prodComm (Fin 0 → Fin (b + 1)) (Fin (b + 1))).trans
      (Fin.consEquiv fun _ => Fin (b + 1))
    obtain ⟨hw, he⟩ := (mem_highest _).1 hx
    have hx' : x ∘ e ∈
        (((irreducible A (b + 1)).power A 0).tensor A (irreducible A (b + 1))).highest μ := by
      refine (mem_highest _).2 ⟨fun y hy => hw (e y) fun h => hy ?_, funext fun y => ?_⟩
      · rw [show (irreducible A (b + 1)).power A 1 =
          (((irreducible A (b + 1)).power A 0).tensor A (irreducible A (b + 1))).reindex e from rfl]
          at h
        simpa [reindex] using h
      · have h := congrFun he (e y)
        refine Eq.trans ?_ h
        exact Fintype.sum_equiv e _ _ fun z => by simp [power, reindex, e]
    have h0 := eq_zero_of_top_component_eq_zero hA hx' fun y => hx'.1 (y, 0) fun h => hμ (by
      simp only [tensor, power, unit, irreducible, Fin.val_zero, Pi.zero_apply] at h
      push_cast at h
      omega)
    have hz : x = 0 := funext fun w => by simpa using congrFun h0 (e.symm w)
    simp [hz]
  | succ n ih =>
    intro μ x hx
    set W := (irreducible A (b + 1)).power A (n + 1)
    set V := irreducible A (b + 1)
    set e := (Equiv.prodComm (Fin (n + 1) → Fin (b + 1)) (Fin (b + 1))).trans
      (Fin.consEquiv fun _ => Fin (b + 1))
    set Ψ := torusMatrix A (b + 1) n ^ (n + 1)
    have hΨ : torusMatrix A (b + 1) (n + 1) ^ (n + 1 + 1) =
        ((Ψ ⊗ₖ (1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K)) * doubleBraiding A W V).submatrix
          e.symm e.symm := by
      rw [torusMatrix, ascProd_pow_succ_self (fun i j h _ => crossingOp_commute_of_le i j h)
        (fun i h => crossingOp_braid hA i h), Nat.add_sub_cancel, ascProd_shift,
        ascProd_mul_descProd hA]
      have hpow : ∀ k, (((1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K) ⊗ₖ
          ascProd (crossingOp A (b + 1) n) 0 n).submatrix
            (Fin.consEquiv fun _ => Fin (b + 1)).symm (Fin.consEquiv fun _ =>
                Fin (b + 1)).symm) ^ k =
          ((ascProd (crossingOp A (b + 1) n) 0 n ^ k) ⊗ₖ
            (1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K)).submatrix e.symm e.symm := by
        intro k
        rw [submatrix_equiv_pow, kronecker_pow, one_pow]
        ext w' w
        simp [e, mul_comm]
      rw [hpow, submatrix_mul_equiv]
      rfl
    have hx' : x ∘ e ∈ (W.tensor A V).highest μ := by
      obtain ⟨hw, he⟩ := (mem_highest _).1 hx
      refine (mem_highest _).2 ⟨fun y hy => hw (e y) fun h => hy ?_, funext fun y => ?_⟩
      · rw [show (irreducible A (b + 1)).power A (n + 2) = (W.tensor A V).reindex e from rfl] at h
        simpa [reindex] using h
      · have h := congrFun he (e y)
        refine Eq.trans ?_ h
        refine Fintype.sum_equiv e _ _ fun z => ?_
        rw [show (irreducible A (b + 1)).power A (n + 2) = (W.tensor A V).reindex e from rfl]
        simp [reindex]
    set c := ((A ^ (μ * (μ + 2) - (((n + 1 : ℕ) : ℤ) + 1) * ((b : ℤ) * ((b : ℤ) + 2))) : Kˣ) : K)
    suffices (((Ψ ⊗ₖ (1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K)) * doubleBraiding A W V) *ᵥ
        (x ∘ e)) = c • (x ∘ e) by
      rw [hΨ, submatrix_mulVec_equiv, Equiv.symm_symm, this]
      funext w
      simp
    have hmem := exists_lift_of_mem_highest_tensor hA
      (hasCommutatorRelation_power (hasCommutatorRelation_irreducible A (b + 1)) (n + 1)) hx'
    generalize x ∘ e = v at hmem ⊢
    induction hmem using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [mulVec_add, hu, hv, smul_add]
    | smul a u _ hu => rw [mulVec_smul, hu, smul_comm]
    | mem u hu =>
      obtain ⟨m, i, h, g, z, hh, him, hib, hμ, hg, hcol, hz, rfl⟩ := hu
      have hd := doubleBraiding_irreducible_highest hA (i := i) hμ.symm him hib hz
      have hgΨ : Ψ * g =
          ((A ^ ((m : ℤ) * ((m : ℤ) + 2) - ((n : ℤ) + 1) * ((b : ℤ) * ((b : ℤ) + 2))) : Kˣ) : K) •
            g := by
        refine Matrix.ext fun r j => ?_
        rw [Matrix.smul_apply]
        change (Ψ *ᵥ fun r => g r j) r = _
        rw [hcol, mulVec_mulVec, ((torusMatrix_pow_commute_lower hA (n + 1)).pow_right (j : ℕ)).eq,
          ← mulVec_mulVec, ih hh, mulVec_smul, Pi.smul_apply, ← congrFun (hcol j) r]
      rw [mulVec_mulVec, Matrix.mul_assoc, doubleBraiding_mul_tensorHom hg, ← Matrix.mul_assoc,
        ← mulVec_mulVec, hd, mulVec_smul, ← mul_kronecker_mul, hgΨ, Matrix.one_mul,
        smul_kronecker, smul_mulVec, smul_smul, ← Units.val_mul, ← zpow_add]
      congr 3
      push_cast
      ring

end Canon.QHolonomicity.WeightModule

end
