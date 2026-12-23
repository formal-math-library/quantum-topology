/-
The action of a change of branching on one tetrahedron.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.FaceKernel

/-!
# The action of a change of branching on one tetrahedron

The symmetrised dilogarithm of a tetrahedron is read as a function of the four states of its
faces, indexed by the place of the opposite vertex.  A change `σ` of the places of the vertices
acts on it by one matrix on each face, which depends only on the change of order of that face and
on the agreement of its order with the boundary orientation, and by a scalar whose `N`-th power is
the sign `permSign N σ c` of the change and the charges.

## Main definitions

* `SpineCalculus.Dilogarithm.tetWeight`: the weight as a function of the four states.
* `SpineCalculus.Dilogarithm.facePerm σ k`: the change of order of the face opposite the place `k`.
* `SpineCalculus.Dilogarithm.pairPerm σ`: the permutation of the three pairs of opposite edges.
* `SpineCalculus.Dilogarithm.agree pos k`: whether that face is ordered as a boundary.
* `SpineCalculus.Dilogarithm.permSign N σ c`: the sign of a change of places at given charges.

## Main results

* `SpineCalculus.Dilogarithm.tetWeight_perm`: the effect of a permutation of the vertices.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

/-- The order of the face opposite the place `k` agrees with its boundary orientation in a
tetrahedron of sign `pos`. -/
def agree (pos : Bool) (k : Fin 4) : Bool :=
  pos == decide (k.val % 2 = 0)

/-- The change of order of the face opposite the place `k` under the change of places `σ`. -/
def facePerm (σ : Equiv.Perm (Fin 4)) (k : Fin 4) : Equiv.Perm (Fin 3) :=
  (finSuccAboveEquiv k).trans ((σ.subtypeEquiv fun _ => by simp).trans
    (finSuccAboveEquiv (σ k)).symm)

/-- The index of the pair of opposite edges which contains the edge of two places: `01|23`,
`12|03` and `02|13`. -/
def pairIndex (a b : Fin 4) : Fin 3 :=
  if a.val + b.val = 1 ∨ a.val + b.val = 5 then 0 else if a.val + b.val = 3 then 1 else 2

/-- The permutation of the three pairs of opposite edges induced by a permutation of places. -/
def pairPerm (σ : Equiv.Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  pairIndex (σ (![0, 1, 0] i)) (σ (![1, 2, 2] i))

/-- The change of order of a face, evaluated. -/
theorem facePerm_spec (σ : Equiv.Perm (Fin 4)) (k : Fin 4) (i : Fin 3) :
    (σ k).succAbove (facePerm σ k i) = σ (k.succAbove i) := by
  change ((finSuccAboveEquiv (σ k)) ((finSuccAboveEquiv (σ k)).symm _)).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The changes of order compose. -/
theorem facePerm_mul (τ σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    facePerm (τ * σ) k = facePerm τ (σ k) * facePerm σ k :=
  Equiv.ext fun i => Fin.succAbove_right_injective (p := τ (σ k)) <| by
    rw [Equiv.Perm.mul_apply, facePerm_spec τ, facePerm_spec σ]
    exact facePerm_spec (τ * σ) k i

/-- The trivial change of places changes no order. -/
theorem facePerm_one (k : Fin 4) : facePerm 1 k = 1 :=
  Equiv.ext fun i => Fin.succAbove_right_injective (p := k) (by simpa using facePerm_spec 1 k i)

/-- Parities multiply. -/
theorem oddPerm_mul {k : ℕ} (π π' : Equiv.Perm (Fin k)) :
    oddPerm (π * π') = xor (oddPerm π) (oddPerm π') := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign π') with e' | e' <;>
    simp [oddPerm, map_mul, e, e']

/-- The changes of order, agreements and pairs of the three adjacent transpositions. -/
theorem adjacent_swap_data (i : Fin 3) :
    oddPerm (Equiv.swap i.castSucc i.succ) = true ∧ (∀ k : Fin 4,
      (facePerm (Equiv.swap i.castSucc i.succ) k = 1 ∨
        ∃ a, facePerm (Equiv.swap i.castSucc i.succ) k = genPerm a) ∧
      (∀ pos, agree (!pos) (Equiv.swap i.castSucc i.succ k) =
        xor (agree pos k) (oddPerm (facePerm (Equiv.swap i.castSucc i.succ) k))) ∧
      facePerm (Equiv.swap i.castSucc i.succ) (Equiv.swap i.castSucc i.succ k) =
        facePerm (Equiv.swap i.castSucc i.succ) k) ∧
      ∀ j, pairPerm (Equiv.swap i.castSucc i.succ)
        (pairPerm (Equiv.swap i.castSucc i.succ) j) = j := by
  revert i; decide

/-- The permutations of pairs compose. -/
theorem pairPerm_mul_swap (σ : Equiv.Perm (Fin 4)) (i j : Fin 3) :
    pairPerm (σ * Equiv.swap i.castSucc i.succ) j =
      pairPerm σ (pairPerm (Equiv.swap i.castSucc i.succ) j) := by
  revert σ i j; decide

/-- The permutation of the pairs is a permutation. -/
theorem pairPerm_bijective (σ : Equiv.Perm (Fin 4)) : Function.Bijective (pairPerm σ) := by
  revert σ; decide

variable {N : ℕ} [NeZero N]

/-- The sign of a tetrahedron and a place give `1` exactly when the face agrees. -/
theorem sign_mul_eq_agree (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    Equiv.Perm.sign σ * (-1) ^ (k : ℕ) =
      if agree (decide (Equiv.Perm.sign σ = 1)) k then 1 else -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> fin_cases k <;>
    simp [agree, e, pow_succ]

variable (N) in
/-- The symmetrised dilogarithm as a function of the four states, indexed by the place of the
vertex opposite to the face, with the charges of the three pairs of opposite edges. -/
def tetWeight (pos : Bool) (q : Fin 3 → ℂ) (c : Fin 3 → ℤ) (x : Fin 4 → ZMod N) : ℂ :=
  dilogEntry N (pos = true) q (c 0) (c 1) (x 3) (x 1) (x 2) (x 0)

/-- One matrix on each face, followed by a change of places. -/
def opAct (σ : Equiv.Perm (Fin 4)) (M : Fin 4 → Matrix (ZMod N) (ZMod N) ℂ)
    (F : (Fin 4 → ZMod N) → ℂ) (y : Fin 4 → ZMod N) : ℂ :=
  ∑ x : Fin 4 → ZMod N, (∏ k, M k (y (σ k)) (x k)) * F x

/-- The operators compose face by face. -/
theorem opAct_opAct (τ σ : Equiv.Perm (Fin 4)) (M' M : Fin 4 → Matrix (ZMod N) (ZMod N) ℂ)
    (F : (Fin 4 → ZMod N) → ℂ) (z : Fin 4 → ZMod N) :
    opAct τ M' (opAct σ M F) z = opAct (τ * σ) (fun k => M' (σ k) * M k) F z := by
  simp only [opAct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_apply, Fintype.prod_sum, sum_mul]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun y => ?_
  rw [← mul_assoc]
  congr 1
  rw [← Equiv.prod_comp σ, ← prod_mul_distrib]
  simp

/-- The operator of identity matrices is the identity. -/
theorem opAct_one (F : (Fin 4 → ZMod N) → ℂ) (y : Fin 4 → ZMod N) :
    opAct 1 (fun _ => (1 : Matrix (ZMod N) (ZMod N) ℂ)) F y = F y := by
  rw [opAct, sum_eq_single y (fun x _ hx => ?_) (by simp)]
  · change (∏ k, (1 : Matrix (ZMod N) (ZMod N) ℂ) (y k) (y k)) * F y = F y
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    change (∏ k, (1 : Matrix (ZMod N) (ZMod N) ℂ) (y k) (x k)) * F x = 0
    rw [prod_eq_zero (f := fun j => (1 : Matrix (ZMod N) (ZMod N) ℂ) (y j) (x j)) (mem_univ k)
      (one_apply_ne (Ne.symm hk)), zero_mul]

/-- Scalars pass through the operators. -/
theorem opAct_mul (σ : Equiv.Perm (Fin 4)) (M : Fin 4 → Matrix (ZMod N) (ZMod N) ℂ) (a : ℂ)
    (F : (Fin 4 → ZMod N) → ℂ) (y : Fin 4 → ZMod N) :
    opAct σ M (fun x => a * F x) y = a * opAct σ M F y := by
  simp only [opAct, mul_sum, mul_left_comm a]

/-- Scalars of the matrices collect in front of the operator. -/
theorem opAct_smul (σ : Equiv.Perm (Fin 4)) (M : Fin 4 → Matrix (ZMod N) (ZMod N) ℂ)
    (a : Fin 4 → ℂ) (F : (Fin 4 → ZMod N) → ℂ) (y : Fin 4 → ZMod N) :
    opAct σ (fun k => a k • M k) F y = (∏ k, a k) * opAct σ M F y := by
  simp only [opAct, mul_sum, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, mul_assoc]

/-- A sum over four states as four sums. -/
theorem sum_fin_four (f : (Fin 4 → ZMod N) → ℂ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  let e : ZMod N × ZMod N × ZMod N × ZMod N ≃ (Fin 4 → ZMod N) :=
    { toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun x := (x 0, x 1, x 2, x 3)
      left_inv p := rfl
      right_inv x := by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

variable (N) in
/-- The sign, to the power `p`, of a change of places at charges `c` on the three pairs of opposite
edges: the sign of the change times `-1` to the charges of the old and the new last pair. -/
def permSign (σ : Equiv.Perm (Fin 4)) (c : Fin 3 → ℤ) : ℂ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1) ^ (c (pairPerm σ⁻¹ 2) + c 2)) ^ (N / 2)

omit [NeZero N] in
/-- The sign squares to `1`. -/
theorem permSign_mul_self (σ : Equiv.Perm (Fin 4)) (c : Fin 3 → ℤ) :
    permSign N σ c * permSign N σ c = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
    rcases Int.even_or_odd (c (pairPerm σ⁻¹ 2) + c 2) with h | h <;>
    simp [permSign, e, h.neg_one_zpow, ← mul_pow]

/-- An adjacent transposition of a positive tetrahedron. -/
theorem tetWeight_swap_true (hN : Odd N) {q : Fin 3 → ℂ} {c : Fin 3 → ℤ}
    (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (hc : c 0 + c 1 + c 2 = 1)
    (i : Fin 3) :
    ∃ a : ℂ, a ^ N = permSign N (Equiv.swap i.castSucc i.succ) c ∧ ∀ y,
      tetWeight N false (q ∘ pairPerm (Equiv.swap i.castSucc i.succ))
          (c ∘ pairPerm (Equiv.swap i.castSucc i.succ)) y =
        a * opAct (Equiv.swap i.castSucc i.succ)
          (fun k => faceKernel N (agree true k) (facePerm (Equiv.swap i.castSucc i.succ) k))
          (tetWeight N true q c) y := by
  have h2 : c 2 = 1 - c 0 - c 1 := by linear_combination hc
  have hQ : ∀ (σ : Equiv.Perm (Fin 4)) (v : Fin 3 → Fin 3), (∀ j, pairPerm σ j = v j) →
      q ∘ pairPerm σ = q ∘ v := fun σ v e => by funext j; simp [e j]
  fin_cases i
  · obtain ⟨a, ha, H⟩ := dilogEntry_swap01_exact (P := (true = true)) (P' := (false = true)) rfl
      (by decide) hN hq h (c 0) (c 1)
    refine ⟨a, ha.trans ?_, fun y => ?_⟩
    · refine congrArg (· ^ (N / 2)) ?_
      simp only [Fin.zero_eta]
      rw [show pairPerm (Equiv.swap (Fin.castSucc (0 : Fin 3)) (Fin.succ 0))⁻¹ 2 = 1 by decide,
        show Equiv.Perm.sign (Equiv.swap (Fin.castSucc (0 : Fin 3)) (Fin.succ 0)) = -1 by decide,
        show c 1 + c 2 = 1 - c 0 by linear_combination hc, zpow_sub₀ (by norm_num), zpow_one]
      rcases Int.even_or_odd (c 0) with h | h <;> simp [h.neg_one_zpow]
    have e : ∀ j, pairPerm (Equiv.swap (0 : Fin 4) 1) j = ![0, 2, 1] j := by decide
    have f : ∀ k, facePerm (Equiv.swap (0 : Fin 4) 1) k =
        ![1, 1, genPerm false, genPerm false] k := by decide
    simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, tetWeight,
      hQ _ _ e, Function.comp_apply, e]
    have hv : q ∘ ![0, 2, 1] = ![q 0, q 2, q 1] := by funext j; fin_cases j <;> rfl
    rw [hv]
    simp only [cons_val_zero, cons_val_one, h2]
    rw [H, opAct, sum_fin_four]
    simp [f, faceKernel_genPerm, genKernel, agree, Fin.prod_univ_four, one_apply,
      Equiv.swap_apply_def]
    refine Or.inl ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
    simpa [tetWeight] using Or.inl (mul_comm _ _)
  · obtain ⟨a, ha, H⟩ := dilogEntry_swap12 (P := (true = true)) (P' := (false = true)) rfl
      (by decide) hN hq h (c 0) (c 1)
    refine ⟨a, ha.trans ?_, fun y => ?_⟩
    · refine congrArg (· ^ (N / 2)) ?_
      simp only [Fin.mk_one]
      rw [show pairPerm (Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ 1))⁻¹ 2 = 0 by decide,
        show Equiv.Perm.sign (Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ 1)) = -1 by decide,
        show c 0 + c 2 = 1 - c 1 by linear_combination hc, zpow_sub₀ (by norm_num), zpow_one]
      rcases Int.even_or_odd (c 1) with h | h <;> simp [h.neg_one_zpow]
    have e : ∀ j, pairPerm (Equiv.swap (1 : Fin 4) 2) j = ![2, 1, 0] j := by decide
    have f : ∀ k, facePerm (Equiv.swap (1 : Fin 4) 2) k =
        ![genPerm false, 1, 1, genPerm true] k := by decide
    simp only [Fin.reduceFinMk, Fin.reduceCastSucc, Fin.reduceSucc, tetWeight,
      hQ _ _ e, Function.comp_apply, e]
    have hv : q ∘ ![2, 1, 0] = ![q 2, q 1, q 0] := by funext j; fin_cases j <;> rfl
    rw [hv]
    simp only [cons_val_zero, cons_val_one, h2]
    rw [H, opAct, sum_fin_four]
    simp [f, faceKernel_genPerm, genKernel, agree, Fin.prod_univ_four, one_apply,
      Equiv.swap_apply_def]
    refine Or.inl ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
    simpa [tetWeight] using Or.inl (mul_comm _ _)
  · obtain ⟨a, ha, H⟩ := dilogEntry_swap23 (P := (true = true)) (P' := (false = true)) rfl
      (by decide) hN hq h (c 0) (c 1)
    refine ⟨a, ha.trans ?_, fun y => ?_⟩
    · refine congrArg (· ^ (N / 2)) ?_
      simp only [Fin.reduceFinMk]
      rw [show pairPerm (Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ 2))⁻¹ 2 = 1 by decide,
        show Equiv.Perm.sign (Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ 2)) = -1 by decide,
        show c 1 + c 2 = 1 - c 0 by linear_combination hc, zpow_sub₀ (by norm_num), zpow_one]
      rcases Int.even_or_odd (c 0) with h | h <;> simp [h.neg_one_zpow]
    have e : ∀ j, pairPerm (Equiv.swap (2 : Fin 4) 3) j = ![0, 2, 1] j := by decide
    have f : ∀ k, facePerm (Equiv.swap (2 : Fin 4) 3) k =
        ![genPerm true, genPerm true, 1, 1] k := by decide
    simp only [Fin.reduceFinMk, Fin.reduceCastSucc, Fin.reduceSucc, tetWeight,
      hQ _ _ e, Function.comp_apply, e]
    have hv : q ∘ ![0, 2, 1] = ![q 0, q 2, q 1] := by funext j; fin_cases j <;> rfl
    rw [hv]
    simp only [cons_val_zero, cons_val_one, h2]
    rw [H, opAct, sum_fin_four]
    simp [f, faceKernel_genPerm, genKernel, agree, Fin.prod_univ_four, one_apply,
      Equiv.swap_apply_def]
    refine Or.inl ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
    simpa [tetWeight] using Or.inl (mul_comm _ _)

/-- An adjacent transposition of a tetrahedron of either sign. -/
theorem tetWeight_swap (hN : Odd N) {q : Fin 3 → ℂ} {c : Fin 3 → ℤ}
    (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (hc : c 0 + c 1 + c 2 = 1)
    (pos : Bool) (i : Fin 3) :
    ∃ a : ℂ, a ^ N = permSign N (Equiv.swap i.castSucc i.succ) c ∧ ∀ y,
      tetWeight N (!pos) (q ∘ pairPerm (Equiv.swap i.castSucc i.succ))
          (c ∘ pairPerm (Equiv.swap i.castSucc i.succ)) y =
        a * opAct (Equiv.swap i.castSucc i.succ)
          (fun k => faceKernel N (agree pos k) (facePerm (Equiv.swap i.castSucc i.succ) k))
          (tetWeight N pos q c) y := by
  cases pos
  swap
  · exact tetWeight_swap_true hN hq h hc i
  obtain ⟨hodd, hface, hinv⟩ := adjacent_swap_data i
  set g := Equiv.swap i.castSucc i.succ with hg
  set π := pairPerm g with hπ
  have hb : Function.Bijective π := pairPerm_bijective g
  have hs : ∀ {R : Type} [AddCommMonoid R] (f : Fin 3 → R),
      f (π 0) + f (π 1) + f (π 2) = f 0 + f 1 + f 2 := fun f => by
    rw [← Fin.sum_univ_three, ← Fin.sum_univ_three fun j => f (π j), hb.sum_comp f]
  obtain ⟨a, ha, H⟩ := tetWeight_swap_true hN (q := q ∘ π) (c := c ∘ π)
    (by simpa using (hs fun j => q j ^ N).trans hq) (fun j => h _)
    (by simpa using (hs c).trans hc) i
  have e1 : (q ∘ π) ∘ π = q := funext fun j => congrArg q (hinv j)
  have e2 : (c ∘ π) ∘ π = c := funext fun j => congrArg c (hinv j)
  simp only [← hg, ← hπ, e1, e2] at H
  have hsgn : permSign N g (c ∘ π) = permSign N g c := by
    rw [permSign, permSign, show g⁻¹ = g from Equiv.swap_inv _ _, Function.comp_apply,
      Function.comp_apply, ← hπ, hinv, add_comm (c (π 2))]
  rw [hsgn] at ha
  have ha1 : (a ^ N) * (a ^ N) = 1 := by rw [ha]; exact permSign_mul_self g c
  have ha0 : a ≠ 0 := by rintro rfl; simp [NeZero.ne N] at ha1
  refine ⟨a⁻¹, by rw [inv_pow, ← ha]; exact inv_eq_of_mul_eq_one_right ha1, fun y => ?_⟩
  rw [show tetWeight N false q c = fun x => _ from funext H, opAct_mul, opAct_opAct,
    inv_mul_cancel_left₀ ha0]
  have hgg : g * g = 1 := Equiv.swap_mul_self _ _
  have hK : ∀ k, faceKernel N (agree false (g k)) (facePerm g (g k)) *
      faceKernel N (agree true k) (facePerm g k) = 1 := fun k => by
    obtain ⟨hk, hagree, hkk⟩ := hface k
    rw [hkk, show false = !true from rfl, hagree true]
    rcases hk with e | ⟨b, e⟩
    · simp [e]
    · rw [e, faceKernel_genPerm, faceKernel_genPerm,
        (by decide : ∀ b, oddPerm (genPerm b) = true) b, Bool.xor_true, genKernel_not_mul]
  simp only [hK, hgg, opAct_one, Bool.not_false]

/-- A permutation of the vertices of a tetrahedron acts face by face, up to a scalar with the sign
`permSign` as `N`-th power, and keeps the agreements of the faces in step with their changes of
order. -/
theorem tetWeight_perm (hN : Odd N) {q : Fin 3 → ℂ} {c : Fin 3 → ℤ}
    (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (hc : c 0 + c 1 + c 2 = 1)
    (pos : Bool) (σ : Equiv.Perm (Fin 4)) :
    (∀ k, agree (xor pos (oddPerm σ)) (σ k) = xor (agree pos k) (oddPerm (facePerm σ k))) ∧
    ∃ a : ℂ, a ^ N = permSign N σ c ∧ ∀ y,
      tetWeight N (xor pos (oddPerm σ)) (q ∘ pairPerm σ⁻¹) (c ∘ pairPerm σ⁻¹) y =
        a * opAct σ (fun k => faceKernel N (agree pos k) (facePerm σ k))
          (tetWeight N pos q c) y := by
  have hmem : σ ∈ Submonoid.closure
      (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hmem using Submonoid.closure_induction_left with
  | one =>
    have e : oddPerm (1 : Equiv.Perm (Fin 4)) = false := by decide
    have e' : oddPerm (1 : Equiv.Perm (Fin 3)) = false := by decide
    have ep : pairPerm (1 : Equiv.Perm (Fin 4)) = id := funext (by decide)
    refine ⟨fun k => by rw [facePerm_one, e', e]; simp, 1, ?_, fun y => ?_⟩
    · rw [permSign, inv_one, ep, one_pow, id_eq, Equiv.Perm.sign_one, ← two_mul, zpow_mul]
      simp
    simp only [e, Bool.xor_false, inv_one, ep, Function.comp_id, facePerm_one, faceKernel_one,
      opAct_one, one_mul]
  | mul_left g hg τ hτ ih =>
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨hpar, a, ha, H⟩ := ih
    obtain ⟨hodd, hface, -⟩ := adjacent_swap_data i
    set g := Equiv.swap i.castSucc i.succ with hgdef
    have hsgn : xor pos (oddPerm (g * τ)) = !(xor pos (oddPerm τ)) := by
      rw [oddPerm_mul, hodd]; simp
    refine ⟨fun k => ?_, ?_⟩
    · rw [hsgn, Equiv.Perm.mul_apply, (hface (τ k)).2.1, hpar, facePerm_mul, oddPerm_mul]
      cases agree pos k <;> cases oddPerm (facePerm τ k) <;>
        cases oddPerm (facePerm g (τ k)) <;> rfl
    have hb := pairPerm_bijective τ⁻¹
    have hs : ∀ {R : Type} [AddCommMonoid R] (f : Fin 3 → R),
        f (pairPerm τ⁻¹ 0) + f (pairPerm τ⁻¹ 1) + f (pairPerm τ⁻¹ 2) = f 0 + f 1 + f 2 :=
      fun f => by
        rw [← Fin.sum_univ_three, ← Fin.sum_univ_three fun j => f (pairPerm τ⁻¹ j),
          hb.sum_comp f]
    obtain ⟨b, hb', G⟩ := tetWeight_swap hN (q := q ∘ pairPerm τ⁻¹) (c := c ∘ pairPerm τ⁻¹)
      (by simpa using (hs fun j => q j ^ N).trans hq) (fun j => h _)
      (by simpa using (hs c).trans hc) (xor pos (oddPerm τ)) i
    have hpair : pairPerm (g * τ)⁻¹ = pairPerm τ⁻¹ ∘ pairPerm g := funext fun j => by
      rw [_root_.mul_inv_rev, Equiv.swap_inv, Function.comp_apply, hgdef, pairPerm_mul_swap]
    have hK : ∀ k, ∃ d : ℂ, d ^ N = 1 ∧
        faceKernel N (agree (xor pos (oddPerm τ)) (τ k)) (facePerm g (τ k)) *
          faceKernel N (agree pos k) (facePerm τ k) =
            d • faceKernel N (agree pos k) (facePerm (g * τ) k) := fun k => by
      rw [hpar, facePerm_mul]
      rcases (hface (τ k)).1 with e | ⟨w, e⟩
      · exact ⟨1, one_pow _, by rw [e, one_mul, faceKernel_one, one_mul, one_smul]⟩
      · rw [e, faceKernel_genPerm]
        exact genKernel_mul_faceKernel hN _ _ _
    choose d hd hdK using hK
    refine ⟨b * a * ∏ k, d k, ?_, fun y => ?_⟩
    · rw [mul_pow, mul_pow, hb', ha, ← prod_pow, prod_congr rfl fun k _ => hd k, prod_const_one,
        mul_one, permSign, permSign, permSign, ← mul_pow, Function.comp_apply, Function.comp_apply,
        hpair, Function.comp_apply, show g⁻¹ = g from Equiv.swap_inv _ _, map_mul, Units.val_mul,
        Int.cast_mul, mul_mul_mul_comm, ← zpow_add₀ (by norm_num)]
      congr 2
      rw [show c (pairPerm τ⁻¹ (pairPerm g 2)) + c (pairPerm τ⁻¹ 2) + (c (pairPerm τ⁻¹ 2) + c 2) =
        c (pairPerm τ⁻¹ (pairPerm g 2)) + c 2 + 2 * c (pairPerm τ⁻¹ 2) by ring,
        zpow_add₀ (by norm_num), zpow_mul]
      simp
    rw [hsgn, hpair, ← Function.comp_assoc, ← Function.comp_assoc, G,
      show tetWeight N (xor pos (oddPerm τ)) (q ∘ pairPerm τ⁻¹) (c ∘ pairPerm τ⁻¹) =
        fun x => _ from funext H, opAct_mul, opAct_opAct]
    simp only [← hgdef, hdK, opAct_smul]
    ring

end SpineCalculus.Dilogarithm

end
