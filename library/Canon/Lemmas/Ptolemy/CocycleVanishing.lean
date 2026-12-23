/-
Vanishing of functions of logarithms that are constant along paths and satisfy the five-term
relation.
-/
import Canon.Lemmas.Ptolemy.GenericConnected

/-!
# Vanishing of a path-constant cocycle on generic tuples

A function of a generic quadruple of cosets and logarithms of its coordinates that is constant
along smooth paths does not depend on the logarithms, as each coordinate has a meridian; by
connectedness it is constant, and a five-term relation with alternating signs leaves the constant.

## Main results

* `Ptolemy.eq_add_of_pathConstant`: independence of the logarithms.
* `Ptolemy.eq_zero_of_pathConstant_of_fiveTerm`: the function vanishes.
-/

noncomputable section

open Finset Matrix
open scoped ContDiff

namespace Ptolemy

variable {n : ℕ} {A : Type*}
  {K : (Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) → (Index n → ℂ) → A}

/-- `K` is constant along smooth paths of representatives with smooth logarithms. -/
def IsPathConstant
    (K : (Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) → (Index n → ℂ) → A) : Prop :=
  ∀ (g : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ) (L : ℝ → Index n → ℂ),
    (∀ i r c, ContDiff ℝ ∞ fun u => (g u i : Matrix (Fin n) (Fin n) ℂ) r c) →
    (∀ p, ContDiff ℝ ∞ fun u => L u p) →
    (∀ u, IsCosetLog (fun i => (g u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
      (L u)) →
    K (fun i => (g 0 i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) (L 0) =
      K (fun i => (g 1 i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) (L 1)

/-- Logarithms stay logarithms after adding multiples of `2πi`. -/
theorem IsCosetLog.add_int {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    {ℓ : Index n → ℂ} (hℓ : IsCosetLog q ℓ) (m : Index n → ℤ) :
    IsCosetLog q fun p => ℓ p + m p * (2 * Real.pi * Complex.I) := fun p => by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hℓ p]

/-- A path-constant function sees no change of the logarithm of one coordinate by `2πi`. -/
theorem eq_add_single_of_pathConstant [NeZero n] (hK : IsPathConstant K) (p : Index n)
    {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} {ℓ : Index n → ℂ}
    (hℓ : IsCosetLog q ℓ) :
    K q (fun r => ℓ r + (if r = p then 1 else 0) * (2 * Real.pi * Complex.I)) = K q ℓ := by
  obtain ⟨g, L, hg, hLc, hL, hg1, hL1⟩ := exists_cosetLog_meridian p
  -- a path to the base of the meridian
  obtain ⟨g', L', hg', hLc', hL', hg0', hg1', hL0'⟩ := exists_cosetLog_path hℓ
    fun t ht => (hL 0).cosetDet_ne_zero ht
  have h1 : IsCosetLog (fun i => (g 0 i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
      (L' 1) := fun r => by rw [hL' 1 r, funext hg1']
  choose m hm using fun r => Complex.exp_eq_exp_iff_exists_int.1 ((h1 r).trans (hL 0 r).symm)
  -- the meridian with these logarithms
  have hloop := hK g (fun u r => L u r + m r * (2 * Real.pi * Complex.I)) hg
    (fun r => (hLc r).add contDiff_const) fun u => (hL u).add_int m
  rw [hg1] at hloop
  let δ : Index n → ℤ := fun r => if r = p then 1 else 0
  have hshift := hK g' (fun u r => L' u r + δ r * (2 * Real.pi * Complex.I)) hg'
    (fun r => (hLc' r).add contDiff_const) fun u => (hL' u).add_int δ
  have hbase := hK g' L' hg' hLc' hL'
  simp only [funext hg0', funext hg1', hL0'] at hshift hbase
  rw [hbase, show L' 1 = fun r => L 0 r + m r * (2 * Real.pi * Complex.I) from funext hm, hloop]
  convert hshift using 2
  · funext r
    simp only [δ]
    split_ifs <;> simp
  · funext r
    rw [hL1, hm]
    simp only [δ]
    split_ifs <;> simp [add_right_comm]

/-- A path-constant function does not depend on the logarithms. -/
theorem eq_add_of_pathConstant [NeZero n] (hK : IsPathConstant K)
    {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} (m : Index n → ℤ)
    {ℓ : Index n → ℂ} (hℓ : IsCosetLog q ℓ) :
    K q (fun r => ℓ r + m r * (2 * Real.pi * Complex.I)) = K q ℓ := by
  classical
  -- the changes without effect form a group that contains the generators
  let G : AddSubgroup (Index n → ℤ) :=
    { carrier := {m | ∀ ℓ, IsCosetLog q ℓ →
        K q (fun r => ℓ r + m r * (2 * Real.pi * Complex.I)) = K q ℓ}
      zero_mem' := fun ℓ _ => by simp
      add_mem' := fun {a b} ha hb ℓ h => by
        rw [← ha ℓ h, ← hb _ (h.add_int a)]
        congr 1
        funext r
        simp only [Pi.add_apply, Int.cast_add]
        ring
      neg_mem' := fun {a} ha ℓ h => by
        have := ha _ (h.add_int (-a))
        simp only [Pi.neg_apply, Int.cast_neg, neg_mul, neg_add_cancel_right] at this ⊢
        exact this.symm }
  have hfin : Finite (Index n) := Finite.of_injective
    (fun t : Index n => fun i => (⟨t.1 i, Nat.lt_succ_of_le (le_of_sum_eq t.2.1 i)⟩ : Fin (n + 1)))
    fun s t h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  have := Fintype.ofFinite (Index n)
  have hm : m ∈ G := by
    rw [← Finset.univ_sum_single m]
    refine sum_mem fun p _ => ?_
    rw [show (Pi.single p (m p) : Index n → ℤ) = m p • (Pi.single p 1 : Index n → ℤ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]]
    refine zsmul_mem (show (Pi.single p 1 : Index n → ℤ) ∈ G from fun ℓ h => ?_) _
    rw [← eq_add_single_of_pathConstant hK p h]
    congr 1
    funext r
    rcases eq_or_ne r p with rfl | hr <;> simp [*]
  exact hm ℓ hℓ

variable [AddCommGroup A]

/-- **Vanishing**: a function of generic quadruples with logarithms that is constant along smooth
paths and satisfies the five-term relation of five cosets with generic faces, at the principal
logarithms, is zero. -/
theorem eq_zero_of_pathConstant_of_fiveTerm [NeZero n] (hK : IsPathConstant K)
    {Q : Fin 5 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hQ : ∀ (i : Fin 5) (t : Fin 4 → ℕ), ∑ l, t l = n → cosetDet (Q ∘ i.succAbove) t ≠ 0)
    (hfive : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • K (Q ∘ i.succAbove)
      (fun p => Complex.log (cosetDet (Q ∘ i.succAbove) p.1)) = 0)
    {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} {ℓ : Index n → ℂ}
    (hℓ : IsCosetLog q ℓ) : K q ℓ = 0 := by
  have hlog : ∀ a : Fin 5, IsCosetLog (Q ∘ a.succAbove)
      fun p => Complex.log (cosetDet (Q ∘ a.succAbove) p.1) := fun a p =>
    Complex.exp_log (hQ a p.1 p.2.1)
  have hconst : ∀ q' ℓ', IsCosetLog q' ℓ' → K q' ℓ' = K q ℓ := by
    intro q' ℓ' h'
    obtain ⟨g, L, hg, hLc, hL, g0, g1, hL0⟩ := exists_cosetLog_path hℓ
      fun t ht => h'.cosetDet_ne_zero ht
    have h := hK g L hg hLc hL
    rw [funext g0, funext g1, hL0] at h
    have h1 : IsCosetLog q' (L 1) := fun p => by rw [hL 1 p, funext g1]
    choose m hm using fun p => Complex.exp_eq_exp_iff_exists_int.1 ((h' p).trans (h1 p).symm)
    rw [funext hm, eq_add_of_pathConstant hK m h1, h]
  simp only [hconst _ _ (hlog _), Fin.sum_univ_five] at hfive
  simpa using hfive

end Ptolemy

end
