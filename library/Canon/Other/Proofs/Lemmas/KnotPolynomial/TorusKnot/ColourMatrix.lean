import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.FullTwist
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Crossings in labels from the lowest weight, over any ring

In labels counted from the lowest weight and up to a gauge, a positive crossing of two strands of
colour `N` is `A ^ (N² - 1)` times a matrix of Laurent polynomials in `A`, which at `A = 1` is the
transposition of the two labels.

## Main results

* `Canon.TorusKnotJones.torusMatrix_pow_diag`
* `Canon.TorusKnotJones.sum_colourProd_one_diag`
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Canon.MelvinMorton Canon.QHolonomicity Canon.QHolonomicity.WeightModule

namespace Canon.TorusKnotJones

variable {R S : Type*} [CommRing R] [CommRing S] (a : Rˣ) (N n : ℕ)

/-- The positive crossing at the positions `i` and `i + 1` in labels from the lowest weight,
without its framing factor; the identity when there is no such pair. -/
def colourOp (i : ℕ) : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) R :=
  if h : i < n then
    of fun w' w =>
      if ∀ j, j ≠ (⟨i, h⟩ : Fin n).castSucc → j ≠ (⟨i, h⟩ : Fin n).succ → w' j = w j then
        colourWeight a (a ^ (N : ℤ)) true ((w (⟨i, h⟩ : Fin n).succ).rev : ℕ)
          ((w (⟨i, h⟩ : Fin n).castSucc).rev : ℕ) ((w' (⟨i, h⟩ : Fin n).castSucc).rev : ℕ)
          ((w' (⟨i, h⟩ : Fin n).succ).rev : ℕ)
      else 0
  else 1

/-- The matrix of the braid that moves one strand across all others, in these labels. -/
def colourProd : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) R :=
  ascProd (colourOp a N n) 0 n

theorem colourOp_map (f : R →+* S) (i : ℕ) :
    f.mapMatrix (colourOp a N n i) = colourOp (Units.map f.toMonoidHom a) N n i := by
  unfold colourOp
  split_ifs with h
  · ext w' w
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, apply_ite f, map_zero,
      map_colourWeight, map_zpow]
  · exact map_one _

theorem colourProd_map (f : R →+* S) :
    f.mapMatrix (colourProd a N n) = colourProd (Units.map f.toMonoidHom a) N n := by
  rw [colourProd, colourProd, ascProd, ascProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => colourOp_map a N n f _)

section One

/-- The matrix of a permutation of the positions, acting on labellings. -/
def labelPermMatrix (R : Type*) [CommRing R] (N : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) R :=
  of fun w' w => if w' = w ∘ σ then 1 else 0

theorem labelPermMatrix_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    labelPermMatrix R N σ * labelPermMatrix R N τ = labelPermMatrix R N (τ * σ) := by
  ext w' w
  rw [Matrix.mul_apply, Finset.sum_eq_single (w ∘ τ)
    (fun v _ hv => mul_eq_zero_of_right _ (by simp [labelPermMatrix, hv])) (by simp)]
  simp [labelPermMatrix, Function.comp_assoc]
  exact if_congr Iff.rfl rfl rfl

theorem labelPermMatrix_one {m : ℕ} :
    labelPermMatrix R N (1 : Equiv.Perm (Fin m)) = 1 := by
  ext w' w
  simp [labelPermMatrix, one_apply]

theorem colourWeight_one (u l u' l' : ℕ) :
    colourWeight (1 : Rˣ) ((1 : Rˣ) ^ (N : ℤ)) true u l u' l' =
      if l' = l ∧ u' = u then 1 else 0 := by
  rw [colourWeight]
  by_cases h : l' ≤ l ∧ l' + u' = l + u
  swap
  · rw [if_neg h, if_neg fun e => h ⟨e.1.le, by omega⟩]
  rw [if_pos h]
  by_cases hl : l' = l
  · rw [if_pos ⟨hl, by omega⟩, hl, Nat.sub_self]
    simp [colourEntry, leadingUnit]
  · rw [if_neg fun e => hl e.1, colourEntry, prod_eq_zero (i := 0) (mem_range.2 (by omega))
      (by simp [loweringFactor]), mul_zero]

/-- At `A = 1` the crossing exchanges the two labels. -/
theorem colourOp_one {i : ℕ} (h : i < n) :
    colourOp (1 : Rˣ) N n i =
      labelPermMatrix R N (Equiv.swap (⟨i, h⟩ : Fin n).castSucc (⟨i, h⟩ : Fin n).succ) := by
  ext w' w
  simp only [colourOp, dif_pos h, of_apply, labelPermMatrix, colourWeight_one, Fin.val_inj,
    Fin.rev_inj]
  set p := (⟨i, h⟩ : Fin n).castSucc
  set q := (⟨i, h⟩ : Fin n).succ
  rw [← ite_and]
  refine if_congr ⟨fun hw => funext fun j => ?_, fun hw => ?_⟩ rfl rfl
  · rcases eq_or_ne j p with rfl | hp
    · simp [hw.2.2]
    rcases eq_or_ne j q with rfl | hq
    · simp [hw.2.1]
    simp [Equiv.swap_apply_of_ne_of_ne hp hq, hw.1 j hp hq]
  · subst hw
    exact ⟨fun j hp hq => by simp [Equiv.swap_apply_of_ne_of_ne hp hq], by simp, by simp⟩

/-- The transposition of the positions `i` and `i + 1`. -/
def positionSwap (i : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  if h : i < n then Equiv.swap (⟨i, h⟩ : Fin n).castSucc (⟨i, h⟩ : Fin n).succ else 1

theorem colourProd_one :
    colourProd (1 : Rˣ) N n = labelPermMatrix R N (descProd (positionSwap n) 0 n) := by
  suffices ∀ k, k ≤ n → ascProd (colourOp (1 : Rˣ) N n) 0 k =
      labelPermMatrix R N (descProd (positionSwap n) 0 k) from this n le_rfl
  intro k hk
  induction k with
  | zero => rw [ascProd_zero, descProd_zero, labelPermMatrix_one]
  | succ k ih =>
    rw [ascProd_succ, descProd_succ, ih (by omega), colourOp_one (h := by omega),
      labelPermMatrix_mul, positionSwap, dif_pos (show 0 + k < n by omega)]

theorem descProd_positionSwap : descProd (positionSwap n) 0 n = (finRotate (n + 1))⁻¹ := by
  have key : ∀ k, k ≤ n → ∀ x : Fin (n + 1), ((descProd (positionSwap n) 0 k) x : ℕ) =
      if (x : ℕ) = 0 then k else if (x : ℕ) ≤ k then (x : ℕ) - 1 else x := by
    intro k
    induction k with
    | zero => intro _ x; simp only [descProd_zero, Equiv.Perm.one_apply]; split_ifs <;> omega
    | succ k ih =>
      intro hk x
      have hx := ih (by omega) x
      rw [descProd_succ, Equiv.Perm.mul_apply, zero_add, positionSwap, dif_pos (by omega),
        Equiv.swap_apply_def]
      simp only [apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hx]
      split_ifs <;> omega
  rw [eq_inv_iff_mul_eq_one]
  refine Equiv.ext fun x => Fin.ext ?_
  rw [Equiv.Perm.mul_apply, key n le_rfl, Equiv.Perm.one_apply]
  simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
  have := x.isLt
  by_cases h : (x : ℕ) = n <;> simp [h]
  omega

theorem labelPermMatrix_pow {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∀ k : ℕ, labelPermMatrix R N σ ^ k = labelPermMatrix R N (σ ^ k)
  | 0 => by rw [pow_zero, pow_zero, labelPermMatrix_one]
  | k + 1 => by rw [pow_succ, labelPermMatrix_pow σ k, labelPermMatrix_mul, ← pow_succ']

/-- Only constant labellings are fixed by a generating power of the cyclic shift. -/
theorem comp_finRotate_inv_pow_eq_iff {q : ℕ} (hq : Nat.Coprime q (n + 1))
    (w : Fin (n + 1) → Fin N) : w = w ∘ ⇑((finRotate (n + 1))⁻¹ ^ q) ↔ ∀ x, w x = w 0 := by
  refine ⟨fun h => ?_, fun h => funext fun x => by simp [h x, h]⟩
  set ρ := (finRotate (n + 1))⁻¹
  have hrot : ∀ (k : ℕ) (x : Fin (n + 1)), (finRotate (n + 1) ^ k) x = x + (k : Fin (n + 1)) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]
  have hρ : ρ ^ (n + 1) = 1 := by
    rw [inv_pow, inv_eq_one]
    exact Equiv.ext fun x => by rw [hrot]; simp
  let H : Submonoid (Equiv.Perm (Fin (n + 1))) :=
    { carrier := {σ | w ∘ ⇑σ = w}
      one_mem' := rfl
      mul_mem' := fun {σ τ} hσ hτ => by
        change (w ∘ ⇑σ) ∘ ⇑τ = w
        rw [show w ∘ ⇑σ = w from hσ, show w ∘ ⇑τ = w from hτ] }
  have hρH : ρ ∈ H := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact funext fun x => congrArg w (Fin.ext (by omega))
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hq (by omega)
    have h1 : (ρ ^ q) ^ u ∈ H := H.pow_mem h.symm u
    rwa [← pow_mul, ← Nat.div_add_mod (q * u) (n + 1), pow_add, pow_mul, hρ, one_pow, one_mul,
      hu, pow_one] at h1
  have hstep : ∀ x, w (x + 1) = w x := fun x => by
    have := congrFun hρH (x + 1)
    rwa [Function.comp_apply, show ρ (x + 1) = x from
      (finRotate (n + 1)).symm_apply_eq.2 (finRotate_apply x).symm, eq_comm] at this
  intro x
  have : ∀ k : ℕ, w (k : Fin (n + 1)) = w 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hstep, ih]
  simpa using this (x : ℕ)

/-- At `A = 1` the diagonal of a generating power of the cyclic braid is supported on the constant
labellings. -/
theorem sum_colourProd_one_diag {q : ℕ} (hq : Nat.Coprime q (n + 1))
    (F : (Fin (n + 1) → Fin N) → R) :
    ∑ w, F w * (colourProd (1 : Rˣ) N n ^ q) w w = ∑ j : Fin N, F fun _ => j := by
  rw [colourProd_one, descProd_positionSwap, labelPermMatrix_pow]
  simp only [labelPermMatrix, of_apply, comp_finRotate_inv_pow_eq_iff N n hq, mul_ite, mul_one,
    mul_zero]
  rw [← sum_filter]
  refine sum_nbij' (fun w => w 0) (fun j _ => j) (fun _ _ => mem_univ _)
    (fun j _ => mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩)
    (fun w hw => funext fun x => ((mem_filter.1 hw).2 x).symm) (fun _ _ => rfl) fun w hw => ?_
  exact congrArg F (funext (mem_filter.1 hw).2)

end One

section Gauge

variable {K : Type*} [Field K] {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)

include hA

/-- A crossing times the gauge is the gauge times the crossing in labels from the lowest weight
and the framing factor. -/
theorem crossingOp_mul_gauge (i : ℕ) (hi : i < n) :
    crossingOp A N n i * diagonal (fun w => ∏ j, gauge A N ((w j).rev : ℕ)) =
      ((A ^ ((N : ℤ) ^ 2 - 1) : Kˣ) : K) •
        (diagonal (fun w => ∏ j, gauge A N ((w j).rev : ℕ)) * colourOp A N n i) := by
  ext w' w
  rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, crossingOp, colourOp, dif_pos hi, dif_pos hi]
  simp only [WeightModule.localMatrix, of_apply, smul_eq_mul]
  split_ifs with h
  swap
  · simp
  set p := (⟨i, hi⟩ : Fin n).castSucc
  set q := (⟨i, hi⟩ : Fin n).succ
  have hpq : q ≠ p := (Fin.castSucc_lt_succ).ne'
  have hrest : ∀ v : Fin (n + 1) → Fin N, ∏ j, gauge A N ((v j).rev : ℕ) =
      gauge A N ((v p).rev : ℕ) * (gauge A N ((v q).rev : ℕ) *
        ∏ j ∈ (univ.erase p).erase q, gauge A N ((v j).rev : ℕ)) := fun v => by
    rw [← mul_prod_erase univ (fun j => gauge A N ((v j).rev : ℕ)) (mem_univ p),
      ← mul_prod_erase (univ.erase p) (fun j => gauge A N ((v j).rev : ℕ))
        (mem_erase.2 ⟨hpq, mem_univ q⟩)]
  have hsame : ∏ j ∈ (univ.erase p).erase q, gauge A N ((w' j).rev : ℕ) =
      ∏ j ∈ (univ.erase p).erase q, gauge A N ((w j).rev : ℕ) := prod_congr rfl fun j hj => by
    rw [h j (mem_erase.1 (mem_of_mem_erase hj)).1 (mem_erase.1 hj).1]
  rw [hrest w, hrest w', hsame]
  have hr := irreducibleWeight_rev hA N true (w q).rev (w p).rev (w' p).rev (w' q).rev
  simp only [Fin.rev_rev, if_true, one_mul, irreducibleWeight] at hr
  simp only [WeightModule.crossingMatrix, of_apply, if_true]
  linear_combination (∏ j ∈ (univ.erase p).erase q, gauge A N ((w j).rev : ℕ)) * hr

/-- The diagonal of a power of the torus braid is that of its Laurent form times the framing
factor. -/
theorem torusMatrix_pow_diag (m : ℕ) (w : Fin (n + 1) → Fin N) :
    (torusMatrix A N n ^ m) w w =
      ((A ^ ((N : ℤ) ^ 2 - 1) : Kˣ) : K) ^ (n * m) * (colourProd A N n ^ m) w w := by
  set D := diagonal fun w : Fin (n + 1) → Fin N => ∏ j, gauge A N ((w j).rev : ℕ)
  set c := ((A ^ ((N : ℤ) ^ 2 - 1) : Kˣ) : K)
  have h1 : torusMatrix A N n * D = c ^ n • (D * colourProd A N n) := by
    suffices ∀ k, k ≤ n → ascProd (crossingOp A N n) 0 k * D =
        c ^ k • (D * ascProd (colourOp A N n) 0 k) from this n le_rfl
    intro k hk
    induction k with
    | zero => rw [ascProd_zero, ascProd_zero, one_mul, mul_one, pow_zero, one_smul]
    | succ k ih =>
      rw [ascProd_succ, ascProd_succ, mul_assoc, crossingOp_mul_gauge N n hA _ (by omega),
        mul_smul_comm, ← mul_assoc, ih (by omega), smul_mul_assoc, smul_smul, mul_assoc,
        show c * c ^ k = c ^ (k + 1) from (pow_succ' c k).symm]
  have hm : torusMatrix A N n ^ m * D = c ^ (n * m) • (D * colourProd A N n ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, h1, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ, ← pow_add, show n + n * m = n * (m + 1) by ring]
  have he := congrFun₂ hm w w
  rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul] at he
  refine mul_right_cancel₀ (b := ∏ j, gauge A N ((w j).rev : ℕ))
    (prod_ne_zero_iff.2 fun j _ => gauge_ne_zero hA N _) ?_
  linear_combination he

end Gauge

end Canon.TorusKnotJones

end
