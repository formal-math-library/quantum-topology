/-
The stable classes compatible with gluing to first order are the variations of an R-matrix.
-/
import Canon.Lemmas.StableMappingClass.Recon.Stable.Handle
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Stable classes compatible with gluing to first order

On the smooth curves of large genus a class of degree `2(k + 1)` is the value of a polynomial in
`κ_1, …, κ_{k+1}` and the cotangent classes `ψ_i`.  Suppose such values are linear in `n` vectors,
symmetric, compatible with forgetting the unit and, read modulo `ψ' + ψ''` at a separating node,
satisfy the rule of a derivation over a semisimple theory of degree zero.  Then they are the
first variation of an `R`-matrix: for an endomorphism `δ` with `η(δu, w) = (-1)^k η(u, δw)` the
value is `∑_i ω(…, δv_i, …)ψ_i^{k+1} - ω(v, δ1)κ_{k+1}`.  In rank one `δ` is a number, zero for
odd `k`.

## Main definitions

* `StableMappingClass.Recon.IsStableVariation f k G₀ val`: the conditions on the values.

## Main results

* `StableMappingClass.Recon.IsStableVariation.exists_delta`: they are such a variation.
-/

open Finset StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} (f : Frame F) (k G₀ : ℕ)

/-- Values of classes of degree `2(k + 1)` on the smooth curves of genus at least `G₀`, which are
compatible with gluing to first order. -/
structure IsStableVariation
    (val : ∀ (_G m : ℕ), (Fin (k + 1) → ℂ) → (Fin m → ℂ) →
      MultilinearMap ℂ (fun _ : Fin m => V) ℂ) : Prop where
  /-- The values are homogeneous, `κ_j` of weight `j` and `ψ` of weight one. -/
  homogeneous : ∀ G m, G₀ ≤ G → 1 ≤ m → ∀ (s : ℂ) κ ψ v,
    val G m (fun j => s ^ ((j : ℕ) + 1) * κ j) (fun i => s * ψ i) v =
      s ^ (k + 1) * val G m κ ψ v
  /-- They do not depend on the order of the points. -/
  symm : ∀ G m, G₀ ≤ G → 1 ≤ m → ∀ (σ : Equiv.Perm (Fin m)) κ ψ v,
    val G m κ (ψ ∘ σ) (v ∘ σ) = val G m κ ψ v
  /-- Forgetting a second point carrying the unit. -/
  forget : ∀ G, G₀ ≤ G → ∀ κ (ψ : Fin 1 → ℂ) (t : ℂ) (v : Fin 1 → V),
    val G 2 κ (Fin.snoc ψ t) (Fin.snoc v F.unit) =
      val G 1 (fun j => κ j - t ^ ((j : ℕ) + 1)) ψ v
  /-- Gluing, read modulo `ψ' + ψ''`. -/
  split : ∀ G₁ G₂ n₁ n₂ m (h : n₁ + n₂ = m), 1 ≤ m → G₀ ≤ G₁ → G₀ ≤ G₂ → ∀ κ κ' ψ (t : ℂ) v,
    val (G₁ + G₂) m (κ + κ') ψ v = ∑ i,
      (val G₁ (n₁ + 1) κ (Fin.snoc (fun a => ψ (Fin.cast h (Fin.castAdd n₂ a))) t)
          (Fin.snoc (fun a => v (Fin.cast h (Fin.castAdd n₂ a))) (f.basis i)) *
        f.tqftValue G₂ (Fin.snoc (fun a => v (Fin.cast h (Fin.natAdd n₁ a)))
          (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) +
      f.tqftValue G₁ (Fin.snoc (fun a => v (Fin.cast h (Fin.castAdd n₂ a))) (f.basis i)) *
        val G₂ (n₂ + 1) κ' (Fin.snoc (fun a => ψ (Fin.cast h (Fin.natAdd n₁ a))) (-t))
          (Fin.snoc (fun a => v (Fin.cast h (Fin.natAdd n₁ a)))
            (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)))

namespace IsStableVariation

variable {f k G₀} {val : ∀ (_G m : ℕ), (Fin (k + 1) → ℂ) → (Fin m → ℂ) →
    MultilinearMap ℂ (fun _ : Fin m => V) ℂ} (H : IsStableVariation f k G₀ val)

include H

/-- At zero the values vanish. -/
theorem val_zero {G m : ℕ} (hG : G₀ ≤ G) (hm : 1 ≤ m) (v : Fin m → V) : val G m 0 0 v = 0 := by
  have h := H.homogeneous G m hG hm 0 0 0 v
  rwa [zero_pow (Nat.succ_ne_zero k), zero_mul,
    show (fun j : Fin (k + 1) => (0 : ℂ) ^ ((j : ℕ) + 1) * (0 : Fin (k + 1) → ℂ) j) = 0 from
      funext fun j => mul_zero _,
    show (fun i : Fin m => (0 : ℂ) * (0 : Fin m → ℂ) i) = 0 from funext fun i => mul_zero _] at h

omit H in
/-- The value on the first side of a node. -/
theorem sum_left (G₁ G₂ : ℕ) {n₁ n₂ : ℕ} (κ : Fin (k + 1) → ℂ) (φ : Fin (n₁ + 1) → ℂ)
    (w : Fin n₁ → V) (w' : Fin n₂ → V) :
    ∑ i, val G₁ (n₁ + 1) κ φ (Fin.snoc w (f.basis i)) *
        f.tqftValue G₂ (Fin.snoc w' (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) =
      val G₁ (n₁ + 1) κ φ (Fin.snoc w (f.handleVector G₂ w')) := by
  have key := f.sum_mul_tqftValue_dual G₂
    ((val G₁ (n₁ + 1) κ φ).toLinearMap (Fin.snoc w 0) (Fin.last n₁)) w'
  simpa [MultilinearMap.toLinearMap_apply, Fin.update_snoc_last] using key

omit H in
/-- The value on the second side of a node. -/
theorem sum_right (G₁ G₂ : ℕ) {n₁ n₂ : ℕ} (κ : Fin (k + 1) → ℂ) (φ : Fin (n₂ + 1) → ℂ)
    (w : Fin n₁ → V) (w' : Fin n₂ → V) :
    ∑ i, f.tqftValue G₁ (Fin.snoc w (f.basis i)) *
        val G₂ (n₂ + 1) κ φ
          (Fin.snoc w' (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) =
      val G₂ (n₂ + 1) κ φ (Fin.snoc w' (f.handleVector G₁ w)) := by
  have key := f.sum_tqftValue_mul_dual G₁
    ((val G₂ (n₂ + 1) κ φ).toLinearMap (Fin.snoc w' 0) (Fin.last n₂)) w
  simpa [MultilinearMap.toLinearMap_apply, Fin.update_snoc_last] using key

/-- The gluing rule with the contractions carried out. -/
theorem split_eq {G₁ G₂ n₁ n₂ m : ℕ} (h : n₁ + n₂ = m) (hm : 1 ≤ m) (h₁ : G₀ ≤ G₁) (h₂ : G₀ ≤ G₂)
    (κ κ' : Fin (k + 1) → ℂ) (ψ : Fin m → ℂ) (t : ℂ) (v : Fin m → V) :
    val (G₁ + G₂) m (κ + κ') ψ v =
      val G₁ (n₁ + 1) κ (Fin.snoc (fun a => ψ (Fin.cast h (Fin.castAdd n₂ a))) t)
          (Fin.snoc (fun a => v (Fin.cast h (Fin.castAdd n₂ a)))
            (f.handleVector G₂ fun a => v (Fin.cast h (Fin.natAdd n₁ a)))) +
        val G₂ (n₂ + 1) κ' (Fin.snoc (fun a => ψ (Fin.cast h (Fin.natAdd n₁ a))) (-t))
          (Fin.snoc (fun a => v (Fin.cast h (Fin.natAdd n₁ a)))
            (f.handleVector G₁ fun a => v (Fin.cast h (Fin.castAdd n₂ a)))) := by
  rw [H.split G₁ G₂ n₁ n₂ m h hm h₁ h₂ κ κ' ψ t v, Finset.sum_add_distrib, sum_left, sum_right]

omit H in
/-- An empty tuple with one more entry, all zero. -/
theorem snoc_zero {n : ℕ} : (Fin.snoc (fun _ => 0) 0 : Fin (n + 1) → ℂ) = 0 :=
  funext fun i => Fin.lastCases (by simp) (fun j => by simp) i

/-- The value is additive in the classes `κ`. -/
theorem kappa_add {G m : ℕ} (hG : 2 * G₀ ≤ G) (hm : 1 ≤ m) (κ κ' : Fin (k + 1) → ℂ)
    (v : Fin m → V) : val G m (κ + κ') 0 v = val G m κ 0 v + val G m κ' 0 v := by
  obtain ⟨G', hG', rfl⟩ : ∃ G', G₀ ≤ G' ∧ G' + G₀ = G := ⟨G - G₀, by omega, by omega⟩
  have h0 := fun κ κ' => H.split_eq (show m + 0 = m from rfl) hm hG' le_rfl κ κ'
    (0 : Fin m → ℂ) 0 v
  simp only [Pi.zero_apply, neg_zero, snoc_zero] at h0
  have h1 := h0 κ 0
  have h2 := h0 0 κ'
  rw [add_zero, H.val_zero le_rfl (by omega), add_zero] at h1
  rw [zero_add, H.val_zero hG' (by omega), zero_add] at h2
  rw [h0 κ κ', h1, h2]

/-- The value splits off the cotangent class of the first point. -/
theorem val_split_first {G m : ℕ} (hG : 2 * G₀ ≤ G) (κ : Fin (k + 1) → ℂ) (ψ : Fin (m + 1) → ℂ)
    (v : Fin (m + 1) → V) :
    val G (m + 1) κ ψ v = val G (m + 1) 0 (Pi.single 0 (ψ 0)) v +
      val G (m + 1) κ (Function.update ψ 0 0) v := by
  obtain ⟨G', hG', rfl⟩ : ∃ G', G₀ ≤ G' ∧ G' + G₀ = G := ⟨G - G₀, by omega, by omega⟩
  have hsum : 1 + m = m + 1 := Nat.add_comm 1 m
  have hA : ∀ a : Fin 1, Fin.cast hsum (Fin.castAdd m a) = 0 := fun a => Fin.ext (by simp)
  have hB : ∀ a : Fin m, Fin.cast hsum (Fin.natAdd 1 a) = a.succ := fun a =>
    Fin.ext (by simp)
  have h0 := fun κ κ' ψ => H.split_eq hsum (by omega) hG' le_rfl κ κ' ψ 0 v
  simp only [hA, hB, neg_zero] at h0
  have h1 := h0 0 κ ψ
  have h2 := h0 0 0 (Pi.single 0 (ψ 0))
  have h3 := h0 0 κ (Function.update ψ 0 0)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _), zero_add, snoc_zero,
    H.val_zero le_rfl (Nat.succ_pos m), add_zero] at h1 h2 h3
  simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), snoc_zero,
    H.val_zero hG' (Nat.succ_pos 1), zero_add] at h3
  rw [h1, h2, h3]

/-- The value splits off the cotangent class of any point. -/
theorem val_split_point {G m : ℕ} (hG : 2 * G₀ ≤ G) (hm : 1 ≤ m) (κ : Fin (k + 1) → ℂ)
    (ψ : Fin m → ℂ) (v : Fin m → V) (i : Fin m) :
    val G m κ ψ v = val G m 0 (Pi.single i (ψ i)) v + val G m κ (Function.update ψ i 0) v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  set σ := Equiv.swap 0 i with hσ
  have hs : ∀ κ ψ, val G (m + 1) κ ψ v = val G (m + 1) κ (ψ ∘ σ) (v ∘ σ) := fun κ ψ =>
    (H.symm G (m + 1) (by omega) hm σ κ ψ v).symm
  rw [hs κ ψ, H.val_split_first hG κ (ψ ∘ σ) (v ∘ σ), hs 0 (Pi.single i (ψ i)),
    hs κ (Function.update ψ i 0)]
  refine congrArg₂ (fun a b => val G (m + 1) 0 a (v ∘ σ) + val G (m + 1) κ b (v ∘ σ)) ?_ ?_ <;>
    funext j
  · by_cases hj : j = 0
    · subst hj; simp [σ]
    · have : σ j ≠ i := fun h => hj (σ.injective (h.trans (by simp [σ])))
      simp [hj, this]
  · by_cases hj : j = 0
    · subst hj; simp [σ]
    · have : σ j ≠ i := fun h => hj (σ.injective (h.trans (by simp [σ])))
      simp [hj, this]

/-- The value is a sum of functions of one class each. -/
theorem val_eq_sum {G m : ℕ} (hG : 2 * G₀ ≤ G) (hm : 1 ≤ m) (κ : Fin (k + 1) → ℂ)
    (ψ : Fin m → ℂ) (v : Fin m → V) :
    val G m κ ψ v = val G m κ 0 v + ∑ i, val G m 0 (Pi.single i (ψ i)) v := by
  classical
  suffices key : ∀ s : Finset (Fin m), val G m κ ψ v =
      val G m κ (fun j => if j ∈ s then 0 else ψ j) v + ∑ i ∈ s, val G m 0 (Pi.single i (ψ i)) v by
    simpa [Pi.zero_def] using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc, ih]
    refine congrArg (· + _) ?_
    rw [H.val_split_point hG hm κ (fun j => if j ∈ s then 0 else ψ j) v i, if_neg hi, add_comm]
    refine congrArg₂ (fun a b => val G m κ a v + val G m 0 b v) ?_ rfl
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

/-- A function of one cotangent class is a multiple of its power. -/
theorem val_single {G m : ℕ} (hG : G₀ ≤ G) (hm : 1 ≤ m) (i : Fin m) (z : ℂ) (v : Fin m → V) :
    val G m 0 (Pi.single i z) v = z ^ (k + 1) * val G m 0 (Pi.single i 1) v := by
  rw [← H.homogeneous G m hG hm z 0 (Pi.single i 1) v]
  refine congrArg₂ (fun a b => val G m a b v) ?_ ?_
  · funext j; simp
  · funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

/-- The part in `κ` is a multiple of `κ_{k+1}`. -/
theorem val_kappa {G m : ℕ} (hG : 2 * G₀ ≤ G) (hm : 1 ≤ m) (κ : Fin (k + 1) → ℂ)
    (v : Fin m → V) :
    val G m κ 0 v = κ (Fin.last k) * val G m (Pi.single (Fin.last k) 1) 0 v := by
  classical
  let L : (Fin (k + 1) → ℂ) →+ ℂ :=
    { toFun := fun κ => val G m κ 0 v
      map_zero' := H.val_zero (by omega) hm v
      map_add' := fun κ κ' => H.kappa_add hG hm κ κ' v }
  have hscale : ∀ (j : Fin (k + 1)) (s y : ℂ),
      L (Pi.single j (s ^ ((j : ℕ) + 1) * y)) = s ^ (k + 1) * L (Pi.single j y) := fun j s y => by
    show val G m _ 0 v = _ * val G m _ 0 v
    rw [← H.homogeneous G m (by omega) hm s (Pi.single j y) 0 v]
    refine congrArg₂ (fun a b => val G m a b v) ?_ ?_
    · funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    · funext i; simp
  show L κ = κ (Fin.last k) * L (Pi.single (Fin.last k) 1)
  conv_lhs => rw [← Finset.univ_sum_single κ, map_sum]
  rw [Finset.sum_eq_single (Fin.last k)]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (κ (Fin.last k)) (Nat.succ_pos k)
    have h1 := hscale (Fin.last k) s 1
    rw [Fin.val_last, mul_one, hs] at h1
    exact h1
  · intro j _ hj
    have h1 := hscale j 2 (κ j)
    have h2 : L (Pi.single j ((2 : ℂ) ^ ((j : ℕ) + 1) * κ j)) =
        (2 : ℂ) ^ ((j : ℕ) + 1) * L (Pi.single j (κ j)) := by
      have h3 := map_nsmul L (2 ^ ((j : ℕ) + 1)) (Pi.single j (κ j))
      rw [← Pi.single_smul, nsmul_eq_mul, nsmul_eq_mul] at h3
      exact_mod_cast h3
    have hlt : (j : ℕ) < k := Fin.val_lt_last hj
    have hne : (2 : ℂ) ^ (k + 1) - 2 ^ ((j : ℕ) + 1) ≠ 0 := fun h => by
      have h' : ((2 ^ (k + 1) : ℕ) : ℂ) = ((2 ^ ((j : ℕ) + 1) : ℕ) : ℂ) := by
        push_cast; exact sub_eq_zero.1 h
      exact absurd (Nat.pow_right_injective le_rfl (Nat.cast_injective h')) (by omega)
    refine (mul_eq_zero.1 (?_ : ((2 : ℂ) ^ (k + 1) - 2 ^ ((j : ℕ) + 1)) *
      L (Pi.single j (κ j)) = 0)).resolve_left hne
    rw [sub_mul, ← h1, h2, sub_self]
  · simp

omit H in
/-- The endomorphism read off the cotangent class of the first of two points in genus `G`. -/
def delta (f : Frame F) (val : ∀ (_G m : ℕ), (Fin (k + 1) → ℂ) → (Fin m → ℂ) →
    MultilinearMap ℂ (fun _ : Fin m => V) ℂ) (G : ℕ) : Module.End ℂ V :=
  f.coord.symm.toLinearMap ∘ₗ LinearMap.pi fun a =>
    f.theta a ^ ((G : ℤ) - 1) • (val G 2 0 (Pi.single 0 1)).toLinearMap ![0, f.basis a] 0

omit H in
/-- The coefficient of the power of the first class is the value at `δ`. -/
theorem val_two (G : ℕ) (u w : V) :
    val G 2 0 (Pi.single 0 1) ![u, w] = f.tqftValue G ![delta f val G u, w] := by
  have key := f.map_eq_sum_coord ((val G 2 0 (Pi.single 0 1)).toLinearMap ![u, 0] 1) w
  simp only [MultilinearMap.toLinearMap_apply] at key
  have hu : ∀ x : V, Function.update (![u, 0] : Fin 2 → V) 1 x = ![u, x] := fun x => by
    funext i; fin_cases i <;> simp
  simp only [hu] at key
  rw [key, f.tqftValue_two]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hu' : Function.update (![0, f.basis a] : Fin 2 → V) 0 u = ![u, f.basis a] := by
    funext i; fin_cases i <;> simp
  simp only [delta, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.pi_apply, LinearMap.smul_apply, MultilinearMap.toLinearMap_apply, hu', smul_eq_mul]
  rw [← mul_assoc (f.theta a ^ (1 - (G : ℤ))), ← zpow_add₀ (f.theta_ne_zero a)]
  simp [mul_comm]

/-- The coefficient of the first class, from the piece with that point. -/
theorem val_single_zero {G₁ G₂ m : ℕ} (h₁ : G₀ ≤ G₁) (h₂ : G₀ ≤ G₂) (v : Fin (m + 1) → V) :
    val (G₁ + G₂) (m + 1) 0 (Pi.single 0 1) v =
      f.tqftValue G₁ ![delta f val G₁ (v 0), f.handleVector G₂ fun a => v a.succ] := by
  have hsum : 1 + m = m + 1 := Nat.add_comm 1 m
  have hA : ∀ a : Fin 1, Fin.cast hsum (Fin.castAdd m a) = 0 := fun a => Fin.ext (by simp)
  have hB : ∀ a : Fin m, Fin.cast hsum (Fin.natAdd 1 a) = a.succ := fun a =>
    Fin.ext (by simp)
  have h := H.split_eq hsum (by omega) h₁ h₂ 0 0 (Pi.single 0 1) 0 v
  simp only [hA, hB, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _), neg_zero,
    snoc_zero, H.val_zero h₂ (Nat.succ_pos m), add_zero] at h
  rw [h, ← val_two (f := f)]
  refine congrArg₂ (fun a b => val G₁ 2 0 a b) ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

/-- The endomorphism does not depend on the genus. -/
theorem delta_eq {G G' : ℕ} (h : G₀ ≤ G) (h' : G₀ ≤ G') : delta f val G = delta f val G' := by
  have key : ∀ G₁ G₂, G₀ ≤ G₁ → G₀ ≤ G₂ → delta f val (G₁ + G₂) = delta f val G₁ := by
    intro G₁ G₂ h₁ h₂
    refine LinearMap.ext fun u => f.coord.injective (funext fun a => ?_)
    have h := H.val_single_zero h₁ h₂ (m := 1) ![u, f.basis a]
    rw [val_two (f := f), f.tqftValue_snoc_handleVector] at h
    simpa [Frame.tqftValue, Fin.prod_univ_two, Fin.snoc, Frame.coord_basis,
      zpow_ne_zero _ (f.theta_ne_zero a)] using h
  rw [← key G G' h h', add_comm, key G' G h' h]

/-- **The values are the first variation of an `R`-matrix.** -/
theorem exists_delta : ∃ δ : Module.End ℂ V,
    (∀ u w, F.pairing (δ u) w = (-1) ^ k * F.pairing u (δ w)) ∧
    ∀ G m, 3 * G₀ ≤ G → 1 ≤ m → ∀ (κ : Fin (k + 1) → ℂ) (ψ : Fin m → ℂ) (v : Fin m → V),
      val G m κ ψ v = ∑ i, f.tqftValue G (Function.update v i (δ (v i))) * ψ i ^ (k + 1) -
        f.tqftValue G (Fin.snoc v (δ F.unit)) * κ (Fin.last k) := by
  let δ := delta f val G₀
  have hδ : ∀ G, G₀ ≤ G → delta f val G = δ := fun G hG => H.delta_eq hG le_rfl
  refine ⟨δ, fun u w => ?_, fun G m hG hm κ ψ v => ?_⟩
  · -- the class of the node on the two sides
    let a : V → V := fun x => f.coord.symm fun p => f.theta p ^ (G₀ : ℤ) * f.coord x p
    have ha : ∀ x, f.handleVector G₀ (fun _ : Fin 1 => a x) = x := fun x => f.coord.injective <| by
      funext p
      rw [f.coord_handleVector, Fin.prod_univ_one]
      simp only [a, LinearEquiv.apply_symm_apply]
      rw [← mul_assoc, ← zpow_add₀ (f.theta_ne_zero p)]
      simp
    have h := H.split_eq (show 1 + 1 = 2 from rfl) (by norm_num) (le_refl G₀) (le_refl G₀) 0 0
      (0 : Fin 2 → ℂ) 1 ![a u, a w]
    rw [add_zero, H.val_zero (by omega) one_le_two] at h
    have hone : ∀ (x y : V) (t : ℂ),
        val G₀ (1 + 1) 0 (Fin.snoc (fun _ => 0) t) (Fin.snoc (fun _ => x) y) =
          t ^ (k + 1) * f.tqftValue G₀ ![δ y, x] := fun x y t => by
      rw [show (Fin.snoc (fun _ : Fin 1 => (0 : ℂ)) t : Fin 2 → ℂ) =
        Pi.single 1 t from funext fun i => by fin_cases i <;> simp [Fin.snoc],
        show Pi.single (1 : Fin 2) t = (Pi.single 1 t : Fin 2 → ℂ) from rfl]
      refine (H.val_single le_rfl one_le_two 1 t _).trans ?_
      rw [← H.symm G₀ 2 le_rfl one_le_two (Equiv.swap 0 1)]
      refine congrArg (t ^ (k + 1) * ·) ?_
      rw [← hδ G₀ le_rfl, ← val_two (f := f)]
      refine congrArg₂ (fun a b => val G₀ 2 0 a b) ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [Fin.snoc]
    have hz : ∀ i, (0 : Fin 2 → ℂ) i = 0 := fun i => rfl
    simp only [hz] at h
    rw [show (fun b : Fin 1 => ![a u, a w] (Fin.cast (show 1 + 1 = 2 from rfl) (Fin.castAdd 1 b))) =
        fun _ => a u from funext fun b => by fin_cases b; rfl,
      show (fun b : Fin 1 => ![a u, a w] (Fin.cast (show 1 + 1 = 2 from rfl) (Fin.natAdd 1 b))) =
        fun _ => a w from funext fun b => by fin_cases b; rfl, hone, hone, ha, ha] at h
    have hp : ∀ x y, f.tqftValue G₀ ![x, a y] = F.pairing x y := fun x y => by
      rw [f.tqftValue_two, f.pairing_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [a, LinearEquiv.apply_symm_apply]
      rw [zpow_sub₀ (f.theta_ne_zero p), zpow_one]
      field_simp [f.theta_ne_zero p]
    rw [hp, hp, one_pow, one_mul] at h
    rw [F.pairing_isSymm.eq u (δ w)]
    rcases neg_one_pow_eq_or ℂ k with hk | hk <;> rw [pow_succ, hk] at h <;> rw [hk]
    · linear_combination h
    · linear_combination -h
  rw [H.val_eq_sum (by omega) hm κ ψ v, H.val_kappa (by omega) hm κ v, sub_eq_add_neg, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · -- the cotangent class of a point
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [H.val_single (by omega) hm, mul_comm]
    refine congrArg (· * _) ?_
    obtain ⟨G', hG', rfl⟩ : ∃ G', G₀ ≤ G' ∧ G' + G₀ = G := ⟨G - G₀, by omega, by omega⟩
    rw [← H.symm (G' + G₀) (m + 1) (by omega) hm (Equiv.swap 0 i) 0 (Pi.single i 1) v,
      ← f.tqftValue_comp _ (Function.update v i (δ (v i))) (Equiv.swap 0 i)]
    rw [show (Pi.single i (1 : ℂ) ∘ Equiv.swap 0 i : Fin (m + 1) → ℂ) = Pi.single 0 1 from
      funext fun j => by
        by_cases hj : j = 0
        · subst hj; simp
        · have : Equiv.swap 0 i j ≠ i := fun h =>
            hj ((Equiv.swap 0 i).injective (h.trans (by simp)))
          simp [hj, this],
      H.val_single_zero hG' le_rfl, hδ G' hG', f.tqftValue_snoc_handleVector,
      ← f.tqftValue_comp _ (Function.update v i (δ (v i)) ∘ Equiv.swap 0 i) (finRotate (m + 1))]
    refine congrArg (f.tqftValue _) (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp
    · simp [finRotate_apply, Fin.coeSucc_eq_succ, Equiv.swap_apply_eq_iff]
  · -- the classes κ
    obtain ⟨G', hG', rfl⟩ : ∃ G', 2 * G₀ ≤ G' ∧ G' + G₀ = G := ⟨G - G₀, by omega, by omega⟩
    have hL : ∀ (u : V), val G' 1 (Pi.single (Fin.last k) 1) 0 (fun _ => u) =
        -f.tqftValue G' ![δ F.unit, u] := fun u => by
      have h := H.forget G' (by omega) 0 0 1 fun _ => u
      rw [show (Fin.snoc (0 : Fin 1 → ℂ) (1 : ℂ) : Fin 2 → ℂ) = Pi.single 1 1 from
        funext fun i => by fin_cases i <;> simp [Fin.snoc],
        H.val_kappa hG' le_rfl, ← H.symm G' 2 (by omega) one_le_two (Equiv.swap 0 1)] at h
      rw [show (Pi.single 1 (1 : ℂ) ∘ Equiv.swap 0 1 : Fin 2 → ℂ) = Pi.single 0 1 from
          funext fun i => by fin_cases i <;> simp,
        show (Fin.snoc (fun _ : Fin 1 => u) F.unit ∘ Equiv.swap 0 1 : Fin 2 → V) =
          ![F.unit, u] from funext fun i => by fin_cases i <;> simp [Fin.snoc],
        val_two (f := f), hδ G' (by omega)] at h
      simp at h
      rw [h, neg_neg]
    have h := H.split_eq (show 0 + m = m from Nat.zero_add m) hm (by omega : G₀ ≤ G') (le_refl G₀)
      (Pi.single (Fin.last k) 1) 0 (0 : Fin m → ℂ) 0 v
    simp only [Pi.zero_apply, neg_zero, snoc_zero, add_zero,
      H.val_zero le_rfl (Nat.succ_pos m)] at h
    rw [h]
    rw [show (Fin.snoc (fun a : Fin 0 => v (Fin.cast (Nat.zero_add m) (Fin.castAdd m a)))
        (f.handleVector G₀ fun a => v (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 a))) : Fin 1 → V) =
          fun _ => f.handleVector G₀ fun a => v (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 a)) from
        funext fun i => by
          rw [Fin.ext (show (i : ℕ) = (Fin.last 0 : Fin 1) by omega), Fin.snoc_last],
      hL, f.tqftValue_snoc_handleVector]
    rw [mul_neg, mul_comm]
    simp

end IsStableVariation

end StableMappingClass.Recon
