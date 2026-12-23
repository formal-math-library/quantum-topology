/-
The Drinfeld tensor product of current data.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.CurrentData
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LogCommutator
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ResiduePairing

/-!
# The Drinfeld tensor product of current data

For two commuting families of current data whose poles `P i`, `Q j` are disjoint, the families
`QuantumGroup.GTL.tensorXi` and `QuantumGroup.GTL.tensorX` are again current data.  Their poles lie
in `P i ∪ Q i`, they do not depend on the bounds of the poles, and the construction is
associative and commutes with shifts.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

open Yangian

variable {I : Type*} {A : Type*} [Ring A] [Algebra ℂ A] {C : CartanDatum I} {ħ : ℂ}

/-- All values of the first families commute with all values of the others. -/
structure IsCommutingData (Ξ : I → ℕ → A) (Y : Bool → I → ℕ → A) (Θ : I → ℕ → A)
    (Z : Bool → I → ℕ → A) : Prop where
  /-- The families of the Cartan currents commute. -/
  xi_xi (i j : I) (r s : ℕ) : Commute (Ξ i r) (Θ j s)
  /-- The first Cartan currents commute with the other second ones. -/
  xi_x (ε : Bool) (i j : I) (r s : ℕ) : Commute (Ξ i r) (Z ε j s)
  /-- The second Cartan currents commute with the other first ones. -/
  x_xi (ε : Bool) (i j : I) (r s : ℕ) : Commute (Y ε i r) (Θ j s)
  /-- The remaining currents commute. -/
  x_x (ε η : Bool) (i j : I) (r s : ℕ) : Commute (Y ε i r) (Z η j s)

omit [Algebra ℂ A] in
/-- Commuting is symmetric. -/
theorem IsCommutingData.symm {Ξ Θ : I → ℕ → A} {Y Z : Bool → I → ℕ → A}
    (h : IsCommutingData Ξ Y Θ Z) : IsCommutingData Θ Z Ξ Y :=
  ⟨fun i j r s => (h.xi_xi j i s r).symm, fun ε i j r s => (h.x_xi ε j i s r).symm,
    fun ε i j r s => (h.xi_x ε j i s r).symm, fun ε η i j r s => (h.x_x η ε j i s r).symm⟩

/-- The currents of the tensor product, for factors with poles in `P` and `Q`. -/
def tensorX (ħ : ℂ) (Ξ : I → ℕ → A) (Y : Bool → I → ℕ → A) (Θ : I → ℕ → A)
    (Z : Bool → I → ℕ → A) (P Q : I → Finset ℂ) (K : ℕ) (ε : Bool) (i : I) (r : ℕ) : A :=
  if ε then Y ε i r + dressed ħ (Ξ i) (Z ε i) (P i) (Q i) K (X ^ r)
  else Z ε i r + dressed ħ (Θ i) (Y ε i) (Q i) (P i) K (X ^ r)

/-- The values of the raising currents of the tensor product. -/
theorem evalSeq_tensorX_true (ħ : ℂ) (Ξ : I → ℕ → A) (Y : Bool → I → ℕ → A) (Θ : I → ℕ → A)
    (Z : Bool → I → ℕ → A) (P Q : I → Finset ℂ) (K : ℕ) (i : I) :
    evalSeq (tensorX ħ Ξ Y Θ Z P Q K true i) =
      evalSeq (Y true i) + dressed ħ (Ξ i) (Z true i) (P i) (Q i) K := by
  rw [← evalSeq_linearMap (evalSeq (Y true i) + _)]
  simp
  rfl

/-- The values of the lowering currents of the tensor product. -/
theorem evalSeq_tensorX_false (ħ : ℂ) (Ξ : I → ℕ → A) (Y : Bool → I → ℕ → A) (Θ : I → ℕ → A)
    (Z : Bool → I → ℕ → A) (P Q : I → Finset ℂ) (K : ℕ) (i : I) :
    evalSeq (tensorX ħ Ξ Y Θ Z P Q K false i) =
      evalSeq (Z false i) + dressed ħ (Θ i) (Y false i) (Q i) (P i) K := by
  rw [← evalSeq_linearMap (evalSeq (Z false i) + _)]
  simp
  rfl

/-- Linear maps on the polynomials exchanging with the shift `b`. -/
private def ExRel (b : ℂ) (x y : ℂ[X] →ₗ[ℂ] A) : Prop :=
  ∀ f g, x (X * f) * y g - x f * y (X * g) - b • (x f * y g) =
    y g * x (X * f) - y (X * g) * x f + b • (y g * x f)

private theorem exRel_evalSeq {b : ℂ} {c z : ℕ → A}
    (h : ∀ r s, c (r + 1) * z s - c r * z (s + 1) - b • (c r * z s) =
      z s * c (r + 1) - z (s + 1) * c r + b • (z s * c r)) :
    ExRel b (evalSeq c) (evalSeq z) := by
  intro f g
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [mul_add, map_add, add_mul, smul_add]
    linear_combination (norm := abel) h₁ + h₂
  | monomial n β =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [mul_add, map_add, add_mul, smul_add]
      linear_combination (norm := abel) h₁ + h₂
    | monomial m γ =>
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_succ', map_smul,
        evalSeq_X_pow, smul_mul_assoc]
      linear_combination (norm := module) (β * γ) • h n m

private theorem ExRel.symm {b : ℂ} {x y : ℂ[X] →ₗ[ℂ] A} (h : ExRel b x y) : ExRel b y x :=
  fun f g => by linear_combination (norm := abel) h g f

private theorem ExRel.add_left {b : ℂ} {x x' y : ℂ[X] →ₗ[ℂ] A} (h : ExRel b x y)
    (h' : ExRel b x' y) : ExRel b (x + x') y := fun f g => by
  simp only [LinearMap.add_apply, add_mul, mul_add, smul_add]
  linear_combination (norm := abel) h f g + h' f g

private theorem ExRel.dressed {b : ℂ} {c z : ℕ → A} {y : ℂ[X] →ₗ[ℂ] A}
    (h : ExRel b (evalSeq z) y) {P Q : Finset ℂ} {K : ℕ}
    (hc : ∀ q l g, Commute (xiJet ħ c P K q l) (y g)) :
    ExRel b (dressed ħ c z P Q K) y := fun f g => by
  simp only [dressed_apply, sum_mul, mul_sum, smul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
  have h' := congrArg (xiJet ħ c P K q l * ·) (h (f * interp Q K q l) g)
  simp only [mul_add, mul_sub, mul_smul_comm, ← mul_assoc, (hc q l _).eq] at h'
  simpa only [mul_assoc] using h'

private theorem exRel_dressed {b : ℂ} {c x z : ℕ → A} {P Q : Finset ℂ} {K : ℕ}
    (h0 : ∀ s, ħ • (c 0 * x s - x s * c 0) = (2 * b) • x s)
    (hex : ExRel b (evalSeq c) (evalSeq x)) (hxz : ∀ r s, Commute (x r) (z s))
    (hc : IsAdapted c P K) (hz : IsAdapted z Q K) (hPQ : Disjoint P Q) :
    ExRel b (evalSeq x) (dressed ħ c z P Q K) := fun f g => by
  have hw : ħ • (c 0 * evalSeq x f - evalSeq x f * c 0) = (2 * b) • evalSeq x f := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      simp only [map_add, mul_add, add_mul, smul_add, smul_sub] at h₁ h₂ ⊢
      linear_combination (norm := abel) h₁ + h₂
    | monomial n β =>
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
        mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) β • h0 n
  have hK : residuePairing c z P Q K 1 (X * g) =
      residuePairing c z P Q K X g + c 0 * evalSeq z g := by
    have h := residuePairing_X hc hz hPQ 1 g
    rw [mul_one, ← pow_zero (X : ℂ[X]), evalSeq_X_pow, pow_zero] at h
    linear_combination (norm := abel) h
  have hcz : ∀ u v, Commute (evalSeq x u) (evalSeq z v) := commute_evalSeq hxz
  have key : evalSeq x (X * f) * residuePairing c z P Q K 1 g -
      evalSeq x f * residuePairing c z P Q K X g -
        b • (evalSeq x f * residuePairing c z P Q K 1 g) =
      residuePairing c z P Q K 1 g * evalSeq x (X * f) -
        residuePairing c z P Q K X g * evalSeq x f +
        b • (residuePairing c z P Q K 1 g * evalSeq x f) := by
    simp only [residuePairing_apply, one_mul, sum_mul, mul_sum, smul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
    have h := congrArg (· * evalSeq z (g * interp Q K q l))
      (hex.symm f (dPoly P K q l))
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, (hcz _ _).eq] at h
    simpa only [mul_assoc] using h
  rw [dressed_eq hz, dressed_eq hz, hK]
  simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc,
    ← (hcz f g).eq, ← (hcz (X * f) g).eq, ← (hcz f (X * g)).eq]
  have hw' := congrArg (· * evalSeq z g) hw
  simp only [smul_mul_assoc, sub_mul, mul_assoc, (hcz f g).eq] at hw' ⊢
  linear_combination (norm := module) ħ • key + hw'

/-- Series exchanging with a linear map on the polynomials. -/
private def SeriesEx (b : ℂ) (S : ℕ → A) (x : ℂ[X] →ₗ[ℂ] A) : Prop :=
  ∀ n f, S (n + 1) * x f =
    S n * x ((X + Polynomial.C b) * f) + x f * S (n + 1) - x ((X - Polynomial.C b) * f) * S n

private theorem SeriesEx.add {b : ℂ} {S : ℕ → A} {x y : ℂ[X] →ₗ[ℂ] A} (h : SeriesEx b S x)
    (h' : SeriesEx b S y) : SeriesEx b S (x + y) := fun n f => by
  simp only [LinearMap.add_apply, add_mul, mul_add, h n f, h' n f]
  abel

private theorem SeriesEx.dressed {b : ℂ} {S : ℕ → A} {c z : ℕ → A} {P Q : Finset ℂ} {K : ℕ}
    (h : SeriesEx b S (evalSeq z)) (hc : ∀ n q l, Commute (S n) (xiJet ħ c P K q l)) :
    SeriesEx b S (dressed ħ c z P Q K) := fun n f => by
  simp only [dressed_apply, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, (hc (n + 1) q l).eq, mul_assoc, h n (f * interp Q K q l), mul_sub, mul_add,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← (hc n q l).eq, mul_assoc (S n),
    mul_assoc (X + Polynomial.C b),
    mul_assoc (X - Polynomial.C b)]
  simp only [mul_assoc]

/-- The series of `tensorXi` is the product of the series. -/
theorem unitSeries_tensorXi (c z : ℕ → A) (n : ℕ) :
    unitSeries ħ (tensorXi ħ c z) n =
      ∑ i ∈ range (n + 1), unitSeries ħ c i * unitSeries ħ z (n - i) := by
  cases n with
  | zero => simp
  | succ r =>
    rw [sum_range_succ', sum_range_succ, unitSeries_succ, tensorXi]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, Nat.sub_zero, unitSeries_zero,
      unitSeries_succ, mul_one, one_mul, smul_add, smul_sum]
    rw [sum_congr rfl fun i hi => show ħ • c i * unitSeries ħ z (r - i) =
      ħ • ħ • (c i * z (r - 1 - i)) by
        rw [mem_range] at hi
        rw [show r - i = r - 1 - i + 1 by omega, unitSeries_succ, smul_mul_assoc, mul_smul_comm]]
    abel

private theorem SeriesEx.tensorXi {b : ℂ} {c z : ℕ → A} {x : ℂ[X] →ₗ[ℂ] A}
    (h : SeriesEx b (unitSeries ħ c) x) (hz : ∀ r f, Commute (z r) (x f)) :
    SeriesEx b (unitSeries ħ (tensorXi ħ c z)) x := fun n f => by
  simp only [unitSeries_tensorXi]
  set S := unitSeries ħ c
  set T := unitSeries ħ z
  have hT : ∀ m g, Commute (T m) (x g) := fun m g => by
    cases m <;> simp [T, (hz _ g).smul_left]
  simp only [sum_mul, mul_sum]
  rw [sum_congr rfl fun i _ => show S i * T (n + 1 - i) * x f = S i * x f * T (n + 1 - i) by
    rw [mul_assoc, (hT _ f).eq, mul_assoc]]
  rw [sum_range_succ' _ (n + 1), sum_range_succ' (fun i => x f * (S i * T (n + 1 - i))) (n + 1)]
  simp only [Nat.succ_sub_succ_eq_sub, h _ f, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    mul_assoc, (hT _ _).eq, S, unitSeries_zero, one_mul]
  abel

namespace IsCurrentData

variable {Ξ Θ : I → ℕ → A} {Y Z : Bool → I → ℕ → A} {P Q : I → Finset ℂ} {K : ℕ}

/-- The exchange with the values of polynomials of a family. -/
private theorem exRel_xi (h : IsCurrentData C ħ Ξ Y) (ε : Bool) (i j : I) :
    ExRel (sgn ε * shift C ħ i j) (evalSeq (Ξ i)) (evalSeq (Y ε j)) :=
  exRel_evalSeq (h.xi_exchange ε i j)

private theorem exRel_x (h : IsCurrentData C ħ Ξ Y) (ε : Bool) (i j : I) :
    ExRel (sgn ε * shift C ħ i j) (evalSeq (Y ε i)) (evalSeq (Y ε j)) :=
  exRel_evalSeq (h.x_exchange ε i j)

private theorem weight' (h : IsCurrentData C ħ Ξ Y) (ε : Bool) (i j : I) (s : ℕ) :
    ħ • (Ξ i 0 * Y ε j s - Y ε j s * Ξ i 0) = (2 * (sgn ε * shift C ħ i j)) • Y ε j s := by
  rw [h.weight, smul_smul, shift]
  congr 1
  ring

private theorem seriesEx (h : IsCurrentData C ħ Ξ Y) (ε : Bool) (i j : I) :
    SeriesEx (sgn ε * shift C ħ i j) (unitSeries ħ (Ξ i)) (evalSeq (Y ε j)) :=
  unitSeries_mul_evalSeq (h.weight' ε i j) (h.xi_exchange ε i j)

/-- The commutator of the values of opposite currents. -/
theorem evalSeq_commutator (h : IsCurrentData C ħ Ξ Y) (i : I) (f g : ℂ[X]) :
    evalSeq (Y true i) f * evalSeq (Y false i) g - evalSeq (Y false i) g * evalSeq (Y true i) f =
      evalSeq (Ξ i) (f * g) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, add_mul, mul_add]
    linear_combination (norm := abel) h₁ + h₂
  | monomial n β =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, add_mul, mul_add]
      linear_combination (norm := abel) h₁ + h₂
    | monomial m γ =>
      rw [monomial_mul_monomial]
      simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
        mul_smul_comm, smul_mul_assoc, ← h.commutator i n m]
      module

/-- The Cartan currents have the poles of the others. -/
theorem xi_adapted (h : IsCurrentData C ħ Ξ Y) (hY : ∀ ε i, IsAdapted (Y ε i) (P i) K) (i : I) :
    IsAdapted (Ξ i) (P i) K := fun g => by
  rw [show g * polesPoly (P i) K = g * polesPoly (P i) K * 1 from (mul_one _).symm,
    ← h.evalSeq_commutator, hY true i g, zero_mul, mul_zero, sub_zero]

/-- Shifting all families gives current data. -/
theorem shiftedSeq (h : IsCurrentData C ħ Ξ Y) (t : ℂ) :
    IsCurrentData C ħ (fun i => GTL.shiftedSeq (Ξ i) t)
      (fun ε i => GTL.shiftedSeq (Y ε i) t) := by
  have key : ∀ {b : ℂ} {c z : ℕ → A}, ExRel b (evalSeq c) (evalSeq z) → ∀ r s,
      GTL.shiftedSeq c t (r + 1) * GTL.shiftedSeq z t s -
          GTL.shiftedSeq c t r * GTL.shiftedSeq z t (s + 1) -
          b • (GTL.shiftedSeq c t r * GTL.shiftedSeq z t s) =
        GTL.shiftedSeq z t s * GTL.shiftedSeq c t (r + 1) -
          GTL.shiftedSeq z t (s + 1) * GTL.shiftedSeq c t r +
          b • (GTL.shiftedSeq z t s * GTL.shiftedSeq c t r) := by
    intro b c z hb r s
    have := hb ((X + Polynomial.C t) ^ r) ((X + Polynomial.C t) ^ s)
    simp only [GTL.shiftedSeq, pow_succ', add_mul, ← smul_eq_C_mul, map_add, map_smul, mul_add,
      smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) this
  exact {
    xi_commute := fun i j r s => commute_evalSeq (h.xi_commute i j) _ _
    weight := fun ε i j s => by
      simp only [GTL.shiftedSeq, pow_zero]
      rw [← pow_zero (X : ℂ[X]), evalSeq_X_pow]
      induction ((X + Polynomial.C t) ^ s) using Polynomial.induction_on' with
      | add f g hf hg =>
        simp only [map_add, mul_add, add_mul, smul_add]
        linear_combination (norm := abel) hf + hg
      | monomial n β =>
        simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
          mul_smul_comm, smul_mul_assoc]
        linear_combination (norm := module) β • h.weight ε i j n
    xi_exchange := fun ε i j => key (h.exRel_xi ε i j)
    x_exchange := fun ε i j => key (h.exRel_x ε i j)
    commutator := fun i r s => by
      simp only [GTL.shiftedSeq]
      rw [h.evalSeq_commutator, pow_add]
    commute_of_ne := fun i j hij r s => commute_evalSeq (h.commute_of_ne i j hij) _ _ }

end IsCurrentData

variable {Ξ Θ : I → ℕ → A} {Y Z : Bool → I → ℕ → A} {P Q : I → Finset ℂ} {K : ℕ}

/-- An element commuting with the terms commutes with the values. -/
theorem commute_evalSeq_right {w : A} {z : ℕ → A} (h : ∀ r, Commute w (z r)) (f : ℂ[X]) :
    Commute w (evalSeq z f) := by
  simp only [evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum]
  exact Commute.sum_right _ _ _ fun r _ => (h r).smul_right _

private theorem commute_xiJet {c : ℕ → A} {w : A} {P : Finset ℂ} (hc : ∀ r, Commute (c r) w)
    (u : ℂ) (l : ℕ) : Commute (xiJet ħ c P K u l) w := by
  rw [xiJet]
  refine Commute.add_left ?_ ((commute_evalSeq_right (fun r => (hc r).symm) _).symm.smul_left ħ)
  split_ifs
  exacts [Commute.one_left _, Commute.zero_left _]

private theorem commute_dressed {c z : ℕ → A} {w : A} {P Q : Finset ℂ}
    (hc : ∀ r, Commute (c r) w) (hz : ∀ r, Commute (z r) w) (f : ℂ[X]) :
    Commute (dressed ħ c z P Q K f) w := by
  rw [dressed_apply]
  exact Commute.sum_left _ _ _ fun q _ => Commute.sum_left _ _ _ fun l _ =>
    (commute_xiJet hc q l).mul_left (commute_evalSeq_right (fun r => (hz r).symm) _).symm

section Relations

variable (h₁ : IsCurrentData C ħ Ξ Y) (h₂ : IsCurrentData C ħ Θ Z)
  (hcomm : IsCommutingData Ξ Y Θ Z) (hY : ∀ ε i, IsAdapted (Y ε i) (P i) K)
  (hZ : ∀ ε i, IsAdapted (Z ε i) (Q i) K) (hPQ : ∀ i j, Disjoint (P i) (Q j))

include h₁ h₂ hcomm

private theorem seriesEx_tensor (ε : Bool) (i j : I) :
    SeriesEx (sgn ε * shift C ħ i j) (unitSeries ħ (tensorXi ħ (Ξ i) (Θ i)))
      (evalSeq (tensorX ħ Ξ Y Θ Z P Q K ε j)) := by
  cases ε
  · rw [evalSeq_tensorX_false]
    refine SeriesEx.add ?_ (SeriesEx.dressed ?_ fun n q l => ?_)
    · rw [tensorXi_comm (hcomm.xi_xi i i)]
      exact (h₂.seriesEx false i j).tensorXi fun r =>
        commute_evalSeq_right (hcomm.xi_x false i j r)
    · exact (h₁.seriesEx false i j).tensorXi fun r _ =>
        commute_evalSeq_right (fun s => (hcomm.x_xi false j i s r).symm) _
    · refine ((commute_xiJet (fun r => ?_) q l)).symm
      cases n with
      | zero => simp
      | succ m =>
        rw [unitSeries_succ, tensorXi]
        refine Commute.smul_right (((hcomm.xi_xi i j _ r).symm.add_right
          (h₂.xi_commute j i r m)).add_right (Commute.smul_right (Commute.sum_right _ _ _
            fun p _ => (hcomm.xi_xi i j p r).symm.mul_right (h₂.xi_commute j i r _)) ħ)) ħ
  · rw [evalSeq_tensorX_true]
    refine SeriesEx.add ?_ (SeriesEx.dressed ?_ fun n q l => ?_)
    · exact (h₁.seriesEx true i j).tensorXi fun r _ =>
        commute_evalSeq_right (fun s => (hcomm.x_xi true j i s r).symm) _
    · rw [tensorXi_comm (hcomm.xi_xi i i)]
      exact (h₂.seriesEx true i j).tensorXi fun r _ =>
        commute_evalSeq_right (fun s => (hcomm.xi_x true i j r s)) _
    · refine ((commute_xiJet (fun r => ?_) q l)).symm
      cases n with
      | zero => simp
      | succ m =>
        rw [unitSeries_succ, tensorXi]
        refine Commute.smul_right (((h₁.xi_commute j i r m).add_right
          (hcomm.xi_xi j i r _)).add_right (Commute.smul_right (Commute.sum_right _ _ _
            fun p _ => (h₁.xi_commute j i r p).mul_right (hcomm.xi_xi j i r _)) ħ)) ħ

include hY hZ hPQ

private theorem exRel_tensor (ε : Bool) (i j : I) :
    ExRel (sgn ε * shift C ħ i j) (evalSeq (tensorX ħ Ξ Y Θ Z P Q K ε i))
      (evalSeq (tensorX ħ Ξ Y Θ Z P Q K ε j)) := by
  have cross : ∀ {Φ Ψ : I → ℕ → A} {U V : Bool → I → ℕ → A} {M N : I → Finset ℂ},
      IsCurrentData C ħ Φ U → IsCommutingData Φ U Ψ V → (∀ ε i, IsAdapted (U ε i) (M i) K) →
      (∀ ε i, IsAdapted (V ε i) (N i) K) → (∀ i j, Disjoint (M i) (N j)) → ∀ i j,
      ExRel (sgn ε * shift C ħ i j) (evalSeq (U ε i)) (dressed ħ (Φ j) (V ε j) (M j) (N j) K) := by
    intro Φ Ψ U V M N hU hc hM hN hMN i j
    rw [shift_comm]
    exact exRel_dressed (hU.weight' ε j i) (hU.exRel_xi ε j i) (hc.x_x ε ε i j)
      (hU.xi_adapted hM j) (hN ε j) (hMN j j)
  have hself : ∀ {Φ Ψ : I → ℕ → A} {U V : Bool → I → ℕ → A} {M N : I → Finset ℂ},
      IsCurrentData C ħ Φ U → IsCurrentData C ħ Ψ V → IsCommutingData Φ U Ψ V →
      (∀ ε i, IsAdapted (U ε i) (M i) K) →
      (∀ ε i, IsAdapted (V ε i) (N i) K) → (∀ i j, Disjoint (M i) (N j)) →
      ExRel (sgn ε * shift C ħ i j)
        (evalSeq (U ε i) + dressed ħ (Φ i) (V ε i) (M i) (N i) K)
        (evalSeq (U ε j) + dressed ħ (Φ j) (V ε j) (M j) (N j) K) := by
    intro Φ Ψ U V M N hU hV hc hM hN hMN
    refine ExRel.add_left (ExRel.symm (ExRel.add_left (hU.exRel_x ε i j).symm
      (cross hU hc hM hN hMN i j).symm)) (ExRel.symm (ExRel.add_left ?_ ?_))
    · rw [shift_comm]
      exact cross hU hc hM hN hMN j i
    · refine (ExRel.dressed (ExRel.symm (ExRel.dressed (hV.exRel_x ε i j) fun q l g => ?_))
        fun q l g => (commute_dressed (fun r => ?_) (fun r => ?_) g).symm)
      · exact commute_xiJet (fun r =>
        commute_evalSeq_right (fun s => (hc.xi_x ε i j r s)) _) q l
      · exact (commute_xiJet (fun s => hU.xi_commute j i s r) q l).symm
      · exact (commute_xiJet (fun s => hc.xi_x ε j i s r) q l).symm
  cases ε
  · rw [evalSeq_tensorX_false, evalSeq_tensorX_false]
    exact hself h₂ h₁ hcomm.symm hZ hY fun i j => (hPQ j i).symm
  · rw [evalSeq_tensorX_true, evalSeq_tensorX_true]
    exact hself h₁ h₂ hcomm hY hZ hPQ

/-- The added terms of opposite currents commute. -/
private theorem dressed_commute_dressed (i j : I) (g f : ℂ[X]) :
    dressed ħ (Θ j) (Y false j) (Q j) (P j) K g * dressed ħ (Ξ i) (Z true i) (P i) (Q i) K f =
      dressed ħ (Ξ i) (Z true i) (P i) (Q i) K f *
        dressed ħ (Θ j) (Y false j) (Q j) (P j) K g := by
  set B := dressed ħ (Ξ i) (Z true i) (P i) (Q i) K with hB
  set B' := dressed ħ (Θ j) (Y false j) (Q j) (P j) K with hB'
  set z := evalSeq (Z true i)
  set y := evalSeq (Y false j)
  set b := shift C ħ i j
  have h_i : ExRel b z B' := by
    have := exRel_dressed (h₂.weight' true j i) (h₂.exRel_xi true j i)
      (fun r s => (hcomm.x_x false true j i s r).symm) (h₂.xi_adapted hZ j) (hY false j)
      (hPQ j j).symm
    simpa only [sgn, if_true, one_mul, shift_comm j i] using this
  have h_ii : ExRel (-b) y B := by
    have := exRel_dressed (h₁.weight' false i j) (h₁.exRel_xi false i j)
      (hcomm.x_x false true j i) (h₁.xi_adapted hY i) (hZ true i) (hPQ i i)
    simpa [sgn] using this
  set c := fun k : ℂ × ℕ => xiJet ħ (Ξ i) (P i) K k.1 k.2
  set d := fun m : ℂ × ℕ => xiJet ħ (Θ j) (Q j) K m.1 m.2
  set e := fun k : ℂ × ℕ => interp (Q i) K k.1 k.2
  set e' := fun m : ℂ × ℕ => interp (P j) K m.1 m.2
  have hcd : ∀ k m, Commute (c k) (d m) := fun k m =>
    commute_xiJet (fun r => (commute_xiJet (fun s => (hcomm.xi_xi i j r s).symm) m.1 m.2).symm)
      k.1 k.2
  have hcz : ∀ k u, Commute (c k) (z u) := fun k u => commute_xiJet (fun r =>
        commute_evalSeq_right (fun s => (hcomm.xi_x true i i r s)) _) k.1 k.2
  have hdy : ∀ m u, Commute (d m) (y u) := fun m u => commute_xiJet (fun r =>
        commute_evalSeq_right (fun s => (hcomm.x_xi false j j s r).symm) _) m.1 m.2
  have hyz : ∀ u v, Commute (y u) (z v) := commute_evalSeq (hcomm.x_x false true j i)
  have eB : ∀ u, B u = ∑ k ∈ Q i ×ˢ range K, c k * z (u * e k) := fun u => by
    rw [hB, dressed_apply, sum_product]
  have eB' : ∀ u, B' u = ∑ m ∈ P j ×ˢ range K, d m * y (u * e' m) := fun u => by
    rw [hB', dressed_apply, sum_product]
  have W₁ : ∀ g f, ∑ m ∈ P j ×ˢ range K, d m * (B f * y (g * e' m)) =
      ∑ k ∈ Q i ×ˢ range K, c k * (B' g * z (f * e k)) := fun g f => by
    simp only [eB, eB', sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
    rw [mul_assoc (c k), mul_assoc (d m), (hyz _ _).eq, ← mul_assoc, ← mul_assoc (c k),
      (hcd k m).eq]
  have W₂ : ∀ g f, ∑ k ∈ Q i ×ˢ range K, z (f * e k) * B' g * c k =
      ∑ m ∈ P j ×ˢ range K, y (g * e' m) * B f * d m := fun g f => by
    simp only [eB, eB', sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_
    rw [(hdy m (g * e' m)).eq, (hcz k (f * e k)).eq]
    simp only [← mul_assoc]
    rw [← (hyz _ _).eq]
    simp only [mul_assoc]
    rw [(hcd k m).eq]
  have r_i : ∀ g f, B' (X * g) * z f - B' g * z (X * f) - b • (B' g * z f) =
      z f * B' (X * g) - z (X * f) * B' g + b • (z f * B' g) := fun g f => h_i.symm g f
  have r_ii : ∀ g f, y (X * g) * B f - y g * B (X * f) + b • (y g * B f) =
      B f * y (X * g) - B (X * f) * y g - b • (B f * y g) := fun g f => by
    linear_combination (norm := module) h_ii g f
  have left_B : ∀ g f, B' g * B f = ∑ m ∈ P j ×ˢ range K, d m * (y (g * e' m) * B f) :=
    fun g f => by simp only [eB', sum_mul, mul_assoc]
  have right_B : ∀ g f, B' g * B f = ∑ k ∈ Q i ×ˢ range K, B' g * z (f * e k) * c k :=
    fun g f => by simp only [eB, mul_sum, mul_assoc, (hcz _ _).eq]
  have left_B' : ∀ g f, B f * B' g = ∑ k ∈ Q i ×ˢ range K, c k * (z (f * e k) * B' g) :=
    fun g f => by simp only [eB, sum_mul, mul_assoc]
  have right_B' : ∀ g f, B f * B' g = ∑ m ∈ P j ×ˢ range K, B f * y (g * e' m) * d m :=
    fun g f => by simp only [eB', mul_sum, mul_assoc, (hdy _ _).eq]
  have h_plus : ∀ g f, B' (X * g) * B f - B' g * B (X * f) + b • (B' g * B f) =
      B f * B' (X * g) - B (X * f) * B' g + b • (B f * B' g) := fun g f => by
    calc _ = ∑ m ∈ P j ×ˢ range K, d m * (y (X * (g * e' m)) * B f -
          y (g * e' m) * B (X * f) + b • (y (g * e' m) * B f)) := by
            simp only [left_B, mul_sub, mul_add, mul_smul_comm, sum_sub_distrib, sum_add_distrib,
              smul_sum, mul_assoc X]
      _ = ∑ k ∈ Q i ×ˢ range K, c k * (B' (X * g) * z (f * e k) -
          B' g * z (X * (f * e k)) - b • (B' g * z (f * e k))) := by
            simp only [r_ii]
            simp only [mul_sub, mul_smul_comm, sum_sub_distrib, ← smul_sum, ← mul_assoc X, W₁]
      _ = _ := by
            simp only [r_i, left_B', mul_sub, mul_add, mul_smul_comm, sum_sub_distrib,
              sum_add_distrib, smul_sum, mul_assoc X]
  have h_minus : ∀ g f, B' (X * g) * B f - B' g * B (X * f) - b • (B' g * B f) =
      B f * B' (X * g) - B (X * f) * B' g - b • (B f * B' g) := fun g f => by
    calc _ = ∑ k ∈ Q i ×ˢ range K, (B' (X * g) * z (f * e k) -
          B' g * z (X * (f * e k)) - b • (B' g * z (f * e k))) * c k := by
            simp only [right_B, sub_mul, smul_mul_assoc, sum_sub_distrib, smul_sum, mul_assoc X]
      _ = ∑ m ∈ P j ×ˢ range K, (y (X * (g * e' m)) * B f -
          y (g * e' m) * B (X * f) + b • (y (g * e' m) * B f)) * d m := by
            simp only [r_i]
            simp only [sub_mul, add_mul, smul_mul_assoc, sum_sub_distrib, sum_add_distrib,
              ← smul_sum, ← mul_assoc X, W₂]
      _ = _ := by
            simp only [r_ii, right_B', sub_mul, smul_mul_assoc, sum_sub_distrib, smul_sum,
              mul_assoc X]
  have h0 := eq_zero_of_balanced (K := K) (hPQ j i)
    ((LinearMap.mul ℂ A).compl₁₂ B' B - ((LinearMap.mul ℂ A).compl₁₂ B B').flip)
    (fun h u => by simp [hB', dressed_polesPoly (hY false j)])
    (fun u h => by simp [hB, dressed_polesPoly (hZ true i)])
    fun g f => by
      simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply']
      linear_combination (norm := module) (-(1 / 2 : ℂ)) • (h_plus g f + h_minus g f)
  have := LinearMap.congr_fun (LinearMap.congr_fun h0 g) f
  simpa [sub_eq_zero] using this

private theorem tensor_commutator (i j : I) (f g : ℂ[X]) :
    evalSeq (tensorX ħ Ξ Y Θ Z P Q K true i) f * evalSeq (tensorX ħ Ξ Y Θ Z P Q K false j) g -
      evalSeq (tensorX ħ Ξ Y Θ Z P Q K false j) g * evalSeq (tensorX ħ Ξ Y Θ Z P Q K true i) f =
    (evalSeq (Y true i) f * dressed ħ (Θ j) (Y false j) (Q j) (P j) K g -
      dressed ħ (Θ j) (Y false j) (Q j) (P j) K g * evalSeq (Y true i) f) +
    (dressed ħ (Ξ i) (Z true i) (P i) (Q i) K f * evalSeq (Z false j) g -
      evalSeq (Z false j) g * dressed ħ (Ξ i) (Z true i) (P i) (Q i) K f) := by
  rw [evalSeq_tensorX_true, evalSeq_tensorX_false]
  simp only [LinearMap.add_apply, add_mul, mul_add,
    dressed_commute_dressed h₁ h₂ hcomm hY hZ hPQ i j g f,
    (commute_evalSeq (hcomm.x_x true false i j) f g).eq]
  abel

/-- **The Drinfeld tensor product of current data is current data.** -/
theorem isCurrentData_tensor (hħ : ħ ≠ 0) :
    IsCurrentData C ħ (fun i => tensorXi ħ (Ξ i) (Θ i)) (tensorX ħ Ξ Y Θ Z P Q K) := by
  set W := tensorX ħ Ξ Y Θ Z P Q K
  have hS := seriesEx_tensor (P := P) (Q := Q) (K := K) h₁ h₂ hcomm
  refine {
    xi_commute := fun i j r s => ?_
    weight := fun ε i j s => ?_
    xi_exchange := fun ε i j r s => ?_
    x_exchange := fun ε i j r s => ?_
    commutator := fun i r s => ?_
    commute_of_ne := fun i j hij r s => ?_ }
  · have h : ∀ p q, Commute (Ξ i p * Θ i q) (Ξ j r) := fun p q =>
      (h₁.xi_commute i j p r).mul_left (hcomm.xi_xi j i r q).symm
    have hΞ : ∀ r', Commute (tensorXi ħ (Ξ i) (Θ i) r) (Ξ j r') ∧
        Commute (tensorXi ħ (Ξ i) (Θ i) r) (Θ j r') := fun r' =>
      ⟨((h₁.xi_commute i j r r').add_left (hcomm.xi_xi j i r' r).symm).add_left
          ((Commute.sum_left _ _ _ fun p _ => (h₁.xi_commute i j p r').mul_left
            (hcomm.xi_xi j i r' _).symm).smul_left ħ),
        ((hcomm.xi_xi i j r r').add_left (h₂.xi_commute i j r r')).add_left
          ((Commute.sum_left _ _ _ fun p _ => (hcomm.xi_xi i j p r').mul_left
            (h₂.xi_commute i j _ r')).smul_left ħ)⟩
    show Commute _ (Ξ j s + Θ j s + ħ • ∑ p ∈ range s, Ξ j p * Θ j (s - 1 - p))
    exact ((hΞ s).1.add_right (hΞ s).2).add_right
      ((Commute.sum_right _ _ _ fun p _ => (hΞ p).1.mul_right (hΞ _).2).smul_right ħ)
  · have h := hS ε i j 0 (X ^ s)
    simp only [unitSeries_zero, unitSeries_succ, one_mul, mul_one, add_mul, sub_mul, map_add,
      map_sub, ← smul_eq_C_mul, map_smul, ← pow_succ', evalSeq_X_pow, smul_mul_assoc,
      mul_smul_comm] at h
    have h2 : ħ • (tensorXi ħ (Ξ i) (Θ i) 0 * W ε j s - W ε j s * tensorXi ħ (Ξ i) (Θ i) 0) =
        ħ • ((sgn ε * C.pairing i j) • W ε j s) := by
      rw [shift] at h
      linear_combination (norm := module) h
    exact smul_right_injective A hħ h2
  · have h := hS ε i j (r + 1) (X ^ s)
    simp only [unitSeries_succ, add_mul, sub_mul, map_add, map_sub, ← smul_eq_C_mul, map_smul,
      ← pow_succ', evalSeq_X_pow, smul_mul_assoc, mul_smul_comm, mul_add] at h
    refine smul_right_injective A hħ ?_
    simp only
    linear_combination (norm := module) h
  · have h := exRel_tensor h₁ h₂ hcomm hY hZ hPQ ε i j (X ^ r) (X ^ s)
    simpa only [← pow_succ', evalSeq_X_pow] using h
  · have h := tensor_commutator h₁ h₂ hcomm hY hZ hPQ i i (X ^ r) (X ^ s)
    rw [evalSeq_X_pow, evalSeq_X_pow] at h
    rw [h, ← evalSeq_X_pow (tensorXi ħ (Ξ i) (Θ i)) (r + s), pow_add,
      evalSeq_tensorXi (h₁.xi_adapted hY i) (h₂.xi_adapted hZ i) (hPQ i i) (hcomm.xi_xi i i),
      add_comm]
    have hc : ∀ q l u, Commute (xiJet ħ (Ξ i) (P i) K q l) (evalSeq (Z false i) u) :=
      fun q l u => commute_xiJet (fun p =>
        commute_evalSeq_right (fun p' => (hcomm.xi_x false i i p p')) _) q l
    have hd : ∀ q l u, Commute (xiJet ħ (Θ i) (Q i) K q l) (evalSeq (Y true i) u) :=
      fun q l u => commute_xiJet (fun p =>
        commute_evalSeq_right (fun p' => (hcomm.x_xi true i i p' p).symm) _) q l
    simp only [dressed_apply, mul_sum, sum_mul, ← sum_sub_distrib, mul_assoc (X ^ r : ℂ[X])]
    congr 1
    · refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
      rw [mul_left_comm (X ^ r) (X ^ s), mul_comm (X ^ s : ℂ[X]), ← h₂.evalSeq_commutator,
        mul_sub, mul_assoc, ← mul_assoc (evalSeq (Z false i) _), ← (hc q l _).eq, mul_assoc]
    · refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
      rw [← h₁.evalSeq_commutator, mul_sub, ← mul_assoc, ← (hd q l _).eq, mul_assoc,
        mul_assoc]
  · have h := tensor_commutator h₁ h₂ hcomm hY hZ hPQ i j (X ^ r) (X ^ s)
    rw [evalSeq_X_pow, evalSeq_X_pow] at h
    refine sub_eq_zero.1 (h.trans ?_)
    have hA : Commute (evalSeq (Y true i) (X ^ r))
        (dressed ħ (Θ j) (Y false j) (Q j) (P j) K (X ^ s)) :=
      (commute_dressed (fun p => by
        rw [evalSeq_X_pow]; exact (hcomm.x_xi true i j r p).symm) (fun p => by
        rw [evalSeq_X_pow]; exact (h₁.commute_of_ne i j hij r p).symm) _).symm
    have hB : Commute (dressed ħ (Ξ i) (Z true i) (P i) (Q i) K (X ^ r))
        (evalSeq (Z false j) (X ^ s)) :=
      commute_dressed (fun p => by
        rw [evalSeq_X_pow]; exact hcomm.xi_x false i j p s) (fun p => by
        rw [evalSeq_X_pow]; exact h₂.commute_of_ne i j hij p s) _
    rw [hA.eq, hB.eq, sub_self, sub_self, add_zero]

omit h₁ h₂ hcomm hPQ in
/-- The tensor product has the poles of its factors. -/
theorem isAdapted_tensorX (ε : Bool) (i : I) :
    IsAdapted (tensorX ħ Ξ Y Θ Z P Q K ε i) (P i ∪ Q i) K := fun h => by
  have hP : ∀ {c : ℕ → A}, IsAdapted c (P i) K → evalSeq c (h * polesPoly (P i ∪ Q i) K) = 0 :=
    fun hc => hc.mono subset_union_left le_rfl h
  have hQ : ∀ {c : ℕ → A}, IsAdapted c (Q i) K → evalSeq c (h * polesPoly (P i ∪ Q i) K) = 0 :=
    fun hc => hc.mono subset_union_right le_rfl h
  cases ε
  · obtain ⟨a, ha⟩ : polesPoly (P i) K ∣ polesPoly (P i ∪ Q i) K :=
      prod_dvd_prod_of_subset _ _ _ subset_union_left
    rw [evalSeq_tensorX_false, LinearMap.add_apply, hQ (hZ false i), ha,
      mul_comm (polesPoly (P i) K), ← mul_assoc, dressed_polesPoly (hY false i), add_zero]
  · obtain ⟨a, ha⟩ : polesPoly (Q i) K ∣ polesPoly (P i ∪ Q i) K :=
      prod_dvd_prod_of_subset _ _ _ subset_union_right
    rw [evalSeq_tensorX_true, LinearMap.add_apply, hP (hY true i), ha,
      mul_comm (polesPoly (Q i) K), ← mul_assoc, dressed_polesPoly (hZ true i), add_zero]

end Relations

end QuantumGroup.GTL

end
