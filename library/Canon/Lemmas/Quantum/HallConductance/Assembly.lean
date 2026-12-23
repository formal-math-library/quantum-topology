/-
The Hall conductance of a torus as the average over the pairs of cuts.
-/
import Canon.Lemmas.Quantum.HallConductance.CutIndependence
import Canon.Lemmas.Quantum.HallConductance.Estimates
import Canon.Lemmas.Quantum.HallConductance.Kubo

/-!
# The Hall conductance as an average over cuts

The averaged derivative of a uniform twist is minus the average over the cuts of the near currents,
so by the Kubo formula the Hall conductance of a torus is the average over the pairs of cuts of
`i` times the expectation of the commutator of their near currents.  All pairs give nearly the same
value, so the conductance is as near an integer over `2 π` as one pair is.  On tori of bounded size
it is bounded.

* `Quantum.HallTorus.hallConductance_eq_sum_pairs`: the average.
* `Quantum.HallTorus.norm_two_pi_hallConductance_sub_le`: from one pair to the conductance.
* `Quantum.HallTorus.norm_hallConductance_le`: the bound by the linear size alone.
-/

open Finset MeasureTheory
open scoped InnerProductSpace ContDiff

namespace LatticeDynamics

/-- The expectation of the commutator of two combinations is the combination of the expectations. -/
theorem expectation_commutator_smul_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (a : ℂ) {α β : Type*} [Fintype α] [Fintype β] (X : α → E →L[ℂ] E)
    (Y : β → E →L[ℂ] E) :
    expectation ψ ((a • ∑ i, X i) * (a • ∑ j, Y j) - (a • ∑ j, Y j) * (a • ∑ i, X i)) =
      a ^ 2 * ∑ i, ∑ j, expectation ψ (X i * Y j - Y j * X i) := by
  have h1 : ∀ (A B : E →L[ℂ] E),
      expectation ψ ((a • A) * (a • B)) = a ^ 2 * expectation ψ (A * B) := by
    intro A B
    simp only [expectation, mul_apply_eq_comp, smul_apply, map_smul, inner_smul_right]
    ring
  have h2 : ∀ (A B : E →L[ℂ] E), expectation ψ (A - B) = expectation ψ A - expectation ψ B :=
    fun A B => by simp [expectation, inner_sub_right]
  simp only [h2, h1, sum_sub_distrib, mul_sub]
  congr 1 <;> congr 1
  · simp only [expectation, mul_apply_eq_comp, _root_.sum_apply, map_sum, inner_sum]
    rw [sum_comm]
  · simp only [expectation, mul_apply_eq_comp, _root_.sum_apply, map_sum, inner_sum]

/-- The averaged evolution of a negative multiple. -/
theorem smearedEvolution_neg_smul {A : Type*} [CStarAlgebra A] (W : ℝ → ℝ) (H : A) (z : ℂ) (a : A) :
    smearedEvolution W H (-(z • a)) = (-z) • smearedEvolution W H a := by
  simp only [smearedEvolution, heisenberg, ← neg_smul, mul_smul_comm, smul_mul_assoc,
    smul_comm (W _) (-z), integral_smul]

/-- A multiple of an element commuting with `x` does not change a commutator with `x`. -/
theorem commutator_add_smul_eq {A : Type*} [Ring A] [Algebra ℂ A] {a a' q x : A} {z : ℂ}
    (ha : a = a' + z • q) (hq : Commute q x) : a * x - x * a = a' * x - x * a' := by
  rw [ha, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hq.eq, add_sub_add_right_eq_sub]

/-- A weighted sum about a shifted origin. -/
theorem sum_smul_eq_shift {A : Type*} [AddCommGroup A] [Module ℂ A] {α : Type*} (s : Finset α)
    (f : α → ℂ) (q : α → A) (z : ℂ) :
    ∑ x ∈ s, f x • q x = ∑ x ∈ s, (f x - z) • q x + z • ∑ x ∈ s, q x := by
  rw [smul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [← add_smul, sub_add_cancel]

/-- A weighted sum is bounded by the number of its terms and the bounds of weights and elements. -/
theorem norm_sum_smul_le {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {α : Type*}
    (s : Finset α) {f : α → ℂ} {q : α → A} {b c : ℝ} (hb : 0 ≤ b) (hf : ∀ x ∈ s, ‖f x‖ ≤ b)
    (hq : ∀ x, ‖q x‖ ≤ c) : ‖∑ x ∈ s, f x • q x‖ ≤ s.card * (b * c) := by
  refine (norm_sum_le_of_le _ (n := fun _ => b * c) fun x hx => ?_).trans (by simp)
  rw [norm_smul]
  exact mul_le_mul (hf x hx) (hq x) (norm_nonneg _) hb

end LatticeDynamics

namespace Quantum.HallTorus

open LatticeDynamics

variable {L m : ℕ} [NeZero L] {J : ℝ} {R : ℕ} {h : Finset (Fin 2 → ZMod L) → Observable L m}
  {hh : ∀ X, IsChargeConservingTerm X (h X)}
  (hsupp : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R)
  {lift : Finset (Fin 2 → ZMod L) → (Fin 2 → ZMod L) → Fin 2 → ℤ}
  (hlift : ∀ X, h X ≠ 0 → IsShortLift X (lift X)) {W : ℝ → ℝ} (hW : Integrable W)
  {ψ : EuclideanSpace ℂ (Finset (Mode L m))}
  (hσ : hallConductance (spreadTwistedHamiltonian h) =
      Complex.I * expectation ψ
    (smearedEvolution W (∑ X, h X) (lineDeriv ℝ (spreadTwistedHamiltonian h) 0 (Pi.single 0 1)) *
        smearedEvolution W (∑ X, h X) (lineDeriv ℝ (spreadTwistedHamiltonian h) 0 (Pi.single 1 1)) -
      smearedEvolution W (∑ X, h X) (lineDeriv ℝ (spreadTwistedHamiltonian h) 0 (Pi.single 1 1)) *
        smearedEvolution W (∑ X, h X) (lineDeriv ℝ (spreadTwistedHamiltonian h) 0 (Pi.single 0 1))))

include hsupp hlift hW hσ

/-- **The Hall conductance of a torus is the average over the pairs of cuts.** -/
theorem hallConductance_eq_sum_pairs (hL : 12 * R < L) :
    hallConductance (spreadTwistedHamiltonian h) =
        ((L : ℂ) ^ 2)⁻¹ *
      ∑ p : ZMod L × ZMod L, Complex.I * (torusSystem h hh R).torusCurrentPair W ψ p := by
  set d := torusSystem h hh R
  have hH : d.hamiltonian = ∑ X, h X := hamiltonian_torusSystem h hh hsupp
  have hD : ∀ k, smearedEvolution W (∑ X, h X)
      (lineDeriv ℝ (spreadTwistedHamiltonian h) 0 (Pi.single k 1)) =
        (-(((L : ℝ)⁻¹ : ℝ) : ℂ)) • ∑ c : ZMod L, d.nearCurrent W (torusCut k c) := by
    intro k
    rw [lineDeriv_spreadTwistedHamiltonian_eq_cuts h hh hsupp hL lift hlift k, ← hH]
    refine (smearedEvolution_neg_smul W d.hamiltonian _ _).trans ?_
    rw [smearedEvolution_sum _ hW d.isSelfAdjoint_hamiltonian]
    rfl
  rw [hσ, hD, hD, expectation_commutator_smul_sum, ← Fintype.sum_prod_type', ← mul_assoc,
    mul_comm Complex.I, mul_assoc, mul_sum]
  congr 1
  push_cast
  rw [neg_sq, inv_pow]

/-- One pair of cuts nearly gives the Hall conductance. -/
theorem norm_two_pi_hallConductance_sub_le (hL : 12 * R < L)
    {ℓ : ℕ} {e Δ B ε η : ℝ} (hd : (torusSystem h hh R).IsHallEstimate W L ℓ ψ e Δ B ε η)
    (p : ZMod L × ZMod L) {n : ℂ} {δ : ℝ}
    (hn : ‖2 * Real.pi * Complex.I * (torusSystem h hh R).torusCurrentPair W ψ p - n‖ ≤ δ) :
    ‖2 * Real.pi * hallConductance (spreadTwistedHamiltonian h) - n‖ ≤
      δ + 16 * Real.pi * L * ε * B := by
  set d := torusSystem h hh R
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hcard : Fintype.card (ZMod L × ZMod L) = L * L := by rw [Fintype.card_prod, ZMod.card]
  have heq : 2 * Real.pi * hallConductance (spreadTwistedHamiltonian h) - n = ((L : ℂ) ^ 2)⁻¹ *
      ∑ q : ZMod L × ZMod L, ((2 * Real.pi * Complex.I * d.torusCurrentPair W ψ p - n) +
        2 * Real.pi * Complex.I * (d.torusCurrentPair W ψ q - d.torusCurrentPair W ψ p)) := by
    rw [hallConductance_eq_sum_pairs hsupp hlift hW hσ (hh := hh) hL]
    simp only [mul_sub, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hcard, nsmul_eq_mul,
      ← mul_sum]
    push_cast
    field_simp
    ring
  rw [heq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
    positivity)]
  refine (norm_sum_le_of_le _ (n := fun _ => δ + 16 * Real.pi * L * ε * B) fun q _ => ?_).trans
    (le_of_eq ?_)
  · refine (norm_add_le _ _).trans (add_le_add hn ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    refine (mul_le_mul_of_nonneg_left (hd.norm_torusCurrentPair_sub_le rfl q p)
      (by positivity)).trans (le_of_eq ?_)
    ring
  · rw [sum_const, card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring

omit hW hσ in
/-- A term of the derivative of the twisted Hamiltonian is bounded by the model. -/
theorem norm_lift_commutator_le (hJ : 0 ≤ J) (hh : ∀ X, IsChargeConservingTerm X (h X))
    (hJh : ∀ X, ‖h X‖ ≤ J)
    (X : Finset (Fin 2 → ZMod L)) (k : Fin 2) :
    ‖Complex.I • ((∑ x ∈ X, (((lift X x k : ℝ) / L : ℝ) : ℂ) • Fermion.charge (siteModes {x})) *
        h X - h X * ∑ x ∈ X, (((lift X x k : ℝ) / L : ℝ) : ℂ) •
          Fermion.charge (siteModes {x}))‖ ≤ 2 * J * ((L : ℝ) ^ 2 * (R * m)) := by
  by_cases hX : h X = 0
  · rw [hX]
    simp only [mul_zero, zero_mul, sub_zero, smul_zero, norm_zero]
    positivity
  rcases X.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp only [sum_empty, mul_zero, zero_mul, sub_zero, smul_zero, norm_zero]
    positivity
  set z : ℂ := (((lift X a k : ℝ) / L : ℝ) : ℂ)
  have hshift := sum_smul_eq_shift (A := Observable L m) X
    (fun x => (((lift X x k : ℝ) / L : ℝ) : ℂ)) (fun x => Fermion.charge (siteModes {x})) z
  have hQ : Commute (∑ x ∈ X, Fermion.charge (siteModes (m := m) {x})) (h X) := by
    rw [← charge_siteModes]
    exact (hh X).2.2
  have hA := norm_sum_smul_le (A := Observable L m) X (b := (R : ℝ))
    (f := fun x => (((lift X x k : ℝ) / L : ℝ) : ℂ) - z) (Nat.cast_nonneg R)
    (fun x hx => ?_) norm_charge_site_le
  · rw [commutator_add_smul_eq hshift hQ, norm_smul, Complex.norm_I, one_mul]
    refine (norm_commutator_le _ _).trans ?_
    have hc : (X.card : ℝ) ≤ (L : ℝ) ^ 2 := by
      exact_mod_cast X.card_le_univ.trans (by simp [ZMod.card])
    calc _ ≤ 2 * ((L : ℝ) ^ 2 * (R * m)) * J := by
          gcongr
          · exact hA.trans (mul_le_mul_of_nonneg_right hc (by positivity))
          · exact hJh X
      _ = _ := by ring
  · simp only [z]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (Nat.one_le_cast.2 NeZero.one_le)).trans ?_
    exact_mod_cast (hlift X hX).abs_sub_le hx ha (hsupp X hX x hx a ha) k

/-- The Hall conductance is bounded by the linear size, the range and the bounds of the model. -/
theorem norm_hallConductance_le (hψ : ‖ψ‖ = 1) (hJ : 0 ≤ J)
    (hh : ∀ X, IsChargeConservingTerm X (h X)) (hJh : ∀ X, ‖h X‖ ≤ J) {L₀ : ℕ} (hL₀ : L ≤ L₀) :
    ‖hallConductance (spreadTwistedHamiltonian h)‖ ≤
      2 * ((∫ t, |W t|) * (2 ^ L₀ ^ 2 * (2 * J * (L₀ ^ 2 * (R * m))))) ^ 2 := by
  have hHsa : IsSelfAdjoint (∑ X, h X : Observable L m) :=
    isSelfAdjoint_sum (R := Observable L m) _ fun X _ => (hh X).1
  set T : ℝ := (∫ t, |W t|) * (2 ^ L₀ ^ 2 * (2 * J * ((L₀ : ℝ) ^ 2 * (R * m))))
  have hcard : (Fintype.card (Finset (Fin 2 → ZMod L)) : ℝ) ≤ 2 ^ L₀ ^ 2 := by
    simp only [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    exact pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_left hL₀ 2)
  have hK : ∀ k, ‖smearedEvolution W (∑ X, h X)
      (lineDeriv ℝ (spreadTwistedHamiltonian h) 0 (Pi.single k 1))‖ ≤ T := by
    intro k
    refine (norm_smearedEvolution_le hW hHsa _).trans
      (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun t => abs_nonneg _))
    rw [lineDeriv_spreadTwistedHamiltonian h hh lift hlift]
    refine (norm_sum_le_of_le _ fun X _ =>
      norm_lift_commutator_le hsupp hlift hJ hh hJh X k).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    gcongr
  rw [hσ, norm_mul, Complex.norm_I, one_mul]
  refine (norm_expectation_le hψ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [hψ, mul_one]
  refine (norm_commutator_le _ _).trans ?_
  rw [sq, ← mul_assoc]
  have hT : 0 ≤ T := (norm_nonneg _).trans (hK 0)
  gcongr
  · exact hK 0
  · exact hK 1

end Quantum.HallTorus
