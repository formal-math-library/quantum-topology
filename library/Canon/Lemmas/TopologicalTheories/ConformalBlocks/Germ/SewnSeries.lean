/-
Sums of the series of forms sewn along a lift.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnCoefficients
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Iso
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Convergence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MotionCurves
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Sums along a lift

The series of the labels at the node assemble into the sewn form.  The convolution of a series of
forms with the operators and scalars of a series of motions grows at most geometrically with it,
and sums to the value of the sum at the operator of the sums.  Series with geometric bounds on
their terms and derivatives are differentiated term by term.

## Main results

* `FarTopology.ConformalBlocks.isSewnForm_of_hasSum`: the sewn form.
* `FarTopology.ConformalBlocks.exists_norm_connectionSeries_le`,
  `FarTopology.ConformalBlocks.hasSum_connectionSeries`: the convolution.
* `FarTopology.ConformalBlocks.hasDerivAt_tsum_parameter`: differentiation in a parameter.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT ModularFunctor Filter

namespace FarTopology.ConformalBlocks

section Series

/-- A series of functions with bounded terms and derivatives is differentiated term by term. -/
theorem hasDerivAt_tsum_parameter {f f' : ℕ → ℝ → ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hf : ∀ D, ∀ s ∈ J, HasDerivAt (f D) (f' D s) s) {C C' T : ℝ} {z : ℂ}
    (hfb : ∀ D, ∀ s ∈ J, ‖f D s‖ ≤ C * T ^ D) (hfb' : ∀ D, ∀ s ∈ J, ‖f' D s‖ ≤ C' * T ^ D)
    (hT : 0 ≤ T) (hz : ‖z‖ * T < 1) {s₀ : ℝ} (hs : s₀ ∈ J) :
    HasDerivAt (fun s => ∑' D, f D s * z ^ D) (∑' D, f' D s₀ * z ^ D) s₀ := by
  have hgeo : ∀ B : ℝ, Summable fun D : ℕ => B * (‖z‖ * T) ^ D := fun B =>
    (summable_geometric_of_lt_one (by positivity) hz).mul_left B
  have hle : ∀ {B : ℝ} {a : ℂ} {D : ℕ}, ‖a‖ ≤ B * T ^ D → ‖a * z ^ D‖ ≤ B * (‖z‖ * T) ^ D :=
    fun {B a D} h => by
      rw [norm_mul, norm_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
  exact hasDerivAt_tsum_of_isPreconnected (hgeo C') hJ hJc
    (fun D s h => (hf D s h).mul_const (z ^ D)) (fun D s h => hle (hfb' D s h)) hs
    ((hgeo C).of_norm_bounded fun D => hle (hfb D s₀ hs)) hs

/-- Sums at a point convolve. -/
theorem hasSum_convolution {a b : ℕ → ℂ} {z A B : ℂ} (hA : HasSum (fun k => a k * z ^ k) A)
    (hB : HasSum (fun k => b k * z ^ k) B) :
    HasSum (fun D => (∑ k ∈ Finset.range (D + 1), a k * b (D - k)) * z ^ D) (A * B) := by
  have h := hasSum_mul_series (A := PowerSeries.mk a) (B := PowerSeries.mk b)
    (hA.congr_fun fun k => by rw [PowerSeries.coeff_mk]) (hB.congr_fun fun k => by
      rw [PowerSeries.coeff_mk])
  refine h.congr_fun fun D => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

/-- The convolution of geometrically bounded sequences is geometrically bounded. -/
theorem norm_convolution_le {a b : ℕ → ℂ} {A B T : ℝ} (hT : 0 ≤ T) (ha : ∀ k, ‖a k‖ ≤ A * T ^ k)
    (hb : ∀ k, ‖b k‖ ≤ B * T ^ k) (D : ℕ) :
    ‖∑ k ∈ Finset.range (D + 1), a k * b (D - k)‖ ≤ A * B * (2 * T) ^ D := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (ha 0)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0)
  refine (norm_sum_le_of_le _ (n := fun _ => A * B * T ^ D) fun k hk => ?_).trans ?_
  · rw [norm_mul]
    refine (mul_le_mul (ha k) (hb (D - k)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← pow_add,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    exact_mod_cast Nat.lt_two_pow_self

end Series

section Connection

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {l : S.points → Weight N K} {m : ℕ}

/-- The operator of a motion is linear in the series. -/
theorem motionOperator_smul_add (a b : ℂ) (ℓ ℓ' : PointIndex S m → LaurentSeries ℂ)
    (v : StateSpace hN l m) :
    motionOperator hN l (fun i => a • ℓ i + b • ℓ' i) v =
      a • motionOperator hN l ℓ v + b • motionOperator hN l ℓ' v := by
  obtain ⟨w, M, hw⟩ := exists_motionOperator_eq_sum (hN := hN) (l := l) v
  obtain ⟨n, hn⟩ := Finite.exists_le fun i =>
    max (-(ℓ i).order) (-(ℓ' i).order)
  have h0 : ∀ i, ∀ k < -n, (ℓ i).coeff k = 0 ∧ (ℓ' i).coeff k = 0 := fun i k hk =>
    ⟨HahnSeries.coeff_eq_zero_of_lt_order (by have := (max_le_iff.1 (hn i)).1; omega),
      HahnSeries.coeff_eq_zero_of_lt_order (by have := (max_le_iff.1 (hn i)).2; omega)⟩
  rw [hw (-n) M le_rfl _ fun i k hk => by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul, (h0 i k hk).1,
        (h0 i k hk).2, smul_zero, smul_zero, add_zero],
    hw (-n) M le_rfl ℓ fun i k hk => (h0 i k hk).1, hw (-n) M le_rfl ℓ' fun i k hk => (h0 i k hk).2]
  simp only [Finset.smul_sum, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_smul,
    mul_smul, Finset.sum_add_distrib]

/-- **The convolution of a series of forms with a series of motions** grows at most
geometrically, uniformly over any set of such series. -/
theorem exists_norm_connectionSeries_le {X : Type*}
    {L : X → ℕ → PointIndex S m → LaurentSeries ℂ} {s : X → ℕ → ℂ} {n : ℕ} {M R : ℝ} (hR : 0 ≤ R)
    (hL : ∀ x k i, ∀ j < -(n : ℤ), (L x k i).coeff j = 0)
    (hLb : ∀ x k i (j : ℤ), ‖(L x k i).coeff j‖ ≤ M * R ^ (k + j.natAbs))
    (hs : ∀ x k, ‖s x k‖ ≤ M * R ^ k) {F : X → ℕ → Module.Dual ℂ (StateSpace hN l m)}
    (hF : ∀ v, ∃ C, ∀ x D, ‖F x D v‖ ≤ C * R ^ D) (w : StateSpace hN l m) :
    ∃ C, ∀ x D, ‖∑ k ∈ Finset.range (D + 1),
      (F x (D - k) (motionOperator hN l (L x k) w) + s x k * F x (D - k) w)‖ ≤
        C * (2 * R) ^ D := by
  obtain ⟨e, b, he⟩ := exists_motionOperator_eq_sum (hN := hN) (l := l) w
  choose C hC using hF
  refine ⟨∑ i, ∑ j ∈ Finset.Icc (-(n : ℤ)) b, M * R ^ j.natAbs * C (e i j) + M * C w,
    fun x D => ?_⟩
  have hexp : ∀ k, F x (D - k) (motionOperator hN l (L x k) w) =
      ∑ i, ∑ j ∈ Finset.Icc (-(n : ℤ)) b, (L x k i).coeff j * F x (D - k) (e i j) := fun k => by
    simp only [he _ b le_rfl _ (hL x k), map_sum, map_smul, smul_eq_mul]
  simp only [hexp, Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_mul, Finset.sum_mul]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun i _ => ?_)
    (norm_convolution_le hR (hs x) (hC w x) D)
  rw [Finset.sum_comm, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  exact norm_convolution_le hR (fun k => (hLb x k i j).trans_eq (by rw [pow_add]; ring))
    (hC (e i j) x) D

/-- **The sum of the convolution** is the value of the sum at the operator of the sums. -/
theorem hasSum_connectionSeries {L : ℕ → PointIndex S m → LaurentSeries ℂ} {s : ℕ → ℂ} {n : ℕ}
    {z : ℂ} (hL : ∀ k i, ∀ j < -(n : ℤ), (L k i).coeff j = 0)
    (hLs : ∀ i j, Summable fun k => z ^ k * (L k i).coeff j) {σ : ℂ}
    (hs : HasSum (fun k => s k * z ^ k) σ) {F : ℕ → Module.Dual ℂ (StateSpace hN l m)}
    {Φ : Module.Dual ℂ (StateSpace hN l m)} (hF : ∀ v, HasSum (fun D => F D v * z ^ D) (Φ v))
    (w : StateSpace hN l m) :
    HasSum (fun D => (∑ k ∈ Finset.range (D + 1),
        (F (D - k) (motionOperator hN l (L k) w) + s k * F (D - k) w)) * z ^ D)
      (Φ (motionOperator hN l (liftSum L n z) w + σ • w)) := by
  obtain ⟨e, b, he⟩ := exists_motionOperator_eq_sum (hN := hN) (l := l) w
  have hval : Φ (motionOperator hN l (liftSum L n z) w + σ • w) =
      (∑ i, ∑ j ∈ Finset.Icc (-(n : ℤ)) b, (liftSum L n z i).coeff j * Φ (e i j)) + σ * Φ w := by
    rw [he _ b le_rfl _ fun i j hj => by rw [coeff_liftSum, if_pos hj]]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  have hterm : ∀ i, ∀ j ∈ Finset.Icc (-(n : ℤ)) b,
      HasSum (fun D => (∑ k ∈ Finset.range (D + 1), (L k i).coeff j * F (D - k) (e i j)) * z ^ D)
        ((liftSum L n z i).coeff j * Φ (e i j)) := fun i j hj => by
    refine hasSum_convolution (a := fun k => (L k i).coeff j) (b := fun D => F D (e i j)) ?_ (hF _)
    rw [coeff_liftSum, if_neg (not_lt.2 (Finset.mem_Icc.1 hj).1)]
    exact (hLs i j).hasSum.congr_fun fun k => mul_comm _ _
  rw [hval]
  refine ((hasSum_sum fun i _ => hasSum_sum (hterm i)).add
    (hasSum_convolution hs (hF w))).congr_fun fun D => ?_
  rw [Finset.sum_add_distrib, add_mul]
  refine congrArg (· + _) ?_
  simp only [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) Finset.sum_comm
  simp only [he _ b le_rfl _ (hL k), map_sum, map_smul, smul_eq_mul]

end Connection

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The coefficient at a tensor is the form at one tensor. -/
theorem exists_sewnCoeff_eq_apply (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (d : ℤ)
    (w : StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m) :
    ∃ v, ∀ Ψ, sewnCoeff G γ l μ d Ψ w = Ψ v :=
  ⟨_, fun _ => rfl⟩

/-- **The sewn form from the series of the labels.** -/
theorem isSewnForm_of_hasSum [Fintype (LevelLabel hN K)] (G : S.Glueing p q g S')
    (γ : SewingFamily hN K) (h : ℂ → ℂ) {t : ℝ} (ht : 0 < t)
    {l : S'.points → LevelLabel hN K} {c : PointedCurve S m} (Ψ : NodeVacua G l c)
    {Φ : LevelLabel hN K → Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m)}
    (hΦ : ∀ μ w, HasSum (fun D : ℕ => sewnCoeff G γ l μ D (Ψ μ).1 w * (t : ℂ) ^ D) (Φ μ w)) :
    IsSewnForm G γ h t l c Ψ
      (h t • ∑ μ, ((t ^ conformalWeight μ.weight : ℝ) : ℂ) • Φ μ) := by
  classical
  intro u' u hu hk
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  set f : LevelLabel hN K × ℕ → ℂ := fun i => sewingCoefficient h i.1.weight t i.2 *
    (Ψ i.1).1 (sewingTensor G γ l i.1 i.2 (u i.1))
  have h1 : ∀ μ, HasSum (fun i => if i.1 = μ then f i else 0)
      (h t * (((t ^ conformalWeight μ.weight : ℝ) : ℂ) * Φ μ (PiTensorProduct.tprod ℂ u'))) :=
    fun μ => by
    refine ((Prod.mk_right_injective μ).hasSum_iff (f := fun i => if i.1 = μ then f i else 0)
      fun i hi => if_neg fun e => hi ⟨i.2, Prod.ext e.symm rfl⟩).1 ?_
    refine (((hΦ μ _).mul_left _).mul_left _).congr_fun fun D => ?_
    simp only [Function.comp_apply, if_pos, f, sewingCoefficient]
    refine Eq.trans ?_ (congrArg (fun a => h t * (((t ^ conformalWeight μ.weight : ℝ) : ℂ) *
      (a * (t : ℂ) ^ D))) (sewnCoeff_tprod _ _ (hu μ) (hk μ))).symm
    rw [Real.rpow_add_natCast ht.ne']
    push_cast
    rw [mul_assoc, mul_assoc]
    exact congrArg _ (congrArg _ (mul_comm _ _))
  refine (hasSum_sum fun μ _ => h1 μ).congr_fun fun i => ?_
  rw [Finset.sum_ite_eq Finset.univ i.1 fun _ => f i, if_pos (Finset.mem_univ _)]

end FarTopology.ConformalBlocks

end
