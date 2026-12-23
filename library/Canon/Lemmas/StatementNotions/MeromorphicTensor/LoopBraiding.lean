/-
The flip composed with the R-matrix of two loop modules is a map of modules.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.DrinfeldFormula
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopExchange
import Canon.Lemmas.StatementNotions.MeromorphicTensor.RotatedCurrents

/-!
# The braiding of two loop modules

The commutative R-matrix of two finite-dimensional modules `V`, `W` of type `1` over the quantum
loop algebra exchanges the currents of the factors with their contour terms.  So the flip composed
with it is a map of modules `V ⊗_ζ W → (W ⊗_{ζ⁻¹} V)(ζ)` for generic `ζ`.

## Main results

* `StatementNotions.MeromorphicTensor.eventually_exchange_dressedMode`
* `StatementNotions.MeromorphicTensor.eventually_comm_commutativeRMatrix`
-/

noncomputable section

open Filter Topology Finset Polynomial
open scoped TensorProduct ModuleCat

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.GTL

/-- For a generic parameter `g(a z)` has an inverse modulo a denominator of the current. -/
theorem eventually_exists_isPoleInverse {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]
    (hc : ∀ v : V, cHalf C q 1 • v = v) {j : I} (hv : (qPow C q j : ℂ) ^ 4 ≠ 1) (s ε : ℤˣ)
    {g : ℂ[X]} (hg : g ≠ 0) :
    ∀ᶠ ζ in codiscrete ℂ, ∃ u, IsPoleInverse C q V s j g (ζ ^ (ε : ℤ)) u := by
  obtain ⟨g', hg', hgen⟩ := exists_isGeneratingPoly_x hc hv s 1
  obtain ⟨P, K, hP, hpoles⟩ := exists_isAdapted (c := xModeOp C q V s j)
    ⟨g', fun h => hg' (by simp [h]), Eq.mp (congrArg (LinearRecurrence.IsGeneratingPoly g')
      (funext fun n => by simp [xModeOp])) (hgen 0)⟩
  have h0 : (0 : ℂ) ∉ P := fun h => (finite_poles_xModeOp hc hv s).2 (hpoles ▸ mem_coe.2 h)
  filter_upwards [((g.roots.toFinset.finite_toSet.image2 (fun r p => (r / p) ^ (ε : ℤ))
    P.finite_toSet).compl_mem_codiscrete)] with ζ hζ
  have hG : ∀ p ∈ P, (g.comp (Polynomial.C (ζ ^ (ε : ℤ)) * X)).eval p ≠ 0 := fun p hp h => by
    refine hζ ⟨ζ ^ (ε : ℤ) * p, by simpa [hg] using h, p, hp, ?_⟩
    beta_reduce
    rw [mul_div_cancel_right₀ _ fun h => h0 (h ▸ hp), ← zpow_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, zpow_one]
  obtain ⟨u, b, hu⟩ : IsCoprime (g.comp (Polynomial.C (ζ ^ (ε : ℤ)) * X)) (polesPoly P K) := by
    refine IsCoprime.prod_right fun p hp => IsCoprime.pow_right (IsCoprime.symm ?_)
    rw [(irreducible_X_sub_C p).coprime_iff_not_dvd, dvd_iff_isRoot]
    exact hG p hp
  exact ⟨u, P, K, b, hP, hpoles, hG, hu⟩

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- The modes of a current vanish on the multiples of its denominator. -/
theorem IsPoleInverse.exists_denominator {s : ℤˣ} {j : I} {g u : ℂ[X]} {a : ℂ}
    (h : IsPoleInverse C q V s j g a u) : ∃ d b : ℂ[X],
      u * g.comp (Polynomial.C a * X) + b * d = 1 ∧
        ∀ f, Algebra.lsmul ℂ ℂ V (evalSeq (fun r : ℕ => x C q s j r) (f * d)) = 0 := by
  obtain ⟨P, K, b, hP, -, -, hu⟩ := h
  exact ⟨polesPoly P K, b, hu, fun f => (lsmul_evalSeq _ _).trans (hP f)⟩

variable (C q) in
/-- The operator exchanges the modes `k ≥ 0` of the currents of each factor with their contour terms
in `V ⊗_ζ W` and `W ⊗_{ζ⁻¹} V`, and it commutes with the `k_i` of the factors. -/
def ExchangesCurrents (ζ : ℂ) (r : Module.End ℂ (V ⊗[ℂ] W)) : Prop :=
  (∀ (σ s : ℤˣ) (j : I), Commute r (factorAct C q V W σ (k C q s j))) ∧
  ∃ g, IsCurrentDenominator C q V g ∧ IsCurrentDenominator C q W g ∧ ∀ (s : ℤˣ) (j : I),
    (∃ u, IsPoleInverse C q V s j g ζ u ∧ ∀ k : ℕ, exchangeDefect s r
      (factorAct C q V W 1 (x C q s j k), dressedMode C q V W 1 s j g u ζ k) = 0) ∧
    ∃ u, IsPoleInverse C q W s j g ζ⁻¹ u ∧ ∀ k : ℕ, exchangeDefect (-s) r
      (factorAct C q V W (-1) (x C q s j k), dressedMode C q V W (-1) s j g u ζ⁻¹ k) = 0

section Exchange

variable [Fintype I] [DecidableEq I] {ħ : ℂ} {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
  {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The R-matrix and all polynomials in the modes of a current**, times a denominator of the
Cartan current. -/
theorem eventually_exchange_eval (hR : IsCommutativeRMatrix C q ħ l c R) (s ε : ℤˣ) (j : I)
    {g : ℂ[X]} (hgV : IsCurrentDenominator C q V g) (hgW : IsCurrentDenominator C q W g) :
    ∀ᶠ ζ in codiscrete ℂ, ∀ f : ℂ[X], exchangeDefect (s * ε) (R ζ)
      (factorAct C q V W ε (evalSeq (fun r : ℕ => x C q s j r)
          (f * g.comp (Polynomial.C (ζ ^ (ε : ℤ)) * X))),
        ∑ n ∈ range (g.natDegree + 1), (ζ ^ (ε : ℤ)) ^ n •
          (factorAct C q V W (-ε) (cartanNum C q 1 j g n) *
            factorAct C q V W ε (evalSeq (fun r : ℕ => x C q s j r) (X ^ n * f)))) = 0 := by
  set ev : ℂ[X] →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
    (factorAct C q V W ε).toLinearMap ∘ₗ evalSeq (fun r : ℕ => x C q s j r) with hev
  set N : ℕ → Module.End ℂ (V ⊗[ℂ] W) := fun n => factorAct C q V W (-ε) (cartanNum C q 1 j g n)
  set L : ℂ → (Fin (g.natDegree + 1) → Module.End ℂ (V ⊗[ℂ] W)) →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
    fun ζ => exchangeDefect (s * ε) (R ζ) ∘ₗ ∑ n : Fin (g.natDegree + 1),
      (ζ ^ (ε : ℤ)) ^ (n : ℕ) • (LinearMap.prod (g.coeff n • LinearMap.id)
        (LinearMap.mulLeft ℂ (N n))) ∘ₗ LinearMap.proj n with hL
  have hLw : ∀ ζ (w : ℕ → Module.End ℂ (V ⊗[ℂ] W)), L ζ (fun n => w n) =
      exchangeDefect (s * ε) (R ζ) (∑ n ∈ range (g.natDegree + 1),
        (ζ ^ (ε : ℤ)) ^ n • g.coeff n • w n,
          ∑ n ∈ range (g.natDegree + 1), (ζ ^ (ε : ℤ)) ^ n • (N n * w n)) := fun ζ w => by
    rw [hL, LinearMap.comp_apply, LinearMap.sum_apply, sum_range, sum_range]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  have h : ∀ f : ℂ[X], ∀ᶠ ζ in codiscrete ℂ, L ζ (fun n => ev (X ^ (n : ℕ) * f)) = 0 := fun f => by
    induction f using Polynomial.induction_on' with
    | add f f' hf hf' =>
      filter_upwards [hf, hf'] with ζ h h'
      simp only [mul_add, map_add]
      exact (map_add (L ζ) _ _).trans (by rw [h, h', add_zero])
    | monomial k a =>
      filter_upwards [eventually_exchange_mode hR s ε j hgV hgW k] with ζ h
      have e : (fun n : Fin (g.natDegree + 1) => ev (X ^ (n : ℕ) * monomial k a)) =
          a • fun n : Fin (g.natDegree + 1) =>
            factorAct C q V W ε (x C q s j (k + (n : ℕ))) := funext fun n => by
        rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, ← smul_eq_C_mul, map_smul,
          Pi.smul_apply, hev, LinearMap.comp_apply, evalSeq_X_pow, add_comm (n : ℕ), Nat.cast_add]
        rfl
      rw [e, map_smul, hLw ζ fun n => factorAct C q V W ε (x C q s j (k + n))]
      simp only [N, ← (commute_factorAct ε _ _).eq, h, smul_zero]
  filter_upwards [eventually_forall_apply_eq_zero h] with ζ hζ f
  have e1 : ev (f * g.comp (Polynomial.C (ζ ^ (ε : ℤ)) * X)) =
      ∑ n ∈ range (g.natDegree + 1), (ζ ^ (ε : ℤ)) ^ n • g.coeff n • ev (X ^ n * f) := by
    rw [Polynomial.comp, eval₂_eq_sum_range, mul_sum, map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [smul_smul, ← map_smul, smul_eq_C_mul]
    congr 1
    simp only [map_mul, map_pow]
    ring
  have := hζ f
  rw [hLw ζ fun n => ev (X ^ n * f), ← e1] at this
  exact this

/-- **The R-matrix exchanges a current of one factor and its contour term.** -/
theorem eventually_exchange_dressedMode (hR : IsCommutativeRMatrix C q ħ l c R) (s ε : ℤˣ) (j : I)
    {g : ℂ[X]} (hgV : IsCurrentDenominator C q V g) (hgW : IsCurrentDenominator C q W g) :
    ∀ᶠ ζ in codiscrete ℂ, ∀ u d b : ℂ[X],
      u * g.comp (Polynomial.C (ζ ^ (ε : ℤ)) * X) + b * d = 1 →
      (∀ f, factorAct C q V W ε (evalSeq (fun r : ℕ => x C q s j r) (f * d)) = 0) → ∀ k : ℕ,
        exchangeDefect (s * ε) (R ζ) (factorAct C q V W ε (x C q s j k),
          dressedMode C q V W ε s j g u (ζ ^ (ε : ℤ)) k) = 0 := by
  filter_upwards [eventually_exchange_eval hR s ε j hgV hgW] with ζ hζ u d b hu hd k
  have h1 := hζ (X ^ k * u)
  have e1 : X ^ k * u * g.comp (Polynomial.C (ζ ^ (ε : ℤ)) * X) = X ^ k - X ^ k * b * d := by
    linear_combination X ^ k * hu
  rw [e1, map_sub, map_sub, hd, sub_zero, evalSeq_X_pow] at h1
  simpa only [dressedMode, pow_add, mul_assoc, mul_left_comm (X ^ k)] using h1

/-- **The commutative R-matrix exchanges the currents**, for generic `ζ`. -/
theorem eventually_exchangesCurrents (hR : IsCommutativeRMatrix C q ħ l c R) :
    ∀ᶠ ζ in codiscrete ℂ, ExchangesCurrents C q ζ (R ζ) := by
  obtain ⟨hV, hW⟩ := hR.isTypeOne
  have hv := qPow_pow_four_ne_one (C := C) hR.norm_ne_one
  obtain ⟨gV, hgV⟩ := exists_isCurrentDenominator hV.1 hv
  obtain ⟨gW, hgW⟩ := exists_isCurrentDenominator hW.1 hv
  have h0 : (gV * gW).coeff 0 ≠ 0 := by
    rw [mul_coeff_zero]
    exact mul_ne_zero hgV.1 hgW.1
  replace hgV := hgV.of_dvd (dvd_mul_right gV gW) h0
  replace hgW := hgW.of_dvd (dvd_mul_left gW gV) h0
  set g := gV * gW
  have hg : g ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  filter_upwards [eventually_all.2 fun σ => eventually_all.2 fun s => eventually_all.2 fun j =>
      eventually_commute_factorAct hR σ (k_mem_cartanPart s j),
    eventually_all.2 fun s => eventually_all.2 fun j =>
      eventually_exchange_dressedMode hR s 1 j hgV hgW,
    eventually_all.2 fun s => eventually_all.2 fun j =>
      eventually_exchange_dressedMode hR s (-1) j hgV hgW,
    eventually_all.2 fun s => eventually_all.2 fun j =>
      eventually_exists_isPoleInverse hV.1 (hv j) s 1 hg,
    eventually_all.2 fun s => eventually_all.2 fun j =>
      eventually_exists_isPoleInverse hW.1 (hv j) s (-1) hg] with ζ h1 h2 h3 h4 h5
  refine ⟨h1, g, hgV, hgW, fun s j => ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h4 s j
    obtain ⟨d, b, h, hd⟩ := hu.exists_denominator
    have := h2 s j u d b h fun f => TensorProduct.ext' fun v w => by
      rw [factorAct_one_tmul, show _ • v = 0 from LinearMap.congr_fun (hd f) v,
        TensorProduct.zero_tmul, LinearMap.zero_apply]
    exact ⟨u, by simpa using hu, by simpa using this⟩
  · obtain ⟨u, hu⟩ := h5 s j
    obtain ⟨d, b, h, hd⟩ := hu.exists_denominator
    have := h3 s j u d b h fun f => TensorProduct.ext' fun v w => by
      rw [factorAct_neg_one_tmul, show _ • w = 0 from LinearMap.congr_fun (hd f) w,
        TensorProduct.tmul_zero, LinearMap.zero_apply]
    exact ⟨u, by simpa using hu, by simpa using this⟩

end Exchange

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [Module (QuantumAffine C q) T]
  [IsScalarTower ℂ (QuantumAffine C q) T] {T' : Type*} [AddCommGroup T'] [Module ℂ T']
  [Module (QuantumAffine C q) T'] [IsScalarTower ℂ (QuantumAffine C q) T'] {ζ : ℂˣ}
  {t : V ⊗[ℂ] W ≃ₗ[ℂ] T} {t' : W ⊗[ℂ] V ≃ₗ[ℂ] T'} {r : Module.End ℂ (V ⊗[ℂ] W)}

/-- The flip composed with such an operator rotates the modes `k ≥ 0` of the currents. -/
theorem ExchangesCurrents.comm_apply_x_natCast (hr : ExchangesCurrents C q (ζ : ℂ) r)
    (hV : ∀ v : V, cHalf C q 1 • v = v) (hW : ∀ w : W, cHalf C q 1 • w = w)
    (ht : IsDrinfeldTensor C q ζ t) (ht' : IsDrinfeldTensor C q ζ⁻¹ t') (s : ℤˣ) (j : I)
    (hv : (qPow C q j : ℂ) ^ 4 ≠ 1) (k : ℕ) (w : V ⊗[ℂ] W) :
    t' (TensorProduct.comm ℂ V W (r (t.symm (x C q s j k • t w)))) =
      (ζ : ℂ) ^ k • x C q s j k • t' (TensorProduct.comm ℂ V W (r w)) := by
  obtain ⟨-, g, hgV, hgW, h⟩ := hr
  obtain ⟨⟨u, hu, hr⟩, u', hu', hr'⟩ := h s j
  replace hr := hr k
  replace hr' := hr' k
  have hζ : ((ζ⁻¹ : ℂˣ) : ℂ) = (ζ : ℂ)⁻¹ := Units.val_inv_eq_inv_val ζ
  have hk : (ζ : ℂ) ^ k * ((ζ : ℂ)⁻¹) ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ζ.ne_zero, one_pow]
  refine t'.symm.injective ?_
  rw [t'.symm_apply_apply, map_smul t'.symm ((ζ : ℂ) ^ k)]
  have hg := hgV.isGeneratingPoly_phiOp hV hv
  have hg' := hgW.isGeneratingPoly_phiOp hW hv
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [symm_xPlus_smul ht j hg hu', symm_xPlus_smul ht' j hg' (by rwa [hζ, inv_inv])]
    rw [exchangeDefect_one_eq_zero_iff] at hr
    rw [exchangeDefect_neg_one_eq_zero_iff] at hr'
    have h := LinearMap.congr_fun hr w
    have h' := LinearMap.congr_fun hr' w
    simp only [Module.End.mul_apply] at h h'
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, h, h', comm_factorAct,
      comm_dressedMode, neg_neg, smul_add, smul_smul, hζ, inv_inv, hk, one_smul]
    exact add_comm _ _
  · rw [symm_xMinus_smul ht j hg' hu, symm_xMinus_smul ht' j hg (by rwa [hζ])]
    rw [exchangeDefect_neg_one_eq_zero_iff] at hr
    rw [neg_neg, exchangeDefect_one_eq_zero_iff] at hr'
    have h := LinearMap.congr_fun hr w
    have h' := LinearMap.congr_fun hr' w
    simp only [Module.End.mul_apply] at h h'
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, h, h', comm_factorAct,
      comm_dressedMode, neg_neg, smul_add, smul_smul, hζ, hk, one_smul]
    exact add_comm _ _

/-- The `k_i` on a deformed Drinfeld tensor product. -/
theorem symm_k_smul (ht : IsDrinfeldTensor C q ζ t) (s : ℤˣ) (j : I) (w : V ⊗[ℂ] W) :
    t.symm (k C q s j • t w) =
      factorAct C q V W 1 (k C q s j) (factorAct C q V W (-1) (k C q s j) w) := by
  rw [t.symm_apply_eq]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul v w => simpa [phiOp, phi_zero] using ht.phi_apply s j 0 v w

/-- **The flip composed with such an operator rotates all currents.** -/
theorem ExchangesCurrents.comm_apply_smul (hr : ExchangesCurrents C q (ζ : ℂ) r)
    (ht : IsDrinfeldTensor C q ζ t) (ht' : IsDrinfeldTensor C q ζ⁻¹ t') (s : ℤˣ) (j : I)
    (hv : (qPow C q j : ℂ) ^ 4 ≠ 1) (w : V ⊗[ℂ] W) :
    (∀ n : ℤ, t' (TensorProduct.comm ℂ V W (r (t.symm (x C q s j n • t w)))) =
      (ζ : ℂ) ^ n • x C q s j n • t' (TensorProduct.comm ℂ V W (r w))) ∧
    ∀ n : ℕ, t' (TensorProduct.comm ℂ V W (r (t.symm (phi C q s j ((s : ℤ) * n) • t w)))) =
      (ζ : ℂ) ^ ((s : ℤ) * n) • phi C q s j ((s : ℤ) * n) •
        t' (TensorProduct.comm ℂ V W (r w)) := by
  obtain ⟨_, _⟩ := ht.finiteDimensional
  have := Module.Finite.equiv t
  have := Module.Finite.equiv t'
  obtain ⟨hV, hW⟩ := ht.cHalf_smul_factors
  set f : T →ₗ[ℂ] T' := t'.toLinearMap ∘ₗ (TensorProduct.comm ℂ V W).toLinearMap ∘ₗ r ∘ₗ
    t.symm.toLinearMap
  have hx : ∀ (s : ℤˣ) (k : ℤ) v, f (x C q s j k • v) = (ζ : ℂ) ^ k • x C q s j k • f v :=
    fun s k v => map_x_smul_of_natCast ht.cHalf_smul ht'.cHalf_smul hv ζ.ne_zero s v
      (fun k => by
        have := hr.comm_apply_x_natCast hV hW ht ht' s j hv k (t.symm v)
        simpa [f] using this) k
  have hk : ∀ (s : ℤˣ) v, f (k C q s j • v) = k C q s j • f v := fun s v => by
    obtain ⟨w, rfl⟩ := t.surjective v
    refine t'.symm.injective ?_
    have h1 := LinearMap.congr_fun (hr.1 1 s j).eq (factorAct C q V W (-1) (k C q s j) w)
    have h2 := LinearMap.congr_fun (hr.1 (-1) s j).eq w
    simp only [Module.End.mul_apply] at h1 h2
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      symm_k_smul ht, symm_k_smul ht', h1, h2, comm_factorAct, neg_neg]
    exact LinearMap.congr_fun
      (commute_factorAct (V := W) (W := V) (-1) (k C q s j) (k C q s j)).eq _
  refine ⟨fun n => ?_, fun n => ?_⟩
  · simpa [f] using hx s n (t w)
  · simpa [f] using map_phi_smul_of_x ht.cHalf_smul ht'.cHalf_smul hv hx hk s n (t w)

/-- **The flip composed with the commutative R-matrix is a map of modules**
`V ⊗_ζ W → (W ⊗_{ζ⁻¹} V)(ζ)` for generic `ζ = exp (2πis)`, the last module being rotated by `ζ`. -/
theorem eventually_comm_commutativeRMatrix [Fintype I] [DecidableEq I] {ħ : ℂ} {l : ℕ}
    {c : I → I → LaurentPolynomial ℤ} {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsCommutativeRMatrix C q ħ l c R) :
    ∀ᶠ s in codiscrete ℂ, ∀ (T T' : ModuleCat.{0} (QuantumAffine C q)) (t : V ⊗[ℂ] W ≃ₗ[ℂ] T)
      (t' : W ⊗[ℂ] V ≃ₗ[ℂ] T'),
      IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s)) t →
      IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s))⁻¹ t' →
      ∀ (b : ℤˣ) (i : I) (w : V ⊗[ℂ] W),
        (∀ n : ℤ, t' (TensorProduct.comm ℂ V W (R (cycExp s) (t.symm (x C q b i n • t w)))) =
          cycExp s ^ n • x C q b i n • t' (TensorProduct.comm ℂ V W (R (cycExp s) w))) ∧
        ∀ n : ℕ, t' (TensorProduct.comm ℂ V W
            (R (cycExp s) (t.symm (phi C q b i ((b : ℤ) * n) • t w)))) =
          cycExp s ^ ((b : ℤ) * n) • phi C q b i ((b : ℤ) * n) •
            t' (TensorProduct.comm ℂ V W (R (cycExp s) w)) := by
  obtain ⟨_, _⟩ := hR.finiteDimensional
  filter_upwards [tendsto_cycExp_codiscrete.eventually (eventually_exchangesCurrents hR)]
    with s hs T T' t t' ht ht' b i w
  exact ExchangesCurrents.comm_apply_smul (ζ := Units.mk0 (cycExp s) (cycExp_ne_zero s)) hs ht ht'
    b i (qPow_pow_four_ne_one hR.norm_ne_one i) w

end StatementNotions.MeromorphicTensor
