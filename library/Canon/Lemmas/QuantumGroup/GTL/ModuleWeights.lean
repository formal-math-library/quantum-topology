/-
Weights and highest l-weight vectors of the loop algebra on a module.
-/
import Canon.Lemmas.QuantumGroup.GTL.HighestWeight
import Canon.Lemmas.QuantumGroup.GTL.Module
import Canon.Lemmas.QuantumGroup.GTL.Spectrum
import Canon.Lemmas.QuantumGroup.GTL.Weights
import Canon.QuantumGroup.QuantumAffineModule

/-!
# Weights and the highest l-weight

A vector of weight `μ` for the Yangian has weight `μ` for the loop algebra, the joint weight
spaces span, and a highest weight vector with Drinfeld polynomials `D i` is a highest l-weight
vector, with the roots `exp (2πia)` for the roots `a` of `D i`.
-/

noncomputable section

open Filter Topology Finset Polynomial
open scoped Real Matrix.Norms.Operator ModuleCat

namespace QuantumGroup.GTL

open Yangian

/-- The series of a polynomial sums to its value. -/
theorem hasSum_coe_polynomial (A : ℂ[X]) (w : ℂ) :
    HasSum (fun n => w ^ n * PowerSeries.coeff n (A : PowerSeries ℂ)) (A.eval w) := by
  have h : HasSum (fun n : ℕ => w ^ n * if n = 0 then (1 : ℂ) else 0) 1 := by
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rw [if_pos rfl, pow_zero, one_mul]
    · simp only [hn, if_false, mul_zero]
  have h2 := hasSum_mul_polynomial h A
  rwa [one_mul, show PowerSeries.mk (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) = 1 from
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_one], one_mul] at h2

/-- The value of a reversed polynomial at `t⁻¹`. -/
theorem eval_inv_reverse_mul_pow (A : ℂ[X]) {t : ℂ} (ht : t ≠ 0) :
    A.reverse.eval t⁻¹ * t ^ A.natDegree = A.eval t := by
  have := invertibleOfNonzero ht
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) t A
  rw [invOf_eq_inv] at e
  exact e

/-- **The rational function of a Drinfeld polynomial**, off any bound for the poles. -/
theorem one_add_value_mul_eval {ħ d : ℂ} {γ : ℕ → ℂ} {D : ℂ[X]}
    (hD : IsDrinfeldPolynomial ħ d γ D) {P : Finset ℂ} {K : ℕ} (hγ : IsAdapted γ P K) {t : ℂ}
    (ht : t ∉ P) :
    (1 + ħ * RationalSeries.value γ t) * D.eval t = D.eval (t + d * ħ) := by
  obtain ⟨-, he⟩ := hD
  set a : ℕ → ℂ := fun n => if n = 0 then 1 else ħ * γ (n - 1)
  set f : ℂ → ℂ := fun u => (1 + ħ * evalSeq γ (resolvent P K u)) * D.eval u -
    D.eval (u + d * ħ)
  have hf : AnalyticOnNhd ℂ f (P : Set ℂ)ᶜ := by
    intro u hu
    have h1 : AnalyticAt ℂ (fun u => evalSeq γ (resolvent P K u)) u := by
      simp only [evalSeq_resolvent]
      refine Finset.analyticAt_fun_sum _ fun p hp => Finset.analyticAt_fun_sum _ fun l _ => ?_
      exact (((analyticAt_id.sub analyticAt_const).pow _).inv
        (pow_ne_zero _ (sub_ne_zero.2 fun (e : u = p) => hu (e ▸ mem_coe.2 hp)))).smul
          analyticAt_const
    exact ((analyticAt_const.add (analyticAt_const.mul h1)).mul
      (D.differentiable.analyticAt u)).sub
        ((D.differentiable.analyticAt (u + d * ħ)).comp_of_eq
          (f := fun z => z + d * ħ) (analyticAt_id.add analyticAt_const) rfl)
  set R := ∑ p ∈ P, ‖p‖ with hR
  have hbig : ∀ u : ℂ, R < ‖u‖ → f u = 0 := by
    intro u hu
    have hu0 : u ≠ 0 := norm_pos_iff.1 ((sum_nonneg fun p _ => norm_nonneg p).trans_lt hu)
    have h1 := hγ.hasSum_expansion hu0 fun p hp => lt_of_le_of_lt
      (single_le_sum (f := fun p : ℂ => ‖p‖) (fun p _ => norm_nonneg _) hp) hu
    have hs : HasSum (fun n => u⁻¹ ^ n * a n) (1 + ħ * evalSeq γ (resolvent P K u)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [sum_range_one, pow_zero, one_mul, a, if_true, add_sub_cancel_left]
      refine (h1.mul_left ħ).congr_fun fun n => ?_
      simp [smul_eq_mul]
      ring
    have h2 := hasSum_mul_polynomial hs D.reverse
    rw [he] at h2
    have h3 := congrArg (· * u ^ D.natDegree) (h2.unique (hasSum_coe_polynomial _ _))
    simp only [mul_assoc, eval_inv_reverse_mul_pow D hu0] at h3
    rw [show D.natDegree = (D.comp (X + C (d * ħ))).natDegree by
      rw [natDegree_comp, natDegree_X_add_C, mul_one], eval_inv_reverse_mul_pow _ hu0] at h3
    simp only [f, h3, eval_comp, eval_add, eval_X, eval_C, sub_self]
  have hU : IsPreconnected ((P : Set ℂ)ᶜ) :=
    (P.finite_toSet.countable.isConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hz : ‖((R + 1 : ℝ) : ℂ)‖ = R + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz0 : ((R + 1 : ℝ) : ℂ) ∈ (P : Set ℂ)ᶜ := fun hmem => by
    have := single_le_sum (f := fun p : ℂ => ‖p‖) (fun p _ => norm_nonneg _) (mem_coe.1 hmem)
    rw [hz] at this
    linarith
  have hev : f =ᶠ[𝓝 ((R + 1 : ℝ) : ℂ)] 0 := by
    filter_upwards [(continuous_norm.tendsto _).eventually_const_lt (show R < ‖((R + 1 : ℝ) : ℂ)‖
      by rw [hz]; linarith)] with u hu
    exact hbig u hu
  have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz0 hev (show t ∈ (P : Set ℂ)ᶜ from
    fun h => ht h)
  rw [hγ.value_eq ht]
  exact sub_eq_zero.1 this

universe u v

section

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A]

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {π' : A →ₐ[ℂ] Module.End ℂ V}

/-- The constant loop Cartan elements on an eigenvector of `ξ_{i,0}`. -/
theorem apply_loopPsi_zero (ρ : Yangian C ħ →ₐ[ℂ] A) (P : I → Finset ℂ) (K : ℕ) (s : Bool) (i : I) {μ : ℂ} {w : V}
    (hw : π' (xiSeq ρ i 0) w = μ • w) (L : V →ₗ[ℂ] ℂ) :
    L (π' (loopPsi ρ P K s i 0 : A) w) = Complex.exp (sgn s * (π * Complex.I) * ħ * μ) * L w := by
  have e : (loopPsi ρ P K s i 0 : A) =
      NormedSpace.exp ((sgn s * (π * Complex.I)) • ħ • xiSeq ρ i 0) := by
    rw [loopPsi, if_pos rfl]
    let := NormedAlgebra.restrictScalars ℚ ℂ (cartan ρ)
    let := NormedAlgebra.restrictScalars ℚ ℂ A
    exact NormedSpace.map_exp (cartan ρ).val continuous_subtype_val _
  have := FiniteDimensional.complete ℂ A
  rw [e]
  refine apply_exp_of_eigen _ ?_ L
  simp only [map_smul, LinearMap.smul_apply, hw, smul_smul, mul_assoc]

end

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {S : I → Set ℂ} {c : Bool → I → ℂ}

variable (C ħ) in
omit [FiniteDimensional ℂ V] in
/-- A vector of a weight space of the Yangian. -/
theorem mem_weightSpace_iff {μ : I → ℤ} {v : V} :
    v ∈ Yangian.weightSpace C ħ V (fun i => (μ i : ℂ)) ↔
      ∀ i, xiOp C ħ V i 0 v = ((C.d i : ℂ) * μ i) • v := by
  simp [Yangian.weightSpace, sub_eq_zero]

variable (C ħ V) in
/-- **The weight spaces of a finite-dimensional module span it.** -/
theorem iSup_weightSpace_eq_top :
    ⨆ μ : I → ℤ, Yangian.weightSpace C ħ V (fun i => (μ i : ℂ)) = ⊤ := by
  classical
  set b := Module.finBasis ℂ V
  set ρ := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  choose T hT using exists_aeval_xiSeq_zero ρ
  refine eq_top_iff.2 (((iSup_iInf_eigenspace_eq_top (fun i => xiOp C ħ V i 0) (fun i j => ?_)
    (fun i => (C.d i : ℂ)) (fun i => (T i).image fun m : ℤ => (C.d i : ℂ) * m) ?_ ?_).ge).trans
      (iSup_mono fun μ => ?_))
  · exact (xiSeq_commute (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i j 0 0)
  · intro i a ha
    obtain ⟨m, -, rfl⟩ := mem_image.1 ha
    exact ⟨m, rfl⟩
  · intro i
    rw [prod_image fun x _ y _ hxy => by simpa [(C.d_pos i).ne'] using hxy]
    have h0 := congrArg (Matrix.toLinAlgEquiv b).toAlgHom (hT i)
    rw [map_zero, ← aeval_algHom_apply] at h0
    rw [show xiOp C ħ V i 0 = (Matrix.toLinAlgEquiv b).toAlgHom (xiSeq ρ i 0) from
      (Matrix.toLinAlgEquiv_toMatrixAlgEquiv b _).symm]
    exact h0
  · intro v hv
    rw [mem_weightSpace_iff]
    intro i
    exact Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv i)

variable (hS : ∀ i, Complex.IsNonCongruent (S i)) (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
  (hħ : ∀ r : ℚ, ħ ≠ r) (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
  (hV : HasBoundIn C ħ V S)

include hS hq hħ hc

/-- **A weight vector of the Yangian is one of the loop algebra, of the same weight.** -/
theorem gtlHom_k_apply {μ : I → ℤ} {v : V} (hv : v ∈ Yangian.weightSpace C ħ V fun i => (μ i : ℂ))
    (i : I) :
    gtlHom hS hq hħ hc hV (QuantumAffine.k C q 1 i) v =
      ((QuantumAffine.qPow C q i ^ μ i : ℂˣ) : ℂ) • v := by
  obtain ⟨n, m, ρ, π₁, -, P, K, h, -, hnc, h₁, -⟩ := exists_common hS hV hV
  have := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ)
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero, ← map_loopHom hS hq hħ hc hV h hnc
    (π' := π₁.toAlgHom.comp (AlgHom.fst ℂ _ _)) h₁, ← QuantumAffine.phi_zero,
    show (0 : ℤ) = ((1 : ℤˣ) : ℤ) * ((0 : ℕ) : ℤ) by simp, loopHom_phi,
    apply_loopPsi_zero ρ P K (signBool 1) i (μ := (C.d i : ℂ) * μ i) (w := v)
      ((LinearMap.congr_fun (h₁ _) v).trans ((mem_weightSpace_iff C ħ).1 hv i)) φ,
    map_smul, smul_eq_mul, qPow_zpow_eq hq, cycExp]
  congr 2
  simp [signBool, sgn]
  ring

/-- A vector killed by the raising currents is killed by the raising loop generators. -/
theorem gtlHom_x_apply {v : V} (hv : ∀ i r, x C ħ true i r • v = 0) (i : I) (k : ℤ) :
    gtlHom hS hq hħ hc hV (QuantumAffine.x C q 1 i k) v = 0 := by
  obtain ⟨n, m, ρ, π₁, -, P, K, h, -, hnc, h₁, -⟩ := exists_common hS hV hV
  have := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ)
  set π' := π₁.toAlgHom.comp
    (AlgHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin m) (Fin m) ℂ))
  rw [← map_loopHom hS hq hħ hc hV h hnc (π' := π') h₁, loopHom_x, show signBool 1 = true from rfl,
    loopX, applyFun]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, map_mul,
    Module.End.mul_apply, smul_sum]
  refine sum_eq_zero fun p _ => sum_eq_zero fun l _ => ?_
  have h0 : π' (xPart ρ P K true i p l) v = 0 := by
    rw [xPart, show π' (part (xSeq ρ true i) (P i) K p l) v =
      (LinearMap.applyₗ v ∘ₗ π'.toLinearMap) (part (xSeq ρ true i) (P i) K p l) from rfl, map_part,
      show (fun r => (LinearMap.applyₗ v ∘ₗ π'.toLinearMap) (xSeq ρ true i r)) = fun _ => 0 from
        funext fun r => (LinearMap.congr_fun (h₁ _) v).trans (hv i r)]
    simp [part, evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum]
  simp [h0]

/-- **A highest weight vector is a highest l-weight vector.** -/
theorem isHighestLWeightVector_gtlHom {γ : I → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector C ħ γ v) {D : I → ℂ[X]}
    (hD : ∀ i, IsDrinfeldPolynomial ħ (C.d i) (γ i) (D i)) :
    QuantumAffine.IsHighestLWeightVector C q (twist (gtlHom hS hq hħ hc hV))
      (fun i => ((D i).roots.map fun a => 1 - Polynomial.C
        (Complex.exp (2 * π * Complex.I * a) / (q : ℂ) ^ C.d i) * Polynomial.X).prod)
      (twistEquiv (gtlHom hS hq hħ hc hV) v) := by
  classical
  obtain ⟨hv0, hx, hxi, -⟩ := hv
  have he := isGTLAction_gtlHom hS hq hħ hc hV
  set f := gtlHom hS hq hħ hc hV
  refine ⟨(twistEquiv f).map_ne_zero_iff.2 hv0, he.cHalf_smul _,
    fun i r => (twistEquiv f).symm.injective ?_, fun i => ?_⟩
  · rw [twistEquiv_symm_smul, map_zero, gtlHom_x_apply hS hq hħ hc hV hx]
  obtain ⟨P, K, hP, -⟩ := id hV
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ : Module.Dual ℂ V, φ v = 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
      by_contra! hall
      exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
    exact ⟨(φ v)⁻¹ • φ, inv_mul_cancel₀ hφ⟩
  set E : Module.End ℂ V →ₗ[ℂ] ℂ := φ₀ ∘ₗ LinearMap.applyₗ v
  have hop : ∀ r, xiOp C ħ V i r v = γ i r • v := hxi i
  have hγ : IsAdapted (γ i) (P i) K := by
    rw [show γ i = fun r => E (xiOp C ħ V i r) from funext fun r => by simp [E, hop, hφ₀]]
    exact (hP.xiSeq_adapted i).map E
  set h : ℂ := (C.d i : ℂ) * ħ with hh
  set ξ : ℂ → ℂ := fun t => (D i).eval (t + h) / (D i).eval t
  set qi : ℂ := (q : ℂ) ^ C.d i with hqi
  have hqh : qi = cycExp (h / 2) := by
    rw [hqi, hq, cycExp, ← Complex.exp_nat_mul]
    congr 1
    rw [hh]
    ring
  set M : ℂ → ℂ := fun u => ((D i).roots.map fun a => (qi ^ 2 * cycExp u - cycExp a) /
    (qi * (cycExp u - cycExp a))).prod
  set bad := P i ∪ (D i).roots.toFinset
  set T₀ := ∑ p ∈ bad, |p.im|
  have hfield : ∀ t ∉ bad, xiField C ħ V i t v = ξ t • v := by
    intro t ht
    simp only [bad, Finset.mem_union, not_or, Multiset.mem_toFinset] at ht
    have hDt : (D i).eval t ≠ 0 := fun h0 => ht.2 ((mem_roots (hD i).1.ne_zero).2 h0)
    have hval : RationalSeries.value (xiOp C ħ V i) t v = RationalSeries.value (γ i) t • v := by
      rw [(show IsAdapted (xiOp C ħ V i) (P i) K from hP.xiSeq_adapted i).value_eq ht.1,
        hγ.value_eq ht.1, show evalSeq (xiOp C ħ V i) (resolvent (P i) K t) v =
          (LinearMap.applyₗ v) (evalSeq (xiOp C ħ V i) (resolvent (P i) K t)) from rfl,
        map_evalSeq, show (fun r => LinearMap.applyₗ v (xiOp C ħ V i r)) =
          fun r => (LinearMap.id.smulRight v : ℂ →ₗ[ℂ] V) (γ i r) from funext fun r => hop r,
        ← map_evalSeq]
      simp
    have hr : 1 + ħ * RationalSeries.value (γ i) t = ξ t :=
      eq_div_of_mul_eq hDt (one_add_value_mul_eval (hD i) hγ ht.1)
    rw [xiField, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hval, ← hr,
      add_smul, one_smul, smul_smul]
  have hmon : ∀ u : ℂ, T₀ < |u.im| → ∀ φ : Module.Dual ℂ V,
      monodromyCoeff C ħ i φ v u = M u * φ v := by
    intro u hu φ
    have hper : ∀ n : ℕ, ∀ N : ℕ, u + ((n : ℂ) - N) ∉ bad := fun n N hmem => by
      have := single_le_sum (f := fun p : ℂ => |p.im|) (fun p _ => abs_nonneg _) hmem
      simp at this
      linarith
    have hside : ∀ η : ℂ, η = 1 ∨ η = -1 → ∀ n : ℕ, u + η * ((n : ℂ) + 1) ∉ bad := by
      rintro η (rfl | rfl) n
      · convert hper (n + 1) 0 using 3
        push_cast
        ring
      · convert hper 0 (n + 1) using 3
        push_cast
        ring
    have hu' : u ∈ perSet (D i).roots.toFinset := fun p hp n e => by
      have := single_le_sum (f := fun p : ℂ => |p.im|) (fun p _ => abs_nonneg _)
        (Finset.mem_union_right (P i) hp)
      rw [e] at hu
      simp at hu
      linarith
    have hlim := (tendsto_window_ratio (h := h) (ξ := ξ) (hD i).1 (fun _ _ => rfl) hu').mul_const
      (φ v)
    have hprod : ∀ (η : ℂ) (k : ℕ), η = 1 ∨ η = -1 →
        shiftedProduct C ħ V i u η k v = (∏ n ∈ range k, ξ (u + η * ((n : ℂ) + 1))) • v := by
      intro η k hη
      rw [shiftedProduct]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, Module.End.mul_apply, hfield _ (hside η hη k), map_smul, ih,
          smul_smul, prod_range_succ, mul_comm]
    refine (Tendsto.congr (fun N => ?_) hlim).limUnder_eq.trans ?_
    · simp only [Module.End.mul_apply, hprod _ N (Or.inr rfl), hprod _ N (Or.inl rfl),
        hfield u (by simpa using hper 0 0), map_smul, smul_eq_mul, window_eq_mul]
      ring
    · simp only [M]
      rw [hqh]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℤˣ → ℕ → ℂ, ∀ s n,
      Ψ s n = φ₀ (f (QuantumAffine.phi C q s i ((s : ℤ) * n)) v) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT₀, hT⟩ : ∃ T : ℝ, T₀ ≤ T ∧ ∀ u : ℂ,
      (u.im < -T → HasSum (fun n => (cycExp u)⁻¹ ^ n * Ψ 1 n) (M u)) ∧
      (T < u.im → HasSum (fun n => cycExp u ^ n * Ψ (-1) n) (M u)) := by
    obtain ⟨T', hT'⟩ := he.apply_phi i v φ₀
    refine ⟨max T₀ T', le_max_left _ _, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · have h1 := (hT' u).1 (by linarith [le_max_right T₀ T'])
      rw [hmon u (by linarith [neg_le_abs u.im, le_max_left T₀ T']), hφ₀, mul_one] at h1
      refine h1.congr_fun fun n => ?_
      simp [hΨ, twistEquiv_symm_smul, cycExp, mul_comm]
    · have h1 := (hT' u).2 (by linarith [le_max_right T₀ T'])
      rw [hmon u (by linarith [le_abs_self u.im, le_max_left T₀ T']), hφ₀, mul_one] at h1
      refine h1.congr_fun fun n => ?_
      simp [hΨ, twistEquiv_symm_smul, cycExp, mul_comm]
  have hscal : ∀ (s : ℤˣ) (n : ℕ), f (QuantumAffine.phi C q s i ((s : ℤ) * n)) v = Ψ s n • v := by
    intro s n
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    rw [map_sub, map_smul, smul_eq_mul]
    refine coeff_eq_zero_of_hasSum (c := fun n : ℕ =>
      φ (f (QuantumAffine.phi C q s i ((s : ℤ) * n)) v) - Ψ s n * φ v) ?_ n
    obtain ⟨T', hT'⟩ := he.apply_phi i v φ
    filter_upwards [eventually_exists_cycExp_eq (max T T')] with w ⟨u, hu, hum⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hm : (-u).im < -max T T' := by simpa using hum
      have h1 := (hT' (-u)).1 (by linarith [le_max_right T T'])
      have h2 := ((hT (-u)).1 (by linarith [le_max_left T T'])).mul_right (φ v)
      rw [hmon (-u) (by linarith [neg_le_abs (-u).im, le_max_left T T'])] at h1
      rw [cycExp_neg, hu, inv_inv] at h2
      rw [show Complex.exp (2 * π * Complex.I * -u) = w⁻¹ from
        (cycExp_neg u).trans (by rw [hu]), inv_inv] at h1
      have h3 := h1.sub h2
      rw [sub_self] at h3
      refine h3.congr_fun fun n => ?_
      simp only [twistEquiv_symm_smul, smul_eq_mul, Units.val_one, one_mul]
      ring
    · have h1 := (hT' u).2 (by linarith [le_max_right T T'])
      have h2 := ((hT u).2 (by linarith [le_max_left T T'])).mul_right (φ v)
      rw [hmon u (by linarith [le_abs_self u.im, le_max_left T T'])] at h1
      rw [hu] at h2
      rw [show Complex.exp (2 * π * Complex.I * u) = w from hu] at h1
      have h3 := h1.sub h2
      rw [sub_self] at h3
      refine h3.congr_fun fun n => ?_
      simp only [twistEquiv_symm_smul, smul_eq_mul, Units.val_neg, Units.val_one, neg_one_mul]
      ring
  obtain ⟨h0, h1, h2⟩ := highestWeight_equations hqh (Ψ 1) (Ψ (-1)) (D i).roots
    (fun u hu => (hT u).1 hu) fun u hu => (hT u).2 hu
  refine ⟨h0, fun s => PowerSeries.mk (Ψ s), fun s n => (twistEquiv f).symm.injective ?_, ?_, ?_⟩
  · rw [twistEquiv_symm_smul, hscal, map_smul, (twistEquiv f).symm_apply_apply,
      PowerSeries.coeff_mk]
  · simpa only [QuantumAffine.qPow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hqi,
      cycExp] using h1
  · simpa only [QuantumAffine.qPow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hqi,
      cycExp] using h2

end QuantumGroup.GTL
