/-
Zeros and poles of the eigenvalues of the Cartan currents.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.GTL.LoopCartan
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Norm.Basic

/-!
# Spectral sets

The spectral set of a representation lies in that of every family of quotients separating it;
on a module it lies in the set of zeros and poles of the eigenvalues and in the set `σ(V)`.
Off finitely many points `ξ_i(u)` is a unit of the Cartan subalgebra.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

open Yangian LinearRecurrence

/-- The series at infinity of a partial fraction. -/
theorem IsAdapted.hasSum_expansion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {c : ℕ → V} {P : Finset ℂ} {K : ℕ} (hc : IsAdapted c P K) {u : ℂ} (hu0 : u ≠ 0)
    (hu : ∀ p ∈ P, ‖p‖ < ‖u‖) :
    HasSum (fun r => u⁻¹ ^ (r + 1) • c r) (evalSeq c (resolvent P K u)) := by
  have key : ∀ p ∈ P, ∀ l : ℕ, HasSum
      (fun r : ℕ => u⁻¹ ^ (r + 1) * ((r.choose l : ℂ) * p ^ (r - l))) (((u - p) ^ (l + 1))⁻¹) := by
    intro p hp l
    have hlt : ‖p * u⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 hu0)]
      exact hu p hp
    have hz : ∑ r ∈ range l, u⁻¹ ^ (r + 1) * ((r.choose l : ℂ) * p ^ (r - l)) = 0 :=
      sum_eq_zero fun r hr => by simp [Nat.choose_eq_zero_of_lt (mem_range.1 hr)]
    rw [← hasSum_nat_add_iff' l, hz, sub_zero]
    have hne : u - p ≠ 0 := sub_ne_zero.2 fun e => (hu p hp).ne (by rw [e])
    have e : ((u - p) ^ (l + 1))⁻¹ = u⁻¹ ^ (l + 1) * (1 / (1 - p * u⁻¹) ^ (l + 1)) := by
      rw [one_div, ← inv_pow, ← inv_pow, ← mul_pow, ← mul_inv]
      congr 2
      field_simp
    rw [e]
    refine ((hasSum_choose_mul_geometric_of_norm_lt_one l hlt).mul_left _).congr_fun fun n => ?_
    rw [Nat.add_sub_cancel, mul_pow, show n + l + 1 = n + (l + 1) by omega, pow_add]
    ring
  rw [evalSeq_resolvent]
  refine (hasSum_sum fun p hp => hasSum_sum fun l _ =>
    (key p hp l).smul_const (part c P K p l)).congr_fun fun r => ?_
  rw [hc.apply_eq_sum r, smul_sum]
  exact sum_congr rfl fun p _ => by rw [smul_sum]; simp only [smul_smul]

/-- Rational functions whose expansions are inverse to each other are inverse to each other. -/
theorem one_add_value_mul {γ δ : ℕ → ℂ} {P Q : Finset ℂ} {K L : ℕ} (hγ : IsAdapted γ P K)
    (hδ : IsAdapted δ Q L)
    (h : ∀ n, ∑ k ∈ range (n + 1), (if k = 0 then 1 else γ (k - 1)) *
      (if n - k = 0 then 1 else δ (n - k - 1)) = if n = 0 then 1 else 0)
    {z : ℂ} (hzP : z ∉ P) (hzQ : z ∉ Q) :
    (1 + RationalSeries.value γ z) * (1 + RationalSeries.value δ z) = 1 := by
  classical
  rw [hγ.value_eq hzP, hδ.value_eq hzQ]
  set f : ℂ → ℂ := fun u =>
    (1 + evalSeq γ (resolvent P K u)) * (1 + evalSeq δ (resolvent Q L u))
  have hU : IsPreconnected ((↑(P ∪ Q) : Set ℂ)ᶜ) :=
    ((P ∪ Q).finite_toSet.countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected
  have hpart : ∀ (c : ℕ → ℂ) (S : Finset ℂ) (M : ℕ) (u : ℂ), u ∉ S →
      AnalyticAt ℂ (fun u => evalSeq c (resolvent S M u)) u := by
    intro c S M u hu
    simp only [evalSeq_resolvent]
    exact Finset.analyticAt_fun_sum _ fun p hp => Finset.analyticAt_fun_sum _ fun l _ =>
      (((analyticAt_id.sub analyticAt_const).pow _).inv
        (pow_ne_zero _ (sub_ne_zero.2 fun (e : u = p) => hu (e ▸ hp)))).smul analyticAt_const
  have han : AnalyticOnNhd ℂ f ((↑(P ∪ Q) : Set ℂ)ᶜ) := fun u hu => by
    simp only [coe_union, Set.mem_compl_iff, Set.mem_union, mem_coe, not_or] at hu
    exact (analyticAt_const.add (hpart _ _ _ u hu.1)).mul
      (analyticAt_const.add (hpart _ _ _ u hu.2))
  set R : ℝ := ∑ p ∈ P ∪ Q, ‖p‖ + 1
  have hR : ∀ p ∈ P ∪ Q, ‖p‖ < R := fun p hp =>
    (single_le_sum (f := fun p : ℂ => ‖p‖) (fun p _ => norm_nonneg p) hp).trans_lt (lt_add_one _)
  have hbig : ∀ u : ℂ, R < ‖u‖ → f u = 1 := by
    intro u hu
    have hu0 : u ≠ 0 := norm_pos_iff.1 ((by positivity : (0 : ℝ) ≤ R).trans_lt hu)
    have hser : ∀ (c : ℕ → ℂ) (S : Finset ℂ) (M : ℕ), IsAdapted c S M → S ⊆ P ∪ Q →
        HasSum (fun n => u⁻¹ ^ n * if n = 0 then 1 else c (n - 1))
          (1 + evalSeq c (resolvent S M u)) := by
      intro c S M hc hS
      rw [← hasSum_nat_add_iff' 1]
      simpa using hc.hasSum_expansion hu0 fun p hp => (hR p (hS hp)).trans hu
    have h1 := hser γ P K hγ subset_union_left
    have h2 := hser δ Q L hδ subset_union_right
    have hprod := hasSum_sum_range_mul_of_summable_norm h1.summable.norm h2.summable.norm
    rw [h1.tsum_eq, h2.tsum_eq] at hprod
    refine hprod.unique ((hasSum_ite_eq 0 1).congr_fun fun n => ?_)
    rw [← mul_one (if n = 0 then (1 : ℂ) else 0)]
    calc ∑ k ∈ range (n + 1), (u⁻¹ ^ k * if k = 0 then 1 else γ (k - 1)) *
          (u⁻¹ ^ (n - k) * if n - k = 0 then 1 else δ (n - k - 1))
        = ∑ k ∈ range (n + 1), u⁻¹ ^ n * ((if k = 0 then 1 else γ (k - 1)) *
          (if n - k = 0 then 1 else δ (n - k - 1))) := sum_congr rfl fun k hk => by
            rw [mul_mul_mul_comm, ← pow_add,
              Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))]
      _ = (if n = 0 then (1 : ℂ) else 0) * 1 := by
            rw [← mul_sum, h n]
            rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  obtain ⟨w, hw⟩ := NormedSpace.exists_lt_norm ℝ ℂ R
  have hwU : w ∈ (↑(P ∪ Q) : Set ℂ)ᶜ := fun hm =>
    (hR w (mem_coe.1 hm)).not_gt hw
  refine han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (1 : ℂ))) hU hwU ?_
    (x := z) (by simp [hzP, hzQ])
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt hw] with u hu using hbig u hu

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

/-- A spectral point is one of some quotient of the representation. -/
theorem mem_eigenSet_of_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {ρ : Yangian C ħ →ₐ[ℂ] A} {ρ' : Yangian C ħ →ₐ[ℂ] B} (π' : A →ₐ[ℂ] B)
    (hπ : π'.comp ρ = ρ') {i : I} {z : ℂ} {γ : ℕ → ℂ} {a : A} (ha : π' a ≠ 0)
    (h : ∀ r, xiSeq ρ i r * a = γ r • a)
    (hz : z ∈ RationalSeries.poles γ ∨ 1 + ħ * RationalSeries.value γ z = 0) :
    z ∈ eigenSet ρ' i :=
  ⟨γ, π' a, ha, fun r => by
    rw [xiSeq, ← hπ, AlgHom.comp_apply, ← map_mul, show ρ (xi C ħ i r) * a = γ r • a from h r,
      map_smul], hz⟩

section Module

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- An eigenvalue of the operators of a module on a vector. -/
theorem exists_eigenvector {i : I} {z : ℂ}
    (h : z ∈ eigenSet (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i) :
    ∃ (γ : ℕ → ℂ) (v : V), v ≠ 0 ∧ (∀ r, xiOp C ħ V i r v = γ r • v) ∧
      (z ∈ RationalSeries.poles γ ∨ 1 + ħ * RationalSeries.value γ z = 0) := by
  obtain ⟨γ, a, ha, hγ, hz⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra! hall
    exact ha (LinearMap.ext fun x => by simp [hall x])
  exact ⟨γ, a x, hx, fun r => LinearMap.congr_fun (hγ r) x, hz⟩

/-- The spectral set lies in the set of zeros and poles of the eigenvalues. -/
theorem eigenSet_subset_eigenvalueZerosPoles (hħ : ħ ≠ 0) (i : I) :
    eigenSet (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i ⊆
      eigenvalueZerosPoles C ħ V := fun _ hz =>
  let ⟨γ, v, h0, hv, hz'⟩ := exists_eigenvector hz
  ⟨i, γ, v, h0, hv, hz'.imp_left fun h => by
    rw [show (fun r => ħ * γ r) = fun r => ħ • γ r from rfl, RationalSeries.poles_const_smul hħ]
    exact h⟩

/-- A linear image of a generating polynomial is one. -/
theorem isGeneratingPoly_map {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {g : Polynomial ℂ} {c : ℕ → M} (hg : IsGeneratingPoly g c) (L : M →ₗ[ℂ] N) :
    IsGeneratingPoly g (fun r => L (c r)) :=
  isGeneratingPoly_iff.2 fun f => by
    rw [← map_evalSeq, isGeneratingPoly_iff.1 hg f, map_zero]

/-- The spectral set of a module lies in `σ(V)`. -/
theorem eigenSet_subset_poleSet {P : I → Finset ℂ} {K : ℕ}
    (h : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K)
    (hP : ∀ i, (P i : Set ℂ) ⊆ poleSet C ħ V) (i : I) :
    eigenSet (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i ⊆ poleSet C ħ V := by
  classical
  intro z hz
  obtain ⟨γ, v, hv0, hv, hz'⟩ := exists_eigenvector hz
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v = 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
      by_contra! hall
      exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
    exact ⟨(φ v)⁻¹ • φ, inv_mul_cancel₀ hφ⟩
  set E : Module.End ℂ V →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ v
  have hγ : γ = fun r => E (xiOp C ħ V i r) := funext fun r => by simp [E, hv, hφ]
  have had : IsAdapted γ (P i) K := hγ ▸ (h.xiSeq_adapted i).map E
  by_cases hzP : z ∈ P i
  · exact hP i hzP
  rcases hz' with hz' | hzero
  · exact absurd (had.poles_subset hz') hzP
  by_contra hnot
  simp only [poleSet, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
  obtain ⟨g, hg, hgz⟩ : ∃ g : Polynomial ℂ, IsGeneratingPoly g (xiInvOp C ħ V i) ∧
      g.eval z ≠ 0 := by simpa [RationalSeries.poles] using (hnot i).1.2
  set S : PowerSeries (Module.End ℂ V) :=
    PowerSeries.mk fun n => if n = 0 then 1 else ħ • xiOp C ħ V i (n - 1)
  set T := PowerSeries.invOfUnit S 1
  have hST : S * T = 1 := PowerSeries.mul_invOfUnit S 1 (by
    simp [S, ← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have hcoef : ∀ n, ∑ k ∈ range (n + 1),
      (if k = 0 then 1 else ħ • xiOp C ħ V i (k - 1)) (PowerSeries.coeff (n - k) T v) =
        if n = 0 then v else 0 := by
    intro n
    have := congrArg (fun X : PowerSeries (Module.End ℂ V) => PowerSeries.coeff n X v) hST
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_one] at this
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, LinearMap.sum_apply] at this
    refine Eq.trans (sum_congr rfl fun k _ => ?_) (this.trans ?_)
    · rcases eq_or_ne k 0 with rfl | hk <;> simp [S, *]
    · split_ifs <;> rfl
  have hT : ∀ n, ∃ d : ℂ, PowerSeries.coeff n T v = d • v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have := hcoef n
      rw [sum_range_succ'] at this
      simp only [if_true, Nat.sub_zero, Module.End.one_apply, Nat.succ_ne_zero, if_false] at this
      have hmem : ∀ m < n, PowerSeries.coeff m T v ∈ ℂ ∙ v := fun m hm =>
        let ⟨d, hd⟩ := ih m hm; hd ▸ Submodule.smul_mem _ d (Submodule.mem_span_singleton_self v)
      suffices PowerSeries.coeff n T v ∈ ℂ ∙ v by
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 this
        exact ⟨d, hd.symm⟩
      rw [eq_sub_of_add_eq' this]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun k hk => ?_)
      · split_ifs <;> simp [Submodule.mem_span_singleton_self]
      · rw [mem_range] at hk
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hmem (n - (k + 1)) (by omega))
        simp only [← hd, map_smul, LinearMap.smul_apply, hv, smul_smul, Nat.add_sub_cancel]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  choose d hd using hT
  set δ : ℕ → ℂ := fun r => d (r + 1)
  have hδg : IsGeneratingPoly g δ := by
    have e : δ = fun r => E (xiInvOp C ħ V i r) := funext fun r => by
      rw [show xiInvOp C ħ V i r = PowerSeries.coeff (r + 1) T from rfl]
      simp [E, δ, hd, hφ]
    exact e ▸ isGeneratingPoly_map hg E
  obtain ⟨Q, L, hQ, hQeq⟩ := exists_isAdapted ⟨g, fun h0 => hgz (by simp [h0]), hδg⟩
  have hzQ : z ∉ Q := fun hm => hgz (by
    have hm' : z ∈ RationalSeries.poles δ := hQeq ▸ mem_coe.2 hm
    exact hm' g hδg)
  have hd0 : d 0 = 1 := by
    have e := hcoef 0
    simp only [Finset.range_one, sum_singleton, if_true, Nat.sub_zero, Module.End.one_apply,
      zero_add, hd] at e
    have := congrArg φ e
    simpa [hφ] using this
  have hrel : ∀ n, ∑ k ∈ range (n + 1), (if k = 0 then 1 else (fun r => ħ * γ r) (k - 1)) *
      (if n - k = 0 then 1 else δ (n - k - 1)) = if n = 0 then 1 else 0 := by
    intro n
    have := congrArg φ (hcoef n)
    rw [map_sum, apply_ite φ, hφ, map_zero] at this
    refine Eq.trans (sum_congr rfl fun k _ => ?_) this
    have hdk : d (n - k) = if n - k = 0 then 1 else δ (n - k - 1) := by
      rcases Nat.eq_zero_or_pos (n - k) with e | e
      · rw [e, hd0, if_pos rfl]
      · rw [if_neg e.ne', show δ (n - k - 1) = d (n - k - 1 + 1) from rfl, Nat.sub_add_cancel e]
    rw [hd, ← hdk, map_smul, map_smul, smul_eq_mul, mul_comm (if k = 0 then _ else _)]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hφ]
    · simp [hk, hv, hφ]
  have hval := one_add_value_mul (had.map (ħ • LinearMap.id)) hQ
    (fun n => by simpa using hrel n) hzP hzQ
  rw [(had.map (ħ • LinearMap.id)).value_eq hzP, ← map_evalSeq, ← had.value_eq hzP] at hval
  simp [hzero] at hval

end Module

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ}

/-- Off finitely many points `ξ_i(u)` is a unit. -/
theorem IsPoleBound.finite_not_isUnit (h : IsPoleBound ρ P K) (i : I) :
    {u : ℂ | u ∉ P i ∧ ¬IsUnit (xiCartan ρ P K i u)}.Finite := by
  classical
  set D := polesPoly (P i) K
  have hq : ∀ p ∈ P i, ∀ l, ∃ r : Polynomial ℂ, l < K →
      D = (Polynomial.X - Polynomial.C p) ^ (l + 1) * r := fun p hp l => by
    by_cases hl : l < K
    · obtain ⟨r, hr⟩ := (pow_dvd_pow _ (by omega : l + 1 ≤ K)).trans
        (dvd_prod_of_mem (fun p => (Polynomial.X - Polynomial.C p) ^ K) hp)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose! r hr using hq
  set b := Module.finBasis ℂ (cartan ρ)
  set M : Matrix _ _ (Polynomial ℂ) := D • (1 : Matrix _ _ (Polynomial ℂ)) +
    ∑ p ∈ P i, ∑ l ∈ range K, (Polynomial.C ħ * r p l) •
      (Algebra.leftMulMatrix b (part (xiElt ρ i) (P i) K p l)).map Polynomial.C
  have heval : ∀ u ∉ P i, M.map (Polynomial.eval u) =
      D.eval u • Algebra.leftMulMatrix b (xiCartan ρ P K i u) := by
    intro u hu
    simp only [xiCartan, map_add, map_one, map_smul, map_sum, smul_add, smul_sum, M]
    ext x y
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.one_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    · split_ifs <;> simp
    · refine sum_congr rfl fun p hp => sum_congr rfl fun l hl => ?_
      have e : D.eval u = (u - p) ^ (l + 1) * (r p l).eval u := by
        rw [hr p hp l (mem_range.1 hl)]
        simp
      have hne : u - p ≠ 0 := sub_ne_zero.2 fun e => hu (e ▸ hp)
      rw [e]
      field_simp
  have hD : ∀ u ∉ P i, D.eval u ≠ 0 := fun u hu => by
    simp only [D, polesPoly, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (sub_ne_zero.2 fun e => hu (e ▸ hp))
  have hiff : ∀ u ∉ P i, IsUnit (xiCartan ρ P K i u) ↔ M.det.eval u ≠ 0 := by
    intro u hu
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      Polynomial.coe_evalRingHom, heval u hu, Matrix.det_smul, mul_ne_zero_iff]
    simp only [pow_ne_zero _ (hD u hu), ne_eq, not_false_eq_true, true_and]
    constructor
    · exact fun hx => ((Matrix.isUnit_iff_isUnit_det _).1 (hx.map (Algebra.leftMulMatrix b))).ne_zero
    · intro hdet
      have hinj : Function.Injective (LinearMap.mulLeft ℂ (xiCartan ρ P K i u)) := by
        have := Matrix.mulVec_injective_iff_isUnit.2
          ((Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hdet))
        intro x y hxy
        refine b.equivFun.injective (this ?_)
        simp only [Module.Basis.equivFun_apply, Algebra.leftMulMatrix_mulVec_repr]
        exact congrArg (fun z => ⇑(b.repr z)) hxy
      obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj 1
      exact IsUnit.of_mul_eq_one y hy
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu'⟩ : ∃ u, u ∉ P i ∧ IsUnit (xiCartan ρ P K i u) := by
      have : NeBot (Bornology.cobounded ℂ) := NormedSpace.cobounded_neBot ℂ ℂ
      refine (((h.isRegular_xiCartan i).tendsto_one.eventually
        (Units.isOpen.mem_nhds isUnit_one)).and ?_).exists.imp fun u hu => ⟨hu.2, hu.1⟩
      filter_upwards [tendsto_norm_cobounded_atTop.eventually
        (eventually_gt_atTop (∑ p ∈ P i, ‖p‖))] with u hu hmem
      exact hu.not_ge (single_le_sum (f := fun p : ℂ => ‖p‖) (fun p _ => norm_nonneg p) hmem)
    exact (hiff u hu).1 hu' (by simp [h0])
  refine (Polynomial.finite_setOfPred_isRoot hdet).subset fun u hu => ?_
  by_contra hroot
  exact hu.2 ((hiff u hu.1).2 hroot)

end QuantumGroup.GTL
