/-
The monodromy of the Knizhnik–Zamolodchikov equations for formal and for complex parameter.
-/
import Canon.KZ.BraidMonodromy
import Canon.Lemmas.KZ.BasePoint
import Canon.Lemmas.Braid.Basic

/-!
# The formal monodromy is the power series of the monodromy

The Knizhnik–Zamolodchikov equations give a representation of the braid group for every complex
number `ħ`, `KZ.IsBraidMonodromyRep`, and one for formal `ℏ`, `KZ.IsFormalMonodromyRep`.  Here it is
shown that the series of every braid in the second converges absolutely at every `ħ`, with the
operator of that braid in the first as its sum.

## Main result

* `SharedLemmasB.FormalMonodromy.hasSum_coeff`: the two representations agree in this sense.
-/

open scoped TensorProduct Matrix.Norms.Operator
open Finset Function KZ

namespace SharedLemmasB.FormalMonodromy

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The operator of the equations along a path run backwards is the negative one. -/
theorem pathOperator_reverse (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (s : ℝ) :
    pathOperator V t (fun u => γ (1 - u)) s = -pathOperator V t γ (1 - s) := by
  simp only [pathOperator, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : pathCoeff (fun u => γ (1 - u)) p s = -pathCoeff γ p (1 - s) := by
    simp only [pathCoeff]
    split_ifs
    · exact neg_zero.symm
    · rw [deriv_comp_const_sub (f := fun u => γ u p.1), neg_div]
  rw [h]
  exact neg_smul (pathCoeff γ p (1 - s)) (leg V t p.1 p.2)

/-- A formal horizontal section run backwards is one along the path run backwards. -/
theorem isFormalHorizontal_reverse {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ} {G : ℕ → ℝ → ⨂[ℂ]^n V}
    (h : IsFormalHorizontal V t γ G) :
    IsFormalHorizontal V t (fun u => γ (1 - u)) fun m s => G m (1 - s) := by
  intro φ s
  have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  refine ⟨((h φ (1 - s)).1.scomp s hs).congr_deriv (smul_zero _), fun m => ?_⟩
  refine (((h φ (1 - s)).2 m).scomp s hs).congr_deriv ?_
  rw [pathOperator_reverse]
  simp

/-- A horizontal section run backwards is one along the path run backwards. -/
theorem isHorizontal_reverse {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ} {G : ℝ → ⨂[ℂ]^n V}
    (h : IsHorizontal V ħ t γ G) :
    IsHorizontal V ħ t (fun u => γ (1 - u)) fun s => G (1 - s) := by
  intro φ s
  have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  refine ((h φ (1 - s)).scomp s hs).congr_deriv ?_
  rw [pathOperator_reverse]
  simp

variable [FiniteDimensional ℂ V]

/-- The series `A` converges absolutely at `ħ`, with the sum `P`. -/
def IsValueAt (ħ : ℂ) (A : PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))
    (P : Module.End ℂ (⨂[ℂ]^n V)) : Prop :=
  Summable (fun m => ‖endMatrix (ħ ^ m • PowerSeries.coeff m A)‖) ∧
    HasSum (fun m => endMatrix (ħ ^ m • PowerSeries.coeff m A)) (endMatrix P)

omit [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V] in
/-- The value of a product is the product of the values. -/
theorem IsValueAt.mul {ħ : ℂ} {A B : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))}
    {P Q : Module.End ℂ (⨂[ℂ]^n V)} (hA : IsValueAt ħ A P) (hB : IsValueAt ħ B Q) :
    IsValueAt ħ (A * B) (P * Q) := by
  have e : ∀ m, endMatrix (ħ ^ m • PowerSeries.coeff m (A * B)) =
      ∑ p ∈ antidiagonal m, endMatrix (ħ ^ p.1 • PowerSeries.coeff p.1 A) *
        endMatrix (ħ ^ p.2 • PowerSeries.coeff p.2 B) := fun m => by
    rw [PowerSeries.coeff_mul, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← map_mul, smul_mul_smul_comm, ← pow_add, mem_antidiagonal.1 hp]
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hA.1 hB.1
  refine ⟨by simpa only [e] using hs, ?_⟩
  simp only [e]
  have h := (congrArg₂ (· * ·) hA.2.tsum_eq.symm hB.2.tsum_eq.symm).trans
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA.1 hB.1)
  rw [map_mul, h]
  exact hs.of_norm.hasSum

omit [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V] in
/-- A constant series has its constant term as value. -/
theorem isValueAt_C (ħ : ℂ) (P : Module.End ℂ (⨂[ℂ]^n V)) :
    IsValueAt ħ (PowerSeries.C P) P := by
  have e : ∀ m, m ≠ 0 → endMatrix (ħ ^ m • PowerSeries.coeff m (PowerSeries.C P)) = 0 :=
    fun m hm => by rw [PowerSeries.coeff_C, if_neg hm, smul_zero, map_zero]
  have e0 : endMatrix (ħ ^ 0 • PowerSeries.coeff 0 (PowerSeries.C P)) = endMatrix P := by simp
  exact ⟨summable_of_ne_finset_zero (s := {0}) fun m hm => by
      rw [e m (by simpa using hm), norm_zero], e0 ▸ hasSum_single 0 e⟩

omit [FiniteDimensional ℂ V] in
/-- The horizontal sections of the connection along the loop of a generator are those of the
equations along the half-turn. -/
theorem isParallel_braidLoop_iff {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {i : Fin (n - 1)} {G : ℝ → ⨂[ℂ]^n V} :
    IsParallel V ħ t (braidLoop i) G ↔ IsHorizontal V ħ t (halfTurn i) G := by
  have hγ : braidLoop i = halfTurn i := by
    funext s k
    simp only [braidLoop, halfTurn, Nat.succ_eq_add_one]
    split_ifs <;> ring
  have hop (s : ℝ) :
      connectionAlong V t (halfTurn i) s = pathOperator V t (halfTurn i) s := by
    rw [connectionAlong, pathOperator, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [pathCoeff]
    split_ifs with h
    · rw [zero_smul]
    · congr 1
      field_simp
  rw [hγ]
  exact forall₂_congr fun φ s => by rw [hop]; rfl

/-- The series of a generator and of its inverse have the operators of the representation at `ħ`
as values. -/
theorem isValueAt_generator {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)}
    {ρ' : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ}
    (hρ : IsBraidMonodromyRep V ħ t n ρ) (hρ' : IsFormalMonodromyRep V t n ρ') (i : Fin (n - 1)) :
    IsValueAt ħ (ρ' (Braid.BraidGroup.σ i)).val (ρ (Braid.BraidGroup.σ i)).val ∧
      IsValueAt ħ (ρ' (Braid.BraidGroup.σ i))⁻¹.val (ρ (Braid.BraidGroup.σ i))⁻¹.val := by
  have hγ : ∀ a, ContDiff ℝ 2 fun s => halfTurn i s a := fun a => by
    have he : ContDiff ℝ 2 fun s : ℝ => Complex.exp (Real.pi * Complex.I * s) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    simp only [halfTurn]
    split_ifs
    · exact contDiff_const.add ((contDiff_const.sub he).div_const _)
    · exact contDiff_const.add ((contDiff_const.add he).div_const _)
    · exact contDiff_const
  have hinj : ∀ s, Injective (halfTurn i s) := fun s =>
    turnAt_natCast i ▸ turnAt_injective (fun a b h => Nat.cast_lt.2 h) i s
  have hsub : ContDiff ℝ 2 fun u : ℝ => 1 - u := contDiff_const.sub contDiff_id
  obtain ⟨A, hA, -⟩ := exists_formalTransport (V := V) hρ.1 hγ hinj
  obtain ⟨P, hP, hAP⟩ := exists_transport (V := V) hρ.1 ħ hγ hinj
  obtain ⟨A', hA', -⟩ := exists_formalTransport (V := V) hρ.1 (fun a => (hγ a).comp hsub)
    fun s => hinj (1 - s)
  obtain ⟨P', hP', hAP'⟩ := exists_transport (V := V) hρ.1 ħ (fun a => (hγ a).comp hsub)
    fun s => hinj (1 - s)
  have hend : ∀ G, IsFormalHorizontal V t (halfTurn i) G → (∀ m, G (m + 1) 0 = 0) →
      ∀ m, G m 1 = PowerSeries.coeff m A.val (G 0 0) := fun G hG hG0 m => by
    rw [hA.2 G hG m, Finset.sum_eq_single (m, 0)]
    · rintro ⟨a, b⟩ hab hne
      cases b with
      | zero => exact absurd (by simpa using hab) hne
      | succ b => rw [hG0, map_zero]
    · simp
  have hAv : (ρ' (Braid.BraidGroup.σ i)).val = PowerSeries.C (swapLeg V i) * A.val := by
    refine PowerSeries.ext fun m => LinearMap.ext fun v => ?_
    obtain ⟨G, hG, rfl, hG0⟩ := (hρ'.2 i).1 v
    rw [(hρ'.2 i).2 G hG hG0 m, hend G hG hG0, PowerSeries.coeff_C_mul, Module.End.mul_apply]
  have hPv : (ρ (Braid.BraidGroup.σ i)).val = swapLeg V i * P := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨G, hG, rfl⟩ := hP.1 v
    rw [(hρ.2 i).2 G (isParallel_braidLoop_iff.2 hG), hP.2 G hG]
    rfl
  have hAA : A'.val * A.val = 1 := by
    refine PowerSeries.ext fun m => LinearMap.ext fun v => ?_
    obtain ⟨G, hG, rfl, hG0⟩ := (hρ'.2 i).1 v
    have h := hA'.2 _ (isFormalHorizontal_reverse hG) m
    simp only [sub_self, sub_zero, hend G hG hG0] at h
    rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
    refine h.symm.trans ?_
    cases m with
    | zero => simp
    | succ m => rw [hG0, PowerSeries.coeff_one, if_neg m.succ_ne_zero, LinearMap.zero_apply]
  have hPP : P' * P = 1 := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨G, hG, rfl⟩ := hP.1 v
    have h := hP'.2 _ (isHorizontal_reverse hG)
    simp only [sub_self, sub_zero] at h
    rw [Module.End.mul_apply, ← hP.2 G hG, ← h]
    rfl
  have hss : swapLeg V i * swapLeg V i = 1 := swapLeg_mul_swapLeg i
  have hAi : (ρ' (Braid.BraidGroup.σ i))⁻¹.val = A'.val * PowerSeries.C (swapLeg V i) :=
    Units.inv_eq_of_mul_eq_one_left (by
      rw [hAv, mul_assoc, ← mul_assoc (PowerSeries.C _), ← map_mul, hss, map_one, one_mul, hAA])
  have hPi : (ρ (Braid.BraidGroup.σ i))⁻¹.val = P' * swapLeg V i :=
    Units.inv_eq_of_mul_eq_one_left (by
      rw [hPv, mul_assoc, ← mul_assoc (swapLeg V i), hss, one_mul, hPP])
  rw [hAv, hPv, hAi, hPi]
  exact ⟨(isValueAt_C ħ _).mul (hAP _ hA), IsValueAt.mul (hAP' _ hA') (isValueAt_C ħ _)⟩

/-- **The formal monodromy is the power series of the monodromy.**  At every complex number `ħ`
the series of a braid in the formal monodromy representation converges absolutely, to the operator
of the braid in the monodromy representation with parameter `ħ`. -/
theorem hasSum_coeff {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)}
    {ρ' : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ}
    (hρ : IsBraidMonodromyRep V ħ t n ρ) (hρ' : IsFormalMonodromyRep V t n ρ')
    (b : Braid.BraidGroup n) (v : ⨂[ℂ]^n V) (φ : Module.Dual ℂ (⨂[ℂ]^n V)) :
    HasSum (fun m => ħ ^ m * φ (PowerSeries.coeff m (ρ' b).val v)) (φ ((ρ b).val v)) := by
  have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  have key : IsValueAt ħ (ρ' b).val (ρ b).val := by
    induction hb using Subgroup.closure_induction'' with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (isValueAt_generator hρ hρ' i).1
    | inv_mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [map_inv, map_inv]
      exact (isValueAt_generator hρ hρ' i).2
    | one => simpa using isValueAt_C ħ (1 : Module.End ℂ (⨂[ℂ]^n V))
    | mul x y _ _ hx hy => simpa using hx.mul hy
  have h := (entryMap v φ).hasSum key.2
  simpa only [entryMap_apply, LinearMap.smul_apply, map_smul, smul_eq_mul] using h

end SharedLemmasB.FormalMonodromy
