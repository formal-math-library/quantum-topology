import Canon.Lemmas.QuantumAffine.CategoryO.Finite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The simple objects of category `O`

A nonzero object of `O` has a maximal weight; a common eigenvector of the `φ⁺_{i,m}` there is a
highest vector.  Its ℓ-weight is rational, the weight space below it being finite-dimensional.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.exists_highest_of_isCategoryO`.
-/

open Module Polynomial

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine _root_.QuantumAffine.Recurrent

/-- Commuting operators have a common eigenvector in a nonzero invariant finite-dimensional
subspace. -/
theorem exists_common_eigenvector {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : ι → End ℂ V) (hT : ∀ i j, Commute (T i) (T j)) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (hU : U ≠ ⊥) (hinv : ∀ i, ∀ u ∈ U, T i u ∈ U) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i u = c • u := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  by_cases hscal : ∀ i, ∃ c : ℂ, ∀ u ∈ U, T i u = c • u
  · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    exact ⟨u, hu, hu0, fun i => (hscal i).imp fun c hc => hc u hu⟩
  push Not at hscal
  obtain ⟨i, hi⟩ := hscal
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU
  obtain ⟨c, hc⟩ := End.exists_eigenvalue ((T i).restrict (hinv i))
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  set U' := U ⊓ (T i).eigenspace c
  have hlt : U' < U := lt_of_le_of_ne inf_le_left fun h => by
    obtain ⟨u, hu, hne⟩ := hi c
    exact hne (End.mem_eigenspace_iff.1 ((h.ge hu).2))
  have : FiniteDimensional ℂ U' := Submodule.finiteDimensional_of_le inf_le_left
  have hne : U' ≠ ⊥ := fun h => hw.2 <| Subtype.ext <| by
    have hmem : (w : V) ∈ U' :=
      ⟨w.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val (End.mem_eigenspace_iff.1 hw.1))⟩
    rwa [h, Submodule.mem_bot] at hmem
  obtain ⟨u, hu, hu0, hev⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) U' hne
    (fun j u hu => ⟨hinv j u hu.1, End.mem_eigenspace_iff.2 <| by
      rw [← End.mul_apply, (hT i j).eq, End.mul_apply, End.mem_eigenspace_iff.1 hu.2, map_smul]⟩)
    rfl
  exact ⟨u, hu.1, hu0, hev⟩

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- **A maximal weight.** -/
theorem exists_maximal_weight [Nontrivial V] (hC : C.IsFiniteType)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (hO : Borel.IsCategoryO C q V) :
    ∃ χ, Borel.weightSpace C q V χ ≠ ⊥ ∧
      ∀ p, Borel.weightSpace C q V (χ * rootShift C q (Pi.single p 1)) = ⊥ := by
  obtain ⟨htop, -, S, hS⟩ := hO
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ, Borel.weightSpace C q V χ ≠ ⊥ := by
    by_contra h
    push Not at h
    exact top_ne_bot (htop.symm.trans (iSup_eq_bot.2 h))
  have hinj : Function.Injective (rootShift C q) := fun μ ν h =>
    hC.toWeight_injective (funext fun i =>
      injective_zpow_iff_not_isOfFinOrder.2 (hq i) (congrFun h i))
  have hbound : ∀ t, ∃ b : ℤ, ∀ (μ : I → ℤ) (n : I → ℕ),
      χ₀ * rootShift C q μ = lowerWeight C q t n → ∑ i, μ i ≤ b := by
    intro t
    by_cases h : ∃ (μ : I → ℤ) (n : I → ℕ), χ₀ * rootShift C q μ = lowerWeight C q t n
    · obtain ⟨μ', n', h'⟩ := h
      refine ⟨∑ i, (μ' i + n' i), fun μ n h => ?_⟩
      have key : rootShift C q (μ + fun i => (n i : ℤ)) =
          rootShift C q (μ' + fun i => (n' i : ℤ)) := by
        have e : ∀ (μ : I → ℤ) (n : I → ℕ), χ₀ * rootShift C q μ = lowerWeight C q t n →
            χ₀ * rootShift C q (μ + fun i => (n i : ℤ)) = t := fun μ n h => by
          rw [rootShift_add, ← mul_assoc, h, lowerWeight, mul_assoc, ← rootShift_add,
            neg_add_cancel,
            show rootShift C q (0 : I → ℤ) = 1 from funext fun i => by
              simp [rootShift, C.toWeight_zero], mul_one]
        exact mul_left_cancel ((e μ n h).trans (e μ' n' h').symm)
      refine Finset.sum_le_sum fun i _ => ?_
      have := congrFun (hinj key) i
      simp only [Pi.add_apply] at this
      omega
    · exact ⟨0, fun μ n h' => absurd ⟨μ, n, h'⟩ h⟩
  choose b hb using hbound
  obtain ⟨m, ⟨μ, hμ, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ μ : I → ℤ,
      Borel.weightSpace C q V (χ₀ * rootShift C q μ) ≠ ⊥ ∧ ∑ i, μ i = z)
    ⟨∑ t ∈ S, |b t|, fun z ⟨μ, hμ, hz⟩ => by
      obtain ⟨t, ht, n, hn⟩ := hS _ hμ
      rw [← lowerWeight_eq_prod] at hn
      exact hz ▸ (hb t μ n hn).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun t _ => abs_nonneg (b t)) ht))⟩
    ⟨0, 0, by
      rwa [show rootShift C q (0 : I → ℤ) = 1 from funext fun i => by
        simp [rootShift, C.toWeight_zero], mul_one], by simp⟩
  refine ⟨_, hμ, fun p => ?_⟩
  by_contra hne
  rw [mul_assoc, ← rootShift_add] at hne
  have h := hmax _ ⟨μ + Pi.single p 1, hne, rfl⟩
  simp [Finset.sum_add_distrib] at h

variable (hB : BorelModes C q) (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hB hC hq

omit hC in
/-- **The ℓ-weight of a highest vector in category `O` is rational.** -/
theorem isRational_of_isCategoryO (hO : Borel.IsCategoryO C q V) {Ψ : I → PowerSeries ℂ} {v : V}
    (hv : IsHighestVector C q Ψ v) (h0 : v ≠ 0) : Borel.IsRationalLWeight Ψ := by
  have hπ := toLoop_cHalf_one C q
  intro i
  refine ⟨hv.constantCoeff_ne_zero hB h0 i, (exists_annihilator_coeff_iff (Ψ i)).1 ?_⟩
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hv.constantCoeff_ne_zero hB h0 i)
  have hω := hv.mem_weightSpace hB (ω := ω) fun i => rfl
  set W := Borel.weightSpace C q V (ω * rootShift C q (-Pi.single i 1))
  have : Module.Finite ℂ W := hO.2.1 _
  have hxm : ∀ t : ℕ, toLoop C q (x C q (-1) i ((t + 1 : ℕ) : ℤ)) ∈ borel C q := fun t =>
    hB.negative_le (Submodule.subset_span ⟨_, _, NegMonomial.gen i t⟩)
  let f : ℕ → W := fun t => ⟨(⟨_, hxm t⟩ : borel C q) • v, smul_mem_weightSpace (by
    simpa using map_x_mem_adWeight (toLoop C q) (-1) i ((t + 1 : ℕ) : ℤ)) hω⟩
  have hdep : ¬ LinearIndependent ℂ f := fun h => by
    have := h.finite
    exact not_finite ℕ
  rw [linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc, hne⟩ := hdep
  set p : ℂ[X] := ⟨AddMonoidAlgebra.ofCoeff c⟩
  have hcoeff : ∀ a, p.coeff a = c a := fun a => rfl
  have hsupp : p.support = c.support := rfl
  have hp : p ≠ 0 := fun h => hne (Finsupp.ext fun a => by rw [← hcoeff, h]; rfl)
  refine ⟨p * Polynomial.X, mul_ne_zero hp Polynomial.X_ne_zero, ?_⟩
  funext r
  rw [map_mul, aeval_X, End.mul_apply, aeval_shift_apply, Pi.zero_apply, Polynomial.sum_def]
  show ∑ a ∈ p.support, p.coeff a • PowerSeries.coeff (r + a + 1) (Ψ i) = 0
  have hδ : ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ ≠ 0 := inv_ne_zero <| by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hxx : ∀ a : ℕ, (⟨_, hB.x_mem i r⟩ : borel C q) • (f a : V) =
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ * PowerSeries.coeff (r + a + 1) (Ψ i)) • v := by
    intro a
    have e : (⟨_, hB.x_mem i r⟩ : borel C q) * ⟨_, hxm a⟩ -
        ⟨_, hxm a⟩ * (⟨_, hB.x_mem i r⟩ : borel C q) =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
          (⟨_, hB.phi_mem i (r + a + 1)⟩ : borel C q) := by
      refine Subtype.ext ?_
      have h := map_x_commutator hπ i (r : ℤ) ((a + 1 : ℕ) : ℤ)
      rw [show (r : ℤ) + ((a + 1 : ℕ) : ℤ) = ((r + a + 1 : ℕ) : ℤ) by push_cast; ring,
        phi_eq_zero i (s := -1) (n := ((r + a + 1 : ℕ) : ℤ)) (by simp; omega), map_zero,
        sub_zero] at h
      exact h
    have h := congrArg (· • v) e
    simp only [sub_smul, mul_smul, smul_assoc, hv.x_smul_eq_zero hB hq, smul_zero, sub_zero,
      hv.2] at h
    rw [← smul_smul]
    exact h
  have h1 : ∑ a ∈ c.support, c a • (f a : V) = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using congrArg Subtype.val hc
  have h2 := congrArg ((⟨_, hB.x_mem i r⟩ : borel C q) • ·) h1
  have hterm : ∀ a : ℕ, (⟨_, hB.x_mem i r⟩ : borel C q) • c a • (f a : V) =
      (c a * (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ *
        PowerSeries.coeff (r + a + 1) (Ψ i))) • v := fun a => by
    rw [smul_comm, hxx, smul_smul]
  rw [Finset.smul_sum, smul_zero, Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_smul] at h2
  have h3 := (smul_eq_zero.1 h2).resolve_right h0
  rw [← Finset.sum_congr rfl fun a _ =>
    (show ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ * (c a * PowerSeries.coeff (r + a + 1) (Ψ i))
      = c a * (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ *
        PowerSeries.coeff (r + a + 1) (Ψ i)) by ring), ← Finset.mul_sum] at h3
  simp only [smul_eq_mul, hcoeff, hsupp]
  exact (mul_eq_zero.1 h3).resolve_left hδ

/-- **A nonzero object of category `O` has a highest vector, of rational ℓ-weight.** -/
theorem exists_highest_of_isCategoryO [Nontrivial V] (hO : Borel.IsCategoryO C q V) :
    ∃ (Ψ : I → PowerSeries ℂ) (v : V), v ≠ 0 ∧ Borel.IsRationalLWeight Ψ ∧
      IsHighestVector C q Ψ v := by
  have hπ := toLoop_cHalf_one C q
  obtain ⟨χ, hχ, htop⟩ := exists_maximal_weight hC hq hO
  have : FiniteDimensional ℂ (Borel.weightSpace C q V χ) := hO.2.1 χ
  have hwt : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i (m : ℤ)) ∈
      adWeight C (qPow C q) (kImage (toLoop C q)) 0 := by
    intro i m
    rw [mem_adWeight]
    intro l
    rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val,
      ← phi_zero 1 l]
    exact map_phi_comm hπ _ _ _ _ _ _
  obtain ⟨v, hv, hv0, hev⟩ := exists_common_eigenvector
    (fun im : I × ℕ => Algebra.lsmul ℂ ℂ V (⟨_, hB.phi_mem im.1 im.2⟩ : borel C q))
    (fun a b => (show Commute (⟨_, hB.phi_mem a.1 a.2⟩ : borel C q) ⟨_, hB.phi_mem b.1 b.2⟩ from
      Subtype.ext (map_phi_comm hπ _ _ _ _ _ _)).map _) _ hχ fun im u hu => by
      have h := smul_mem_weightSpace (b := (⟨_, hB.phi_mem im.1 im.2⟩ : borel C q))
        (hwt im.1 im.2) hu
      rwa [show rootShift C q (0 : I → ℤ) = 1 from funext fun l => by
        simp [rootShift, C.toWeight_zero], mul_one] at h
  choose c hc using hev
  have hhigh : IsHighestVector C q (fun i => PowerSeries.mk fun m => c (i, m)) v := by
    refine ⟨fun p => (Submodule.mem_bot ℂ).1 ?_, fun i m h => ?_⟩
    · rw [← htop p]
      refine smul_mem_weightSpace (μ := Pi.single p 1) ?_ hv
      simpa [Borel.e] using map_x_mem_adWeight (toLoop C q) 1 p 0
    · rw [PowerSeries.coeff_mk]
      exact hc (i, m)
  exact ⟨_, v, hv0, isRational_of_isCategoryO hB hq hO hhigh hv0, hhigh⟩

end QuantumGroup.QuantumAffine.CategoryO
