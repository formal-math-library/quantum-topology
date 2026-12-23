/-
Alternatization, the projection to type `(0, k)`, and `∂̄` of alternating forms.
-/
import Canon.Lemmas.Manifold.Dolbeault.AntilinearPart
import Canon.Lemmas.RozanskyWitten.AntilinearCalculus
import Mathlib.GroupTheory.Perm.Fin

/-!
# Alternating forms of type `(0, k)`

* Alternatization kills a multilinear map that is symmetric in two arguments, and turns a
  permutation of the arguments into its sign.
* `∂̄` of a form of type `(0, k)` is the alternatized conjugate linear part of its derivative.
-/

open Complex (I)
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

section Alternatization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem alternatization_comp_perm (M N : ContinuousMultilinearMap ℝ (fun _ : ι => E) V)
    (σ : Equiv.Perm ι) (h : ∀ v, N v = M (v ∘ σ)) :
    ContinuousMultilinearMap.alternatization N =
      Equiv.Perm.sign σ • ContinuousMultilinearMap.alternatization M := by
  ext v
  rw [ContinuousAlternatingMap.smul_apply, ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulRight, map_mul, h, Function.comp_assoc, Equiv.Perm.coe_mul, smul_smul]
  rw [mul_comm (Equiv.Perm.sign τ) (Equiv.Perm.sign σ), ← mul_assoc, Int.units_mul_self, one_mul]

end Alternatization

variable {k : ℕ}

/-- The permutation of `Fin (k + 1)` that sends `0` to `i` and the others to the remaining
numbers permuted by `τ`. -/
def consPerm (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ)

theorem consPerm_zero (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) : consPerm i τ 0 = i := by
  simp [consPerm, Fin.cycleRange_symm_zero]

theorem consPerm_succ (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    consPerm i τ j.succ = i.succAbove (τ j) := by
  simp [consPerm, Fin.cycleRange_symm_succ]

theorem sign_consPerm (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (consPerm i τ) = (-1) ^ (i : ℕ) * Equiv.Perm.sign τ := by
  simp [consPerm, Fin.sign_cycleRange, Equiv.Perm.decomposeFin.symm_sign]

theorem consPerm_bijective :
    Function.Bijective fun p : Fin (k + 1) × Equiv.Perm (Fin k) => consPerm p.1 p.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rintro ⟨i, τ⟩ ⟨i', τ'⟩ h
  have h' : consPerm i τ = consPerm i' τ' := h
  have hi : i = i' := by rw [← consPerm_zero i τ, h', consPerm_zero]
  subst hi
  refine Prod.ext rfl (Equiv.ext fun j => Fin.succAbove_right_injective (p := i) ?_)
  rw [← consPerm_succ, h', consPerm_succ]

/-- Alternatizing in the last arguments and then in all gives the full alternatization. -/
theorem alternatizeUncurryFin_alternatization
    (L : E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V)
    (A : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V)
    (hA : ∀ u, A u = ContinuousMultilinearMap.alternatization (L u)) :
    ContinuousAlternatingMap.alternatizeUncurryFin A =
      ContinuousMultilinearMap.alternatization L.uncurryLeft := by
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousMultilinearMap.alternatization_apply_apply,
    ← Equiv.sum_comp (Equiv.ofBijective _ consPerm_bijective), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA, ContinuousMultilinearMap.alternatization_apply_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Equiv.ofBijective_apply, ContinuousLinearMap.uncurryLeft_apply, Function.comp_apply,
    consPerm_zero, sign_consPerm, Units.smul_def, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, mul_smul]
  congr 3
  funext j
  simp [Fin.removeNth, Fin.tail, consPerm_succ]

section AntilinearPart

/-- The type `(0, 1)` part of a one-form is its conjugate linear part. -/
theorem antilinearPart_ofSubsingleton (L : E →L[ℝ] V) :
    antilinearPart (ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1) L) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1) (conjLinearPart L) := by
  ext v
  rw [antilinearPart_apply]
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp [conjLinearPart_apply]

theorem sum_finset_eq_of_mem (i : Fin (k + 1)) (a b : V) :
    ∑ s : Finset (Fin (k + 1)), (if i ∈ s then b else a) = (2 : ℂ) ^ k • (a + b) := by
  have hinv : Function.Involutive fun s : Finset (Fin (k + 1)) => symmDiff s {i} := fun s => by
    simp
  have h : ∑ s : Finset (Fin (k + 1)), (if i ∈ s then b else a) =
      ∑ s : Finset (Fin (k + 1)), (if i ∈ s then a else b) := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases em (i ∈ s) with hi | hi <;> simp [hi, Finset.mem_symmDiff]
  have h2 : (2 : ℂ) • ∑ s : Finset (Fin (k + 1)), (if i ∈ s then b else a) =
      (2 : ℂ) • ((2 : ℂ) ^ k • (a + b)) := by
    rw [two_smul]
    nth_rewrite 2 [h]
    rw [← Finset.sum_add_distrib]
    have : ∀ s : Finset (Fin (k + 1)),
        (if i ∈ s then b else a) + (if i ∈ s then a else b) = a + b := fun s => by
      split_ifs <;> abel
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, smul_smul, ← pow_succ']
  exact smul_right_injective V (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- The type `(0, k + 1)` part of the alternatization of a map with values of type `(0, k)`. -/
theorem antilinearPart_alternatizeUncurryFin (L : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V)
    (hL : ∀ u, IsAntilinearForm (L u)) :
    antilinearPart (ContinuousAlternatingMap.alternatizeUncurryFin L) =
      ContinuousAlternatingMap.alternatizeUncurryFin (conjLinearPart L) := by
  ext v
  rw [antilinearPart_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ s : Finset (Fin (k + 1)),
      I ^ s.card • L (if i ∈ s then I • v i else v i)
        (i.removeNth fun l => if l ∈ s then I • v l else v l) =
      if i ∈ s then I • L (I • v i) (i.removeNth v) else L (v i) (i.removeNth v) := fun s => by
    have hv : (i.removeNth fun l => if l ∈ s then I • v l else v l) = fun l =>
        if l ∈ Finset.univ.filter (fun l => i.succAbove l ∈ s) then I • i.removeNth v l
        else i.removeNth v l := by
      funext l; simp [Fin.removeNth]
    have hc : s.card = (Finset.univ.filter fun l => i.succAbove l ∈ s).card +
        (if i ∈ s then 1 else 0) := by
      have e : s.erase i =
          (Finset.univ.filter fun l => i.succAbove l ∈ s).map
            ⟨i.succAbove, Fin.succAbove_right_injective⟩ := by
        ext l
        rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩ <;>
          simp [Fin.succAbove_ne]
      rcases em (i ∈ s) with hi | hi
      · rw [if_pos hi, ← Finset.card_erase_add_one hi, e, Finset.card_map]
      · have := congrArg Finset.card e
        rw [Finset.erase_eq_of_notMem hi, Finset.card_map] at this
        rw [if_neg hi, add_zero, this]
    rw [hv, (hL _).map_ite, hc, pow_add, smul_smul, mul_right_comm, ← mul_pow, mul_neg,
      Complex.I_mul_I, neg_neg, one_pow, one_mul]
    split_ifs <;> simp
  simp only [smul_comm (I ^ _) ((-1 : ℤ) ^ (i : ℕ)), key]
  rw [← Finset.smul_sum, ← Finset.smul_sum, sum_finset_eq_of_mem, conjLinearPart_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_comm ((-1 : ℤ) ^ (i : ℕ)), smul_smul, pow_succ,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
  rw [smul_comm]

end AntilinearPart

/-- The derivative of a map whose values near `z` are of type `(0, k)` has such values. -/
theorem isAntilinearForm_fderiv {F : E → E [⋀^Fin k]→L[ℝ] V} {z : E}
    (hF : ∀ᶠ y in 𝓝 z, IsAntilinearForm (F y)) (hd : DifferentiableAt ℝ F z) (u : E) :
    IsAntilinearForm (fderiv ℝ F z u) := by
  intro v j
  have hev : ∀ w : Fin k → E,
      HasFDerivAt (fun y => F y w)
        ((ContinuousAlternatingMap.apply ℝ E V w).comp (fderiv ℝ F z)) z := fun w =>
    (ContinuousAlternatingMap.apply ℝ E V w).hasFDerivAt.comp z hd.hasFDerivAt
  have h0 : (fun y => F y (Function.update v j (I • v j))) =ᶠ[𝓝 z] fun y => -(I • F y v) :=
    hF.mono fun y hy => hy v j
  have h1 := ((hev _).congr_of_eventuallyEq h0.symm).unique ((hev v).const_smul I).neg
  exact DFunLike.congr_fun h1 u

/-- `∂̄` of a form of type `(0, k)` in a chart. -/
theorem antilinearPart_extDeriv {F : E → E [⋀^Fin k]→L[ℝ] V} {z : E}
    (hF : ∀ᶠ y in 𝓝 z, IsAntilinearForm (F y)) (hd : DifferentiableAt ℝ F z) :
    antilinearPart (_root_.extDeriv F z) =
      ContinuousAlternatingMap.alternatizeUncurryFin (dbarAt F z) :=
  antilinearPart_alternatizeUncurryFin _ (isAntilinearForm_fderiv hF hd)

/-- `∂̄` of an alternatized family of multilinear maps of type `(0, k)`. -/
theorem antilinearPart_extDeriv_alternatization
    {M : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V}
    {F : E → E [⋀^Fin k]→L[ℝ] V} {z : E}
    (hFM : ∀ᶠ y in 𝓝 z, F y = ContinuousMultilinearMap.alternatization (M y))
    (hF : ∀ᶠ y in 𝓝 z, IsAntilinearForm (F y)) (hd : DifferentiableAt ℝ F z)
    (hM : DifferentiableAt ℝ M z) :
    antilinearPart (_root_.extDeriv F z) =
      ContinuousMultilinearMap.alternatization (dbarAt M z).uncurryLeft := by
  rw [antilinearPart_extDeriv hF hd]
  refine alternatizeUncurryFin_alternatization (dbarAt M z) _ fun u => ?_
  ext v
  have h1 : ∀ w : E, fderiv ℝ F z w v = ∑ σ : Equiv.Perm (Fin k),
      Equiv.Perm.sign σ • fderiv ℝ M z w (v ∘ σ) := fun w => by
    have h2 : (fun y => F y v) =ᶠ[𝓝 z]
        fun y => ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • M y (v ∘ σ) :=
      hFM.mono fun y hy => by
        simp only [hy, ContinuousMultilinearMap.alternatization_apply_apply]
    have h3 : HasFDerivAt (fun y => F y v)
        ((ContinuousAlternatingMap.apply ℝ E V v).comp (fderiv ℝ F z)) z :=
      (ContinuousAlternatingMap.apply ℝ E V v).hasFDerivAt.comp z hd.hasFDerivAt
    have h4 : HasFDerivAt (fun y => ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • M y (v ∘ σ))
        (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) V (v ∘ σ)).comp (fderiv ℝ M z))
        z := by
      refine HasFDerivAt.fun_sum fun σ _ => ?_
      exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) V (v ∘ σ)).hasFDerivAt.comp z
        hM.hasFDerivAt).const_smul (Equiv.Perm.sign σ : ℤ))
    have h5 := DFunLike.congr_fun ((h3.congr_of_eventuallyEq h2.symm).unique h4) w
    simpa [Units.smul_def] using h5
  simp only [dbarAt_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, h1, Finset.smul_sum,
    ← Finset.sum_add_distrib, smul_apply,
    add_apply, smul_add, Units.smul_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  match_scalars <;> (simp; ring)

end Manifold

end
