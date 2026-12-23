/-
The component of type `(0, k)` of an alternating form.
-/
import Canon.Lemmas.Manifold.Dolbeault.Wedge
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Forms of type `(0, k)` at a point

The projection `Manifold.antilinearPart` is idempotent with the forms of type `(0, k)` as its
image, it is multiplicative for the wedge product and natural in complex linear maps.  Forms of type
`(0, k)` vanish above the complex dimension.
-/

open scoped symmDiff
open Complex (I)

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {k p q : ℕ}

/-- A form of type `(0, k)` with some arguments multiplied by `i`. -/
theorem IsAntilinearForm.map_ite {η : E [⋀^Fin k]→L[ℝ] V} (h : IsAntilinearForm η)
    (v : Fin k → E) (s : Finset (Fin k)) :
    η (fun i => if i ∈ s then I • v i else v i) = (-I) ^ s.card • η v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have e : (fun i => if i ∈ insert a s then I • v i else v i) =
        Function.update (fun i => if i ∈ s then I • v i else v i) a
          (I • (fun i => if i ∈ s then I • v i else v i) a) := by
      funext i
      rcases eq_or_ne i a with rfl | hi <;> simp [*]
    rw [e, h, ih, Finset.card_insert_of_notMem ha, pow_succ', mul_smul, neg_smul]

/-- The projection fixes the forms of type `(0, k)`. -/
theorem IsAntilinearForm.antilinearPart_eq {η : E [⋀^Fin k]→L[ℝ] V} (h : IsAntilinearForm η) :
    antilinearPart η = η := by
  ext v
  rw [antilinearPart_apply]
  simp only [h.map_ite, smul_smul, ← mul_pow]
  rw [← Finset.sum_smul, smul_smul]
  simp

/-- The projection has values of type `(0, k)`. -/
theorem isAntilinearForm_antilinearPart (η : E [⋀^Fin k]→L[ℝ] V) :
    IsAntilinearForm (antilinearPart η) := by
  intro v j
  rw [antilinearPart_apply, antilinearPart_apply, smul_comm I, ← smul_neg]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_bijective (fun s => s ∆ {j}) (Function.Involutive.bijective fun s => by
    simp) _ _ fun s => ?_
  by_cases hj : j ∈ s
  · have e1 : s ∆ {j} = s.erase j := by ext i; simp [Finset.mem_symmDiff]; grind
    have e2 : (fun i => if i ∈ s then I • Function.update v j (I • v j) i
        else Function.update v j (I • v j) i) =
        Function.update (fun i => if i ∈ s.erase j then I • v i else v i) j
          ((-1 : ℝ) • (fun i => if i ∈ s.erase j then I • v i else v i) j) := by
      funext i
      rcases eq_or_ne i j with rfl | hi <;> simp [*, smul_smul]
    have h3 : η (fun i => if i ∈ s then I • Function.update v j (I • v j) i
        else Function.update v j (I • v j) i) =
        -η (fun i => if i ∈ s.erase j then I • v i else v i) := by
      rw [e2, η.map_update_smul, Function.update_eq_self, neg_one_smul]
    rw [h3, e1, ← Finset.card_erase_add_one hj, pow_succ', mul_smul, smul_neg, smul_neg]
  · have e1 : s ∆ {j} = insert j s := by ext i; simp [Finset.mem_symmDiff]; grind
    have e2 : (fun i => if i ∈ s then I • Function.update v j (I • v j) i
        else Function.update v j (I • v j) i) =
        fun i => if i ∈ insert j s then I • v i else v i := by
      funext i
      rcases eq_or_ne i j with rfl | hi <;> simp [*]
    rw [e2, e1, Finset.card_insert_of_notMem hj, pow_succ', smul_smul, ← neg_smul, ← mul_assoc,
      Complex.I_mul_I, neg_mul, one_mul, neg_neg]

/-- A form of type `(0, k)` pulled back by a complex linear map is of type `(0, k)`. -/
theorem IsAntilinearForm.compContinuousLinearMap {η : E [⋀^Fin k]→L[ℝ] V}
    (h : IsAntilinearForm η) (L : F →L[ℂ] E) :
    IsAntilinearForm (η.compContinuousLinearMap (L.restrictScalars ℝ)) := fun v j => by
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [← h _ j]
  congr 1
  funext i
  rcases eq_or_ne i j with rfl | hi <;> simp [*]

/-- The projection commutes with the pullback by a complex linear map. -/
theorem antilinearPart_compContinuousLinearMap (η : E [⋀^Fin k]→L[ℝ] V) (L : F →L[ℂ] E) :
    antilinearPart (η.compContinuousLinearMap (L.restrictScalars ℝ)) =
      (antilinearPart η).compContinuousLinearMap (L.restrictScalars ℝ) := by
  ext v
  simp only [antilinearPart_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  funext i
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', apply_ite L, map_smul]

/-- The projection is multiplicative for the wedge product. -/
theorem antilinearPart_wedgeAt (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    antilinearPart (wedgeAt a b) = wedgeAt (antilinearPart a) (antilinearPart b) := by
  ext v
  simp only [antilinearPart_apply, wedgeAt_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv.trans σ
  refine (Fintype.sum_equiv ((Finset.sumEquiv.toEquiv.symm).trans (Equiv.finsetCongr e)) _ _
    fun st => ?_).symm
  obtain ⟨s, t⟩ := st
  have hL : ∀ i, σ (Fin.castAdd q i) ∈
      ((Finset.sumEquiv.toEquiv.symm).trans (Equiv.finsetCongr e)) (s, t) ↔ i ∈ s := fun i => by
    rw [Equiv.trans_apply, Equiv.finsetCongr_apply, ← finSumFinEquiv_apply_left,
      show σ (finSumFinEquiv (Sum.inl i)) = e.toEmbedding (Sum.inl i) from rfl, Finset.mem_map']
    simp
  have hR : ∀ i, σ (Fin.natAdd p i) ∈
      ((Finset.sumEquiv.toEquiv.symm).trans (Equiv.finsetCongr e)) (s, t) ↔ i ∈ t := fun i => by
    rw [Equiv.trans_apply, Equiv.finsetCongr_apply, ← finSumFinEquiv_apply_right,
      show σ (finSumFinEquiv (Sum.inr i)) = e.toEmbedding (Sum.inr i) from rfl, Finset.mem_map']
    simp
  have hc : (((Finset.sumEquiv.toEquiv.symm).trans (Equiv.finsetCongr e)) (s, t)).card =
      s.card + t.card := by
    rw [Equiv.trans_apply, Equiv.finsetCongr_apply, Finset.card_map]
    exact Finset.card_disjSum s t
  simp only [Function.comp_def, hL, hR, hc, pow_add, mul_inv]
  ring

/-- The wedge product of forms of types `(0, p)` and `(0, q)` is of type `(0, p + q)`. -/
theorem IsAntilinearForm.wedgeAt {a : E [⋀^Fin p]→L[ℝ] ℂ} {b : E [⋀^Fin q]→L[ℝ] ℂ}
    (ha : IsAntilinearForm a) (hb : IsAntilinearForm b) : IsAntilinearForm (wedgeAt a b) := by
  rw [← ha.antilinearPart_eq, ← hb.antilinearPart_eq, ← antilinearPart_wedgeAt]
  exact isAntilinearForm_antilinearPart _

/-- Forms of type `(0, k)` vanish for `k` above the complex dimension. -/
theorem IsAntilinearForm.eq_zero_of_finrank_lt [FiniteDimensional ℂ E]
    {η : E [⋀^Fin k]→L[ℝ] ℂ} (h : IsAntilinearForm η) (hk : Module.finrank ℂ E < k) : η = 0 := by
  let g : E [⋀^Fin k]→ₗ[ℂ] ℂ :=
    { toFun := fun v => starRingEnd ℂ (η v)
      map_update_add' := fun {inst} v i x y => by
        cases Subsingleton.elim inst (inferInstance : DecidableEq (Fin k))
        rw [η.map_update_add, map_add]
      map_update_smul' := fun {inst} v i c x => by
        cases Subsingleton.elim inst (inferInstance : DecidableEq (Fin k))
        have hI : η (Function.update v i (I • x)) = -(I • η (Function.update v i x)) := by
          have := h (Function.update v i x) i
          rw [Function.update_self] at this
          convert this using 2
          all_goals funext l; rcases eq_or_ne l i with rfl | hl <;> simp [*]
        have e : c • x = c.re • x + c.im • I • x := by
          rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
        rw [e, η.map_update_add, η.map_update_smul, η.map_update_smul, hI]
        simp only [Complex.real_smul, smul_eq_mul, map_add, map_mul, map_neg, Complex.conj_ofReal,
          Complex.conj_I]
        conv_rhs => rw [← Complex.re_add_im c]
        ring
      map_eq_zero_of_eq' := fun v i j hv hij => by rw [η.map_eq_zero_of_eq v hv hij, map_zero] }
  ext v
  have hdep : ¬LinearIndependent ℂ v := fun hl => by
    have := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  have := g.map_linearDependent v hdep
  exact star_eq_zero.1 this

end Manifold
