/-
Bounded multilinear maps on a dense subspace: extension and polarization.
-/
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Bounded multilinear maps on a dense subspace

A multilinear map on a dense subspace of a normed space with values in a Banach space which is
bounded by the product of the norms extends to a continuous multilinear map with the same bound.
A symmetric multilinear map which is bounded on the diagonal is bounded.

## Main results

* `FarTopology.InstantonClosed.norm_multilinear_le_of_dense`: a bound on a dense subspace is a
  bound on the norm.
* `FarTopology.InstantonClosed.exists_multilinear_extension`: the extension.
* `FarTopology.InstantonClosed.factorial_smul_eq_sum_diagonal`: the polarization identity.
* `FarTopology.InstantonClosed.exists_norm_le_of_diagonal`: polarization.
-/

open Set Function Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {V : Submodule ℝ X}

/-- A bound on the vectors of a dense subspace bounds a continuous multilinear map. -/
theorem norm_multilinear_le_of_dense (hV : Dense (V : Set X)) {n : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : Fin n → V, ‖Q fun i => (m i : X)‖ ≤ C * ∏ i, ‖m i‖) : ‖Q‖ ≤ C := by
  refine Q.opNorm_le_bound hC fun x => ?_
  refine (DenseRange.piMap fun _ : Fin n => hV.denseRange_val).induction_on x ?_ h
  exact isClosed_le Q.cont.norm (continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_apply i).norm))

/-- Continuous multilinear maps which agree on a dense subspace are equal. -/
theorem multilinear_ext_of_dense (hV : Dense (V : Set X)) {n : ℕ}
    {Q Q' : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y}
    (h : ∀ m : Fin n → V, Q (fun i => (m i : X)) = Q' fun i => (m i : X)) : Q = Q' :=
  ContinuousMultilinearMap.ext <| congrFun <|
    (DenseRange.piMap fun _ : Fin n => hV.denseRange_val).equalizer Q.cont Q'.cont (funext h)

/-- **Extension.**  A bounded multilinear map on a dense subspace extends with the same bound. -/
theorem exists_multilinear_extension [CompleteSpace Y] (hV : Dense (V : Set X)) {C : ℝ}
    (hC : 0 ≤ C) : ∀ {n : ℕ} (q : MultilinearMap ℝ (fun _ : Fin n => V) Y),
      (∀ m, ‖q m‖ ≤ C * ∏ i, ‖m i‖) →
      ∃ Q : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y, ∀ m : Fin n → V,
        Q (fun i => (m i : X)) = q m := by
  intro n
  induction n generalizing C with
  | zero =>
    exact fun q _ => ⟨ContinuousMultilinearMap.uncurry0 ℝ _ (q Fin.elim0), fun m =>
      congrArg q (funext fun i => i.elim0)⟩
  | succ n ih =>
    intro q hq
    have hcons : ∀ (v : V) (m : Fin n → V), ∏ i, ‖Fin.cons (α := fun _ => V) v m i‖ =
        ‖v‖ * ∏ i, ‖m i‖ := fun v m => by simp [Fin.prod_univ_succ]
    have hb : ∀ (v : V) (m : Fin n → V), ‖q.curryLeft v m‖ ≤ C * ‖v‖ * ∏ i, ‖m i‖ := fun v m =>
      (hq _).trans_eq (by rw [hcons, mul_assoc])
    choose T hT using fun v : V => ih (C := C * ‖v‖) (mul_nonneg hC (norm_nonneg v))
      (q.curryLeft v) (hb v)
    let f : V →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y :=
      { toFun := T
        map_add' := fun v w => multilinear_ext_of_dense hV fun m => by
          rw [hT, map_add, add_apply, add_apply, hT, hT]
        map_smul' := fun c v => multilinear_ext_of_dense hV fun m => by
          rw [hT, map_smul, smul_apply, smul_apply, hT,
            RingHom.id_apply] }
    have hf : ∀ v : V, ‖f v‖ ≤ C * ‖v‖ := fun v =>
      norm_multilinear_le_of_dense hV (T v) (mul_nonneg hC (norm_nonneg v)) fun m => by
        rw [hT]
        exact hb v m
    let g := (f.mkContinuous C hf).extend V.subtypeL
    have hg : ∀ v : V, g v = T v := fun v =>
      ContinuousLinearMap.extend_eq (f.mkContinuous C hf)
        (hV.denseRange_val) (isUniformInducing_val (V : Set X)) v
    refine ⟨g.uncurryLeft, fun m => ?_⟩
    rw [ContinuousLinearMap.uncurryLeft_apply, hg]
    exact (hT (m 0) (Fin.tail m)).trans (by
      rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail])

/-- The alternating sum over the sets that contain a given set vanishes unless that is all. -/
theorem sum_filter_subset_neg_one_pow {n : ℕ} (T : Finset (Fin n)) :
    (∑ S ∈ Finset.univ.filter (T ⊆ ·), (-1 : ℝ) ^ (n - S.card)) =
      if T = Finset.univ then 1 else 0 := by
  classical
  have h : (∑ S ∈ Finset.univ.filter (T ⊆ ·), (-1 : ℝ) ^ (n - S.card)) =
      ∑ R ∈ Tᶜ.powerset, (-1 : ℝ) ^ R.card := by
    refine Finset.sum_nbij' (fun S => Sᶜ) (fun R => Rᶜ) ?_ ?_ (fun S _ => compl_compl S)
      (fun R _ => compl_compl R) fun S _ => by rw [Finset.card_compl, Fintype.card_fin]
    · exact fun S hS => Finset.mem_powerset.2
        (Finset.compl_subset_compl.2 (Finset.mem_filter.1 hS).2)
    · exact fun R hR => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.subset_compl_comm.1 (Finset.mem_powerset.1 hR)⟩
  have h2 : (∑ R ∈ Tᶜ.powerset, (-1 : ℤ) ^ R.card) = if Tᶜ = ∅ then 1 else 0 :=
    Finset.sum_powerset_neg_one_pow_card
  rw [h]
  have h3 : (∑ R ∈ Tᶜ.powerset, (-1 : ℝ) ^ R.card) =
      ((∑ R ∈ Tᶜ.powerset, (-1 : ℤ) ^ R.card : ℤ) : ℝ) := by push_cast; rfl
  rw [h3, h2]
  by_cases hT : T = Finset.univ <;> simp [hT, Finset.compl_eq_empty_iff]

/-- **The polarization identity.**  A symmetric multilinear map is a combination of its values on
the diagonal. -/
theorem factorial_smul_eq_sum_diagonal {U Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z]
    [Module ℝ Z] {n : ℕ} (q : MultilinearMap ℝ (fun _ : Fin n => U) Z)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) m, q (fun i => m (σ i)) = q m) (m : Fin n → U) :
    (n.factorial : ℝ) • q m =
      ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) • q fun _ => ∑ i ∈ S, m i := by
  classical
  calc (n.factorial : ℝ) • q m
      = ∑ r ∈ Finset.univ.filter fun r : Fin n → Fin n => Bijective r, q fun i => m (r i) := by
        rw [Finset.sum_congr rfl fun r hr => hsymm
          (Equiv.ofBijective r (Finset.mem_filter.1 hr).2) m, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ]
        congr 2
        rw [← Fintype.card_subtype, Fintype.card_congr
          { toFun := fun r : {r : Fin n → Fin n // Bijective r} => Equiv.ofBijective r.1 r.2
            invFun := fun σ => ⟨σ, σ.bijective⟩
            left_inv := fun r => rfl
            right_inv := fun σ => Equiv.ext fun i => rfl },
          Fintype.card_perm, Fintype.card_fin]
    _ = ∑ r : Fin n → Fin n, (∑ S ∈ Finset.univ.filter (Finset.univ.image r ⊆ ·),
          (-1 : ℝ) ^ (n - S.card)) • q fun i => m (r i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hiff : Bijective r ↔ Finset.univ.image r = Finset.univ := by
          rw [← Finite.surjective_iff_bijective]
          simp [Finset.eq_univ_iff_forall, Surjective]
        rw [sum_filter_subset_neg_one_pow]
        by_cases hr : Bijective r
        · rw [if_pos hr, if_pos (hiff.1 hr), one_smul]
        · rw [if_neg hr, if_neg (mt hiff.2 hr), zero_smul]
    _ = _ := by
        simp only [MultilinearMap.map_sum_finset, Finset.smul_sum, Finset.sum_smul]
        rw [Finset.sum_comm' (t' := Finset.univ)
          (s' := fun S => Fintype.piFinset fun _ : Fin n => S)]
        intro r S
        simp [Finset.subset_iff, Fintype.mem_piFinset]

/-- **Polarization.**  A symmetric multilinear map bounded on the diagonal of the unit ball is
bounded, with a factor which depends only on the number of variables. -/
theorem exists_norm_le_of_diagonal (n : ℕ) : ∃ c, 0 ≤ c ∧ ∀ {U Z : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : MultilinearMap ℝ (fun _ : Fin n => U) Z) (C : ℝ),
      (∀ (σ : Equiv.Perm (Fin n)) m, q (fun i => m (σ i)) = q m) →
      (∀ b : U, ‖b‖ ≤ 1 → ‖q fun _ => b‖ ≤ C) → ∀ m, ‖q m‖ ≤ c * C * ∏ i, ‖m i‖ := by
  classical
  refine ⟨2 ^ n * (n + 1 : ℝ) ^ n / n.factorial, by positivity, ?_⟩
  intro U Z _ _ _ _ q C hsymm hdiag m
  have hC : 0 ≤ C := (norm_nonneg _).trans (hdiag 0 (by simp))
  -- unit vectors suffice
  have hunit : ∀ m : Fin n → U, (∀ i, ‖m i‖ ≤ 1) →
      ‖q m‖ ≤ 2 ^ n * (n + 1 : ℝ) ^ n / n.factorial * C := by
    intro m hm
    have hS : ∀ S : Finset (Fin n), ‖q fun _ => ∑ i ∈ S, m i‖ ≤ (n + 1 : ℝ) ^ n * C := fun S => by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have h1 : ‖(n + 1 : ℝ)⁻¹ • ∑ i ∈ S, m i‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.le, inv_mul_le_iff₀ hn, mul_one]
        calc ‖∑ i ∈ S, m i‖ ≤ ∑ i ∈ S, ‖m i‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hm i
          _ ≤ (n + 1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (S.card_le_univ.trans (by simp))
      have h2 : (fun _ : Fin n => ∑ i ∈ S, m i) =
          fun _ : Fin n => (n + 1 : ℝ) • ((n + 1 : ℝ)⁻¹ • ∑ i ∈ S, m i) := by
        rw [smul_inv_smul₀ hn.ne']
      rw [h2, MultilinearMap.map_smul_univ, norm_smul, norm_prod]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.norm_of_nonneg hn.le]
      exact mul_le_mul_of_nonneg_left (hdiag _ h1) (by positivity)
    have h := congrArg norm (factorial_smul_eq_sum_diagonal q hsymm m)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ‖q m‖, h]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => (n + 1 : ℝ) ^ n * C) fun S _ => ?_).trans_eq ?_)
    · rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hS S
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  by_cases h0 : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [MultilinearMap.map_coord_zero q i hi, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hC) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · push Not at h0
    have h2 : m = fun i => ‖m i‖ • (‖m i‖⁻¹ • m i) :=
      funext fun i => (smul_inv_smul₀ (norm_ne_zero_iff.2 (h0 i)) (m i)).symm
    rw [h2, MultilinearMap.map_smul_univ, norm_smul, norm_prod, ← h2, mul_comm]
    simp only [norm_norm]
    refine mul_le_mul_of_nonneg_right (hunit _ fun i => ?_)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]

end FarTopology.InstantonClosed
