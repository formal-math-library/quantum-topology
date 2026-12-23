/-
Rigid normalised representations have bounded entries.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RigidHolonomy.Words
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RootBound.Overdetermined

/-!
# Rigid representations with parabolic conditions

Let `n` matrices of determinant one satisfy relators up to sign, send some words to elements with
diagonal sum `±2`, one of them to `±!![1, 1; 0, 1]`, and let one generator have upper left entry
zero and lower left entry not zero.  If every cocycle without class at these words is a coboundary,
the Jacobian of these equations has no kernel, so the entries, and the inverses of integer
polynomials in them and their conjugates that do not vanish, are bounded by a tower of height three
in the number of generators and the lengths of the words.

## Main results

* `LowDimensionalTopology.RigidHolonomy.norm_le_of_rigid`
-/

open MvPolynomial LowDimensionalTopology.RootBound TrivSqZeroExt
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.RigidHolonomy

variable {n : ℕ} {ι : Type*}

/-- The equations of a word with known integer value keep it to first order. -/
private theorem aeval_tangent_eq_intCast {σ : Type*} [Fintype σ] {x v : σ → ℂ} {K : ℕ}
    (hv : ∀ p : MvPolynomial σ ℤ, IsSized p (2 * K + 4) (2 ^ (2 * K + 4)) →
      MvPolynomial.aeval x p = 0 → ∑ i, MvPolynomial.aeval x (pderiv i p) * v i = 0)
    {p : MvPolynomial σ ℤ} {c : ℤ} (hp : IsSized p (K + 2) (2 ^ (K + 2))) (hc : c.natAbs ≤ 2)
    (hpx : MvPolynomial.aeval x p = c) :
    (MvPolynomial.aeval (fun i => (inl (x i) + inr (v i) : DualNumber ℂ)) p).fst = c ∧
      (MvPolynomial.aeval (fun i => (inl (x i) + inr (v i) : DualNumber ℂ)) p).snd = 0 := by
  refine ⟨(aeval_tangent x v p).1.trans hpx, (aeval_tangent x v p).2.trans ?_⟩
  have hsz : IsSized (p - C c) (2 * K + 4) (2 ^ (2 * K + 4)) := by
    refine ((hp.sub ((IsSized.const c).mono (Nat.zero_le _) hc))).mono (by omega) ?_
    calc 2 ^ (K + 2) + 2 ≤ 2 ^ (K + 3) := by
          have : 2 ≤ 2 ^ (K + 2) := Nat.le_self_pow (by omega) 2
          rw [pow_succ 2 (K + 2)]
          omega
      _ ≤ 2 ^ (2 * K + 4) := Nat.pow_le_pow_right two_pos (by omega)
  simpa using hv (p - C c) hsz (by simp [hpx])

/-- **Rigid normalised representations are bounded.** -/
theorem norm_le_of_rigid {K : ℕ} (A : Fin n → SL(2, ℂ)) (R : Set (FreeGroup (Fin n)))
    (hRK : ∀ r ∈ R, r.toWord.length ≤ K)
    (hR : ∀ r ∈ R, FreeGroup.lift A r = 1 ∨ FreeGroup.lift A r = -1)
    (μ : ι → FreeGroup (Fin n)) (hμK : ∀ i, (μ i).toWord.length ≤ K)
    (hμ : ∀ i, ∃ c : ℤ, c.natAbs ≤ 2 ∧
      (FreeGroup.lift A (μ i)) 0 0 + (FreeGroup.lift A (μ i)) 1 1 = c)
    (i₀ : ι) (hi₀ : (FreeGroup.lift A (μ i₀)).1 = !![1, 1; 0, 1] ∨
      (FreeGroup.lift A (μ i₀)).1 = -!![1, 1; 0, 1])
    (j₀ : Fin n) (h00 : A j₀ 0 0 = 0) (h10 : A j₀ 1 0 ≠ 0)
    (hrigid : ∀ κ : FreeGroup (Fin n) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ u w, κ (u * w) =
        κ u + (FreeGroup.lift A u).1 * κ w * (FreeGroup.lift A u)⁻¹.1) →
      (∀ u, κ u 0 0 + κ u 1 1 = 0) → (∀ u ∈ Subgroup.normalClosure R, κ u = 0) →
      (∀ i, (κ (μ i) * (FreeGroup.lift A (μ i)).1) 0 0 +
        (κ (μ i) * (FreeGroup.lift A (μ i)).1) 1 1 = 0) →
      ∃ C, ∀ u, κ u = C - (FreeGroup.lift A u).1 * C * (FreeGroup.lift A u)⁻¹.1) :
    (∀ j a b, ‖A j a b‖ ≤ Diagram.iteratedExp 3 (8 * (8 * n + (2 * K + 4) + 1))) ∧
      ∀ q : MvPolynomial ((Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2 × Fin 2)) ℤ,
        IsSized q (2 * K + 4) (2 ^ (2 * K + 4)) →
        MvPolynomial.aeval (Sum.elim (fun k => A k.1 k.2.1 k.2.2)
          fun k => starRingEnd ℂ (A k.1 k.2.1 k.2.2)) q ≠ 0 →
        ‖MvPolynomial.aeval (Sum.elim (fun k => A k.1 k.2.1 k.2.2)
          fun k => starRingEnd ℂ (A k.1 k.2.1 k.2.2)) q‖⁻¹ ≤
            Diagram.iteratedExp 3 (8 * (8 * n + (2 * K + 4) + 1)) := by
  classical
  set x : Fin n × Fin 2 × Fin 2 → ℂ := fun k => A k.1 k.2.1 k.2.2 with hx
  suffices hinj : ∀ v : Fin n × Fin 2 × Fin 2 → ℂ,
      (∀ p : MvPolynomial (Fin n × Fin 2 × Fin 2) ℤ, IsSized p (2 * K + 4) (2 ^ (2 * K + 4)) →
        MvPolynomial.aeval x p = 0 → ∑ i, MvPolynomial.aeval x (pderiv i p) * v i = 0) → v = 0 by
    have hcard : 2 * Fintype.card (Fin n × Fin 2 × Fin 2) = 8 * n := by
      simp [Fintype.card_prod]
      ring
    have h := norm_le_of_injective (K := 2 * K + 4) (by omega)
      (f := fun p : {p : MvPolynomial (Fin n × Fin 2 × Fin 2) ℤ //
        IsSized p (2 * K + 4) (2 ^ (2 * K + 4)) ∧ MvPolynomial.aeval x p = 0} => p.1)
      (fun p => p.2.1) (fun p => p.2.2) fun v hv =>
        hinj v fun p hp hpx => hv ⟨p, hp, hpx⟩
    rw [hcard] at h
    exact ⟨fun j a b => h.1 (j, a, b), h.2⟩
  intro v hv
  have key := @aeval_tangent_eq_intCast _ _ x v K hv
  set z : Fin n × Fin 2 × Fin 2 → DualNumber ℂ := fun i => inl (x i) + inr (v i) with hz
  have hpow : 2 ^ K ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right two_pos (by omega)
  have hdet : ∀ j, (Matrix.of fun a b => z (j, a, b)).det = 1 := fun j => by
    obtain ⟨h1, h2⟩ := key (p := (generic j).det) (c := 1) (by
        rw [Matrix.det_fin_two]
        refine (((IsSized.var _).mul (IsSized.var _)).sub
          ((IsSized.var _).mul (IsSized.var _))).mono (by omega) ?_
        calc 1 * 1 + 1 * 1 = 2 ^ 1 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega))
      (by norm_num) (by
        rw [AlgHom.map_det, show (MvPolynomial.aeval x).mapMatrix (generic j) = (A j).1 from
          Matrix.ext fun a b => by simp [generic, hx], Matrix.SpecialLinearGroup.det_coe]
        simp)
    rw [AlgHom.map_det, show (MvPolynomial.aeval z).mapMatrix (generic j) =
      Matrix.of (fun a b => z (j, a, b)) from Matrix.ext fun a b => by simp [generic]] at h1 h2
    exact TrivSqZeroExt.ext (by simpa using h1) (by simpa using h2)
  let A' : Fin n → Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℂ) := fun j => ⟨_, hdet j⟩
  set M : FreeGroup (Fin n) → Matrix (Fin 2) (Fin 2) ℂ := fun u => (FreeGroup.lift A u).1 with hM
  set Φ := FreeGroup.lift A' with hΦ
  let D : FreeGroup (Fin n) → Matrix (Fin 2) (Fin 2) ℂ := fun u =>
    Matrix.of fun a b => ((Φ u) a b).snd
  have hword : ∀ u a b, MvPolynomial.aeval z (word u a b) = (Φ u) a b := fun u a b =>
    map_word A' (fun _ _ _ => rfl) u a b
  have hxword : ∀ u a b, MvPolynomial.aeval x (word u a b) = M u a b := fun u a b =>
    map_word A (fun _ _ _ => rfl) u a b
  have hfst : ∀ u a b, ((Φ u) a b).fst = M u a b := fun u a b => by
    rw [← hword, ← hxword]
    exact (aeval_tangent x v _).1
  have hint : ∀ (u : FreeGroup (Fin n)) (a b : Fin 2) (c : ℤ), u.toWord.length ≤ K →
      c.natAbs ≤ 2 → M u a b = c → ((Φ u) a b).fst = c ∧ ((Φ u) a b).snd = 0 := by
    intro u a b c hu hc huc
    rw [← hword]
    exact key ((isSized_word u hu a b).mono (by omega) hpow) hc (by rw [hxword, huc])
  have hmul : ∀ u w, D (u * w) = D u * M w + M u * D w := fun u w => by
    ext a b
    simp only [D, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.of_apply, Matrix.mul_apply,
      Matrix.add_apply, Fin.sum_univ_two, snd_add, DualNumber.snd_mul, hfst]
    ring
  have hinv : ∀ u, M u * (FreeGroup.lift A u)⁻¹.1 = 1 := fun u => by
    rw [hM, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hinv' : ∀ u, (FreeGroup.lift A u)⁻¹.1 * M u = 1 := fun u => by
    rw [hM, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  let κ : FreeGroup (Fin n) → Matrix (Fin 2) (Fin 2) ℂ := fun u =>
    D u * (FreeGroup.lift A u)⁻¹.1
  have hκD : ∀ u, κ u * M u = D u := fun u => by
    simp only [κ, Matrix.mul_assoc, hinv', Matrix.mul_one]
  have hκ : ∀ u w, κ (u * w) = κ u + M u * κ w * (FreeGroup.lift A u)⁻¹.1 := fun u w => by
    simp only [κ, hmul, map_mul, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (M w), hinv, Matrix.one_mul]
  have hκ0 : ∀ u, κ u 0 0 + κ u 1 1 = 0 := fun u => by
    have h := congrArg TrivSqZeroExt.snd (Φ u).det_coe
    rw [Matrix.det_fin_two] at h
    simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, hfst, snd_one] at h
    simp only [κ, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, D, hM] at h ⊢
    linear_combination h
  let P : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℂ)) :=
    { carrier := {g | g = 1 ∨ g = -1}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have hP : P.Normal := ⟨by rintro a (rfl | rfl) g <;> [left; right] <;> simp⟩
  have hsub : Subgroup.normalClosure R ≤ P.comap Φ := by
    refine Subgroup.normalClosure_le_normal fun r hr => ?_
    rcases hR r hr with h | h
    · refine Or.inl (Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_)
      obtain ⟨h1, h2⟩ := hint r a b (if a = b then 1 else 0) (hRK r hr) (by split_ifs <;> simp)
        (by rw [hM]; simp only [h]; fin_cases a <;> fin_cases b <;> simp)
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [h1]; fin_cases a <;> fin_cases b <;> simp
      · rw [h2]; fin_cases a <;> fin_cases b <;> simp
    · refine Or.inr (Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_)
      obtain ⟨h1, h2⟩ := hint r a b (if a = b then -1 else 0) (hRK r hr) (by split_ifs <;> simp)
        (by rw [hM]; simp only [h]; fin_cases a <;> fin_cases b <;> simp)
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [h1]; fin_cases a <;> fin_cases b <;> simp
      · rw [h2]; fin_cases a <;> fin_cases b <;> simp
  have hκR : ∀ u ∈ Subgroup.normalClosure R, κ u = 0 := fun u hu => by
    have hD : D u = 0 := by
      ext a b
      rcases hsub hu with h | h <;> simp only [D, Matrix.of_apply, h] <;>
        fin_cases a <;> fin_cases b <;> simp
    simp [κ, hD]
  have hκμ : ∀ i, (κ (μ i) * M (μ i)) 0 0 + (κ (μ i) * M (μ i)) 1 1 = 0 := fun i => by
    obtain ⟨c, hc, hcμ⟩ := hμ i
    have h := (key (p := word (μ i) 0 0 + word (μ i) 1 1) (c := c)
      (((isSized_word _ (hμK i) 0 0).add (isSized_word _ (hμK i) 1 1)).mono (by omega) (by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right two_pos (by omega))) hc
      (by rw [map_add, hxword, hxword]; exact hcμ)).2
    rw [map_add, snd_add, hword, hword] at h
    rw [hκD]
    exact h
  obtain ⟨C, hC⟩ := hrigid κ hκ hκ0 hκR hκμ
  have hD : ∀ u, D u = C * M u - M u * C := fun u => by
    rw [← hκD, hC, Matrix.sub_mul, Matrix.mul_assoc _ (FreeGroup.lift A u)⁻¹.1, hinv',
      Matrix.mul_one]
  -- the translation kills the coboundary up to the upper right entry
  have hμ0 : D (μ i₀) = 0 := by
    ext a b
    rcases hi₀ with h | h
    · obtain ⟨-, h2⟩ := hint (μ i₀) a b (if a = 1 ∧ b = 0 then 0 else 1) (hμK i₀)
        (by split_ifs <;> simp) (by rw [hM]; simp only [h]; fin_cases a <;> fin_cases b <;> simp)
      exact h2
    · obtain ⟨-, h2⟩ := hint (μ i₀) a b (if a = 1 ∧ b = 0 then 0 else -1) (hμK i₀)
        (by split_ifs <;> simp) (by rw [hM]; simp only [h]; fin_cases a <;> fin_cases b <;> simp)
      exact h2
  obtain ⟨hC10, hC00⟩ : C 1 0 = 0 ∧ C 0 0 = C 1 1 := by
    have h := (hD (μ i₀)).symm.trans hμ0
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 0) 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e0 e1
    rcases hi₀ with h' | h' <;>
      simp only [hM, h', Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1 <;>
      constructor <;> first
        | linear_combination e0
        | linear_combination -e0
        | linear_combination e1
        | linear_combination -e1
  have hv0 : v (j₀, 0, 0) = 0 := by
    have h := hv (X (j₀, 0, 0)) ((IsSized.var _).mono (by omega) Nat.one_le_two_pow)
      (by simp [hx, h00])
    simpa [pderiv_X, Pi.single_apply, apply_ite] using h
  have hDgen : ∀ j a b, D (FreeGroup.of j) a b = v (j, a, b) := fun j a b => by
    show ((Φ (FreeGroup.of j)) a b).snd = _
    rw [hΦ, FreeGroup.lift_apply_of]
    show (inl (x (j, a, b)) + inr (v (j, a, b)) : DualNumber ℂ).snd = _
    rw [snd_add, snd_inl, snd_inr, zero_add]
  have hC01 : C 0 1 = 0 := by
    have h := hDgen j₀ 0 0
    rw [hD, hv0] at h
    simp [hM, Matrix.mul_apply, Fin.sum_univ_two, hC10, h00] at h
    tauto
  funext ⟨j, a, b⟩
  rw [← hDgen, hD, Pi.zero_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hC10, hC01, hC00] <;> ring

end LowDimensionalTopology.RigidHolonomy

end
