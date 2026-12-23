import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.Lemmas.StableHomotopy.StabilisationInverse
import Canon.Lemmas.SymmetryType.ExtendedKernel
import Mathlib.Topology.Connected.PathConnected

/-!
# Central lifts of the turns in coordinate planes

A lift of the reflection comes with a lift of one quarter turn that commutes with the internal
symmetries. Its images in the higher groups and their conjugates give such lifts of the quarter
turns in all coordinate planes. An element of a group over an orthogonal matrix that fixes three
coordinate vectors commutes with the commutator of the lifts of two quarter turns among them, as
this commutator depends only on the matrices.

## Main definitions

* `Matrix.quarterTurnIn a b`: the quarter turn `e_a ↦ e_b ↦ -e_a`.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.exists_lift_quarterTurnIn`
* `SymmetryType.Stabilization.ReflectionLift.exists_lift_threeCycle`
-/

open Matrix StiefelThom
open scoped unitInterval

noncomputable section

namespace Matrix

variable {N : ℕ}

theorem eq_of_mulVec_single {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : ∀ c, A *ᵥ Pi.single c 1 = B *ᵥ Pi.single c 1) : A = B :=
  Matrix.ext fun a c => by simpa [mulVec_single_one] using congrFun (h c) a

/-- The quarter turn `e_a ↦ e_b ↦ -e_a`: the product of two reflections. -/
def quarterTurnIn (a b : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  reflectMatrix (Pi.single a 1 - Pi.single b 1) * reflectMatrix (Pi.single b 1)

theorem quarterTurnIn_mulVec_self {a b : Fin N} (hab : a ≠ b) :
    quarterTurnIn a b *ᵥ Pi.single a 1 = Pi.single b 1 := by
  rw [quarterTurnIn, ← mulVec_mulVec, reflectMatrix_mulVec, reflectMatrix_mulVec]
  simp [hab, hab.symm, one_add_one_eq_two]

theorem quarterTurnIn_mulVec_other {a b : Fin N} (hab : a ≠ b) :
    quarterTurnIn a b *ᵥ Pi.single b 1 = -Pi.single a 1 := by
  rw [quarterTurnIn, ← mulVec_mulVec, reflectMatrix_mulVec, reflectMatrix_mulVec]
  funext i
  simp [hab, hab.symm, one_add_one_eq_two, Pi.single_apply]
  split_ifs <;> norm_num

theorem quarterTurnIn_mulVec_of_ne {a b c : Fin N} (hca : c ≠ a) (hcb : c ≠ b) :
    quarterTurnIn a b *ᵥ Pi.single c 1 = Pi.single c 1 := by
  rw [quarterTurnIn, ← mulVec_mulVec, reflectMatrix_mulVec, reflectMatrix_mulVec]
  simp [hca, hcb]

/-- An orthogonal matrix conjugates a reflection to the reflection in the image of its vector. -/
theorem mul_reflectMatrix_mul {P : Matrix (Fin N) (Fin N) ℝ} (hP : Pᵀ * P = 1) (w : Fin N → ℝ) :
    P * reflectMatrix w * Pᵀ = reflectMatrix (P *ᵥ w) := by
  have h : (P *ᵥ w) ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hP, one_mulVec]
  rw [reflectMatrix, reflectMatrix, h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    mul_eq_one_comm.1 hP, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

/-- An orthogonal matrix conjugates a quarter turn to that in the image plane. -/
theorem mul_quarterTurnIn_mul {P : Matrix (Fin N) (Fin N) ℝ} (hP : Pᵀ * P = 1) {a b a' b' : Fin N}
    (ha : P *ᵥ Pi.single a 1 = Pi.single a' 1) (hb : P *ᵥ Pi.single b 1 = Pi.single b' 1) :
    P * quarterTurnIn a b * Pᵀ = quarterTurnIn a' b' := by
  have h : ∀ v w, P * (reflectMatrix v * reflectMatrix w) * Pᵀ =
      (P * reflectMatrix v * Pᵀ) * (P * reflectMatrix w * Pᵀ) := fun v w => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul]
  rw [quarterTurnIn, quarterTurnIn, h, mul_reflectMatrix_mul hP, mul_reflectMatrix_mul hP,
    mulVec_sub, ha, hb]

/-- Adding a coordinate in front carries a quarter turn to that of the shifted coordinates. -/
theorem succDiag_quarterTurnIn {a b : Fin N} (hab : a ≠ b) :
    succDiag (quarterTurnIn a b) = quarterTurnIn a.succ b.succ := by
  have hab' : a.succ ≠ b.succ := fun e => hab (Fin.succ_injective _ e)
  have hc : ∀ c : Fin N, succDiag (quarterTurnIn a b) *ᵥ Pi.single c.succ 1 =
      Fin.cons (α := fun _ => ℝ) 0 (quarterTurnIn a b *ᵥ Pi.single c 1) := fun c => by
    funext i
    induction i using Fin.cases <;> simp
  refine eq_of_mulVec_single fun c => ?_
  induction c using Fin.cases with
  | zero =>
    rw [quarterTurnIn_mulVec_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
    funext i
    induction i using Fin.cases <;> simp
  | succ c =>
    rw [hc]
    by_cases hca : c = a
    · subst hca
      rw [quarterTurnIn_mulVec_self hab, quarterTurnIn_mulVec_self hab']
      funext i
      induction i using Fin.cases <;> simp [Pi.single_apply, (Fin.succ_ne_zero _).symm]
    by_cases hcb : c = b
    · subst hcb
      rw [quarterTurnIn_mulVec_other hab, quarterTurnIn_mulVec_other hab']
      funext i
      induction i using Fin.cases <;> simp [Pi.single_apply, (Fin.succ_ne_zero _).symm]
    rw [quarterTurnIn_mulVec_of_ne hca hcb, quarterTurnIn_mulVec_of_ne
      (fun e => hca (Fin.succ_injective _ e)) fun e => hcb (Fin.succ_injective _ e)]
    funext i
    induction i using Fin.cases <;> simp [Pi.single_apply, (Fin.succ_ne_zero _).symm]

/-- A quarter turn is joined to `1` by orthogonal matrices. -/
theorem joined_of_coe_eq_quarterTurnIn {R : orthogonalGroup (Fin N) ℝ} {a b : Fin N}
    (hab : a ≠ b) (hR : (R : Matrix (Fin N) (Fin N) ℝ) = quarterTurnIn a b) : Joined R 1 := by
  let w : I → Fin N → ℝ := fun t =>
    (1 - (t : ℝ)) • (Pi.single a 1 - Pi.single b 1) + (t : ℝ) • Pi.single b 1
  have hw : ∀ t, w t ⬝ᵥ w t ≠ 0 := fun t h => by
    have h0 := dotProduct_self_eq_zero.1 h
    have ha := congrFun h0 a
    have hb := congrFun h0 b
    simp [w, hab, hab.symm] at ha hb
    linarith
  have hwc : Continuous w := by fun_prop
  have hb1 : (Pi.single b 1 : Fin N → ℝ) ⬝ᵥ Pi.single b 1 ≠ 0 := by simp
  refine ⟨⟨⟨fun t => ⟨reflectMatrix (w t) * reflectMatrix (Pi.single b 1),
    (mem_orthogonalGroup_iff' _ ℝ).2 ?_⟩, ?_⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (reflectMatrix (w t))ᵀ,
      transpose_reflectMatrix_mul (hw t), Matrix.one_mul, transpose_reflectMatrix_mul hb1]
  · exact ((continuous_reflectMatrix hwc hw).matrix_mul continuous_const).subtype_mk _
  · simp [w, hR, quarterTurnIn]
  · simp [w, reflectMatrix_mul_self hb1]

end Matrix

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

include L in
/-- Every group from `H_{n+3}` on has a central lift of some quarter turn. -/
theorem exists_some_lift_quarterTurnIn : ∀ k, ∃ (x : T.group (k + 3))
    (a b : Fin (m + 1 + (k + 3))), a ≠ b ∧ (T.ρ (k + 3)).CentralisesKer x ∧
      (T.ρ (k + 3) x : Matrix (Fin (m + 1 + (k + 3))) (Fin (m + 1 + (k + 3))) ℝ) =
        quarterTurnIn a b
  | 0 => by
    obtain ⟨x, y, p, ⟨hx, -, -⟩, ⟨cx, -, -⟩, -⟩ := L.exists_extendedFst_lift
    have h01 : splittingCoord m 0 ≠ splittingCoord m 1 := by simp [splittingCoord]
    refine ⟨x, splittingCoord m 0, splittingCoord m 1, h01, cx, hx.trans ?_⟩
    refine eq_of_mulVec_single fun c => ?_
    have hq : quarterTurn m *ᵥ Pi.single c 1 = fun i =>
        if i = Equiv.swap (splittingCoord m 0) (splittingCoord m 1) c then
          (if (c : ℕ) = m + 1 then -1 else 1) else 0 := by
      funext i
      simp [quarterTurn, signedPerm_apply]
    rw [hq]
    by_cases h0 : c = splittingCoord m 0
    · subst h0
      rw [quarterTurnIn_mulVec_self h01]
      funext i
      simp [Pi.single_apply, splittingCoord]
    by_cases h1 : c = splittingCoord m 1
    · subst h1
      rw [quarterTurnIn_mulVec_other h01]
      funext i
      simp [Pi.single_apply, splittingCoord]
      split_ifs <;> simp
    rw [quarterTurnIn_mulVec_of_ne h0 h1]
    have hc : (c : ℕ) ≠ m + 1 := fun e => h1 (Fin.ext (by simpa [splittingCoord] using e))
    funext i
    simp [Pi.single_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, hc]
  | k + 1 => by
    obtain ⟨x, a, b, hab, hx, h⟩ := exists_some_lift_quarterTurnIn k
    refine ⟨T.incl (k + 3) x, a.succ, b.succ, fun e => hab (Fin.succ_injective _ e),
      fun z hz => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := T.exists_incl_eq_of_ρ_eq_one (k + 3) hz
      exact (hx w hw).map (T.incl (k + 3))
    · show (T.ρ (k + 3 + 1) (T.incl (k + 3) x)).1 = _
      rw [T.coe_ρ_incl, h]
      exact succDiag_quarterTurnIn hab

include L in
/-- Every coordinate plane has a central lift of its quarter turn, given two further
coordinates. -/
theorem exists_lift_quarterTurnIn (k : ℕ) {a b : Fin (m + 1 + (k + 3))} (hab : a ≠ b) :
    ∃ x : T.group (k + 3), (T.ρ (k + 3)).CentralisesKer x ∧
      (T.ρ (k + 3) x : Matrix (Fin (m + 1 + (k + 3))) (Fin (m + 1 + (k + 3))) ℝ) =
        quarterTurnIn a b := by
  classical
  obtain ⟨x, p, q, hpq, cx, hx⟩ := L.exists_some_lift_quarterTurnIn k
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b} : Finset (Fin (m + 1 + (k + 3)))) := by
    refine (Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) ?_).imp fun _ h => h.2
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_le_two).trans_lt (by omega)
  obtain ⟨d, hd⟩ : ∃ d, d ∉ ({a, b, c} : Finset (Fin (m + 1 + (k + 3)))) := by
    refine (Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) ?_).imp fun _ h => h.2
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_le_three).trans_lt (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  let π₁ := Equiv.swap p a
  have hne : π₁ q ≠ a := fun e => hpq (π₁.injective ((Equiv.swap_apply_left p a).trans e.symm))
  let π₂ := Equiv.swap (π₁ q) b * π₁
  have hp₂ : π₂ p = a := by
    simp [π₂, π₁, Equiv.swap_apply_of_ne_of_ne hne.symm hab]
  have hq₂ : π₂ q = b := by simp [π₂]
  obtain ⟨π, hp, hq, hs⟩ : ∃ π : Equiv.Perm (Fin (m + 1 + (k + 3))),
      π p = a ∧ π q = b ∧ Equiv.Perm.sign π = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h | h
    · exact ⟨π₂, hp₂, hq₂, h⟩
    · refine ⟨Equiv.swap c d * π₂, ?_, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, hp₂,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hc.1) (Ne.symm hd.1)]
      · rw [Equiv.Perm.mul_apply, hq₂,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hc.2) (Ne.symm hd.2.1)]
      · rw [map_mul, h, Equiv.Perm.sign_swap (Ne.symm hd.2.2)]
        rfl
  have hP : (π⁻¹).permMatrix ℝ ∈ orthogonalGroup (Fin (m + 1 + (k + 3))) ℝ :=
    permMatrix_mem_orthogonalGroup _
  obtain ⟨g, hg⟩ := T.exists_ρ_eq_of_det_eq_one (k + 3) ⟨_, hP⟩ (by
    rw [det_permutation, Equiv.Perm.sign_inv, hs]
    simp)
  have hsingle : ∀ i, (π⁻¹).permMatrix ℝ *ᵥ Pi.single i 1 = Pi.single (π i) 1 := fun i => by
    rw [permMatrix_mulVec]
    funext a
    simp [Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  refine ⟨g * x * g⁻¹, cx.conj g, ?_⟩
  rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, hx, hg]
  exact mul_quarterTurnIn_mul ((mem_orthogonalGroup_iff' _ ℝ).1 hP) (by rw [hsingle, hp])
    (by rw [hsingle, hq])

include L in
/-- An element `z` over a three-cycle of coordinate vectors with `e_a ↦ e_c` that commutes with
every element whose matrix fixes the three vectors, and lies over the component of `1`. -/
theorem exists_lift_threeCycle (k : ℕ) {a b c : Fin (m + 1 + (k + 3))} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    ∃ z : T.group (k + 3),
      (T.ρ (k + 3) z).1 *ᵥ Pi.single a 1 = Pi.single c 1 ∧
      (∀ i, i ≠ a → i ≠ b → i ≠ c → (T.ρ (k + 3) z).1 *ᵥ Pi.single i 1 = Pi.single i 1) ∧
      Joined (T.ρ (k + 3) z) 1 ∧
      ∀ g, (∀ i, i = a ∨ i = b ∨ i = c → (T.ρ (k + 3) g).1 *ᵥ Pi.single i 1 = Pi.single i 1) →
        g * z * g⁻¹ = z := by
  obtain ⟨x, cx, hx⟩ := L.exists_lift_quarterTurnIn k hab
  obtain ⟨y, cy, hy⟩ := L.exists_lift_quarterTurnIn k hbc
  have hinv : ∀ {u : T.group (k + 3)} {p q : Fin (m + 1 + (k + 3))}, p ≠ q →
      (T.ρ (k + 3) u).1 = quarterTurnIn p q →
        (T.ρ (k + 3) u⁻¹).1 *ᵥ Pi.single q 1 = Pi.single p 1 ∧
        (T.ρ (k + 3) u⁻¹).1 *ᵥ Pi.single p 1 = -Pi.single q 1 ∧
        ∀ i, i ≠ p → i ≠ q → (T.ρ (k + 3) u⁻¹).1 *ᵥ Pi.single i 1 = Pi.single i 1 := by
    intro u p q hpq hu
    have h : ∀ v, (T.ρ (k + 3) u⁻¹).1 *ᵥ (quarterTurnIn p q *ᵥ v) = v := fun v => by
      rw [← hu, mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        OneMemClass.coe_one, one_mulVec]
    refine ⟨?_, ?_, fun i hp hq => ?_⟩
    · rw [← quarterTurnIn_mulVec_self hpq, h]
    · have := h (Pi.single q 1)
      rw [quarterTurnIn_mulVec_other hpq, mulVec_neg, neg_eq_iff_eq_neg] at this
      exact this
    · conv_lhs => rw [← quarterTurnIn_mulVec_of_ne hp hq]
      exact h _
  obtain ⟨-, hx', hx''⟩ := hinv hab hx
  obtain ⟨-, hy', hy''⟩ := hinv hbc hy
  have hρ : ∀ v, (T.ρ (k + 3) (x * y⁻¹ * x⁻¹ * y⁻¹⁻¹)).1 *ᵥ v =
      quarterTurnIn a b *ᵥ (T.ρ (k + 3) y⁻¹).1 *ᵥ (T.ρ (k + 3) x⁻¹).1 *ᵥ
        quarterTurnIn b c *ᵥ v := fun v => by
    simp only [inv_inv, map_mul, Submonoid.coe_mul, mulVec_mulVec, hx, hy, Matrix.mul_assoc]
  refine ⟨x * y⁻¹ * x⁻¹ * y⁻¹⁻¹, ?_, fun i hia hib hic => ?_, ?_, fun g hg => ?_⟩
  · rw [hρ, quarterTurnIn_mulVec_of_ne hab hac, hx', mulVec_neg, hy', neg_neg,
      quarterTurnIn_mulVec_of_ne hac.symm hbc.symm]
  · rw [hρ, quarterTurnIn_mulVec_of_ne hib hic, hx'' i hia hib, hy'' i hib hic,
      quarterTurnIn_mulVec_of_ne hia hib]
  · have j1 := joined_of_coe_eq_quarterTurnIn hab hx
    have j2 := joined_of_coe_eq_quarterTurnIn hbc hy
    obtain ⟨γ⟩ := j1
    obtain ⟨δ⟩ := j2
    rw [inv_inv, map_mul, map_mul, map_mul, map_inv, map_inv]
    refine ⟨(((γ.mul (δ.map continuous_inv)).mul (γ.map continuous_inv)).mul δ).cast rfl ?_⟩
    simp
  · refine MonoidHom.conj_commutator cx cy.inv ?_ ?_
    · refine Subtype.ext ?_
      have h := mul_quarterTurnIn_mul ((mem_orthogonalGroup_iff' _ ℝ).1 (T.ρ (k + 3) g).2)
        (hg a (Or.inl rfl)) (hg b (Or.inr (Or.inl rfl)))
      rw [← hx] at h
      show (T.ρ (k + 3) g).1 * (T.ρ (k + 3) x).1 = (T.ρ (k + 3) x).1 * (T.ρ (k + 3) g).1
      conv_rhs => rw [← h]
      rw [Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ ℝ).1 (T.ρ (k + 3) g).2, Matrix.mul_one]
    · rw [map_inv]
      refine Commute.inv_right (Subtype.ext ?_)
      have h := mul_quarterTurnIn_mul ((mem_orthogonalGroup_iff' _ ℝ).1 (T.ρ (k + 3) g).2)
        (hg b (Or.inr (Or.inl rfl))) (hg c (Or.inr (Or.inr rfl)))
      rw [← hy] at h
      show (T.ρ (k + 3) g).1 * (T.ρ (k + 3) y).1 = (T.ρ (k + 3) y).1 * (T.ρ (k + 3) g).1
      conv_rhs => rw [← h]
      rw [Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ ℝ).1 (T.ρ (k + 3) g).2, Matrix.mul_one]

end SymmetryType.Stabilization.ReflectionLift
