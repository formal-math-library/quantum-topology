/-
Degrees of a destabilisation of a weighted grid, over any field.
-/
import Canon.Lemmas.Dowlin.DestabilisedGrid
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.DegreeParts

/-!
# Degrees of a destabilisation over any field

The homotopy equivalence `Grid.exists_blockDestabilisation` of a weighted grid with the extension
of the grid with a row and a column deleted keeps the degrees, also for polynomial weights with
coefficients in any field.

## Main results

* `FarTopology.KH.exists_destabEquiv_stateDegreeProj`.
-/

open Finset MvPolynomial Dowlin

namespace FarTopology.KH

open Grid

variable {n : ℕ} {σ : Type} [Fintype σ] {K : Type*} [Field K]

omit [Fintype σ] in
/-- The signs of the states keep the degrees. -/
theorem isDegreeShift_gaugeStates (f : Equiv.Perm (Fin n) → ℤˣ) (γ : Equiv.Perm (Fin n) → ℤ) :
    IsDegreeShift γ γ 0 (gaugeStates (A := MvPolynomial σ K) f) := fun d v => by
  rw [add_zero]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x a => rw [gaugeStates_single, map_zsmul, stateDegreeProj_single, gaugeStates_single]

omit [Fintype σ] in
/-- The small grid's projection, read on the states through the point. -/
theorem stateDegreeProj_throughSigned (c j : Fin n) (γ : Equiv.Perm (Fin (n + 1)) → ℤ)
    {γ' : Equiv.Perm (Fin n) → ℤ} {a : ℤ}
    (h : ∀ x, γ' x = γ (insertPoint c.succ j.succ x) - a) (d : ℤ)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial σ K) :
    stateDegreeProj (fun x : ThroughState (c.succ, j.succ) => γ x) (d + a) (throughSigned c j v) =
      throughSigned c j (stateDegreeProj γ' d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x b =>
    simp only [throughSigned_apply, signStates_single, map_zsmul, throughEquiv_single,
      stateDegreeProj_single, h]
    congr 3
    ring_nf

omit [Fintype σ] in
/-- The grading of the states through and off a point splits the projection. -/
theorem stateDegreeProj_splitEquiv (z : Fin n × Fin n) (γ : Equiv.Perm (Fin n) → ℤ) (d : ℤ)
    (u : Equiv.Perm (Fin n) →₀ MvPolynomial σ K) :
    splitEquiv z (stateDegreeProj γ d u) =
      (stateDegreeProj (fun x : ThroughState z => γ x) d (splitEquiv z u).1,
        stateDegreeProj (fun x : OffState z => γ x) d (splitEquiv z u).2) := by
  refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
    simp [splitEquiv_apply]

variable {d : Fin (n + 1) × Fin (n + 1) → ℕ} {c j : Fin n}
  {w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ K} {γ : Equiv.Perm (Fin (n + 1)) → ℤ}

/-- The lift of the states through the point shifts the degrees as the pair does. -/
theorem isDegreeShift_destabLift (hn : 2 ≤ n + 1) (T : SignAssignment (n + 1)) (up : Bool) (N : ℕ)
    (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)
    (hγ : ∀ r : EmptyRectB (n + 1),
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    {b s : MvPolynomial σ K} (hb : b.IsHomogeneous (d (blockCol c up, blockRow j (!up))))
    (hs : s.IsHomogeneous (d (blockCol c (!up), blockRow j (!up)))) :
    let B' := cond up (blockAlgebra (c.succ, j.succ) T w hn)
      (blockAlgebra (c.succ, j.succ) T w hn).flip
    ∀ (e : ℤ) u₁ u₂,
      stateDegreeProj (fun x : OffState (c.succ, j.succ) => γ x) e (B'.destabLift N b s (u₁, u₂)) =
        B'.destabLift N b s
          (stateDegreeProj (fun x : ThroughState (c.succ, j.succ) => γ x)
              (e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) u₁,
            stateDegreeProj (fun x : ThroughState (c.succ, j.succ) => γ x) e u₂) := by
  intro B' e u₁ u₂
  have hop := fun m => (isDegreeShift_blockOp hn T (c.succ, j.succ) hw hγ m).restrictStates
  have hbd : ∀ m : ℤ × ℤ × ℤ × ℤ, blockDegree d (c.succ, j.succ) m =
      d (c.succ, j.succ) * m.1 + d (c.castSucc, j.castSucc) * m.2.1 +
        d (c.castSucc, j.succ) * m.2.2.1 + d (c.succ, j.castSucc) * m.2.2.2 := fun m => by
    simp [blockDegree, predCircle_succ]
  have hlin : ∀ (δ₁ δ₂ : ℤ), δ₁ = 2 - 2 * (d (blockCol c up, blockRow j up) : ℤ) → δ₂ = 0 →
      IsDegreeShift (fun x : ThroughState (c.succ, j.succ) => γ x)
          (fun x : OffState (c.succ, j.succ) => γ x) δ₁ (B'.turnInv N (b * s) ∘ₗ B'.psiP) →
      IsDegreeShift (fun x : ThroughState (c.succ, j.succ) => γ x)
          (fun x : OffState (c.succ, j.succ) => γ x) δ₂
          (B'.turnInv N (b * s) ∘ₗ (b • (B'.west ∘ₗ B'.psiP))) →
      stateDegreeProj (fun x : OffState (c.succ, j.succ) => γ x) e (B'.destabLift N b s (u₁, u₂)) =
        B'.destabLift N b s
          (stateDegreeProj (fun x : ThroughState (c.succ, j.succ) => γ x)
              (e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) u₁,
            stateDegreeProj (fun x : ThroughState (c.succ, j.succ) => γ x) e u₂) := by
    intro δ₁ δ₂ e₁ e₂ h₁ h₂
    subst e₁ e₂
    have g₁ := h₁ (e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) u₁
    have g₂ := h₂ e u₂
    rw [show e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2) +
      (2 - 2 * (d (blockCol c up, blockRow j up) : ℤ)) = e by ring] at g₁
    rw [add_zero] at g₂
    simp only [BlockAlgebra.destabLift, LinearMap.comp_apply, LinearMap.coprod_apply, map_add,
      LinearMap.smul_apply, map_smul] at g₁ g₂ ⊢
    rw [g₁, g₂]
  have hpair :
      (d (blockCol c up, blockRow j up) : ℤ) + d (blockCol c (!up), blockRow j up) = 2 := by
    cases up <;> simp only [blockCol, Bool.not_false, Bool.not_true, cond_false, cond_true] <;>
      exact_mod_cast (by omega)
  cases up
  · have hN := ((hop (0, 1, 0, 1) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ)).comp (hop (1, 0, 1, 0) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ))).smul (hb.mul hs)
    have ht : IsDegreeShift (fun x : OffState (c.succ, j.succ) => γ x)
        (fun x : OffState (c.succ, j.succ) => γ x) 0 (B'.turnInv N (b * s)) :=
      isDegreeShift_sum fun i _ => ((hN.neg).of_eq (by
        simp only [hbd, blockCol, blockRow, Bool.not_false, cond_false, cond_true, Nat.cast_add]
          at hr hpair ⊢
        linarith)).pow i
    have hP := hop (0, 1, 0, 0) (fun x => x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    have hW := hop (1, 0, 0, 1) (fun x => ¬ x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    refine hlin _ _ ?_ ?_ (ht.comp hP) (ht.comp ((hW.comp hP).smul hb))
    all_goals
      simp only [hbd, blockCol, blockRow, Bool.not_false, cond_false, cond_true] at hpair ⊢
      linarith
  · have hN := ((hop (1, 0, 1, 0) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ)).comp (hop (0, 1, 0, 1) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ))).smul (hb.mul hs)
    have ht : IsDegreeShift (fun x : OffState (c.succ, j.succ) => γ x)
        (fun x : OffState (c.succ, j.succ) => γ x) 0 (B'.turnInv N (b * s)) :=
      isDegreeShift_sum fun i _ => ((hN.neg).of_eq (by
        simp only [hbd, blockCol, blockRow, Bool.not_true, cond_false, cond_true, Nat.cast_add]
          at hr hpair ⊢
        linarith)).pow i
    have hP := hop (1, 0, 0, 0) (fun x => x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    have hW := hop (0, 1, 1, 0) (fun x => ¬ x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    refine hlin _ _ ?_ ?_ (ht.comp hP) (ht.comp ((hW.comp hP).smul hb))
    all_goals
      simp only [hbd, blockCol, blockRow, Bool.not_true, cond_false, cond_true] at hpair ⊢
      linarith

/-- **Destabilisation keeps the degrees**, the second summand of the pair being shifted. -/
theorem exists_destabEquiv_stateDegreeProj (S' : SignAssignment (n + 1)) {up : Bool}
    (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)
    (hγ : ∀ r : EmptyRectB (n + 1),
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    {zi : MvPolynomial σ K} (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1) :
    ∃ (S : SignAssignment n) (e : LinearMap.HomotopyEquivalence
      ((weightedBoundary S (deletedWeight c j w up zi)).pairExtend (cutFirst c j w up)
        (cutSecond c j w up zi)) (weightedBoundary S' w)),
      ∀ k v, e.toMap (pairProj (d (blockCol c up, blockRow j up) : ℤ)
        (stateDegreeProj fun x => γ (insertPoint c.succ j.succ x) -
          (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) k v) =
        stateDegreeProj γ k (e.toMap v) := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  obtain ⟨S, T, hS, hS₁, -⟩ := exists_signAssignment_isSignRestriction_three n c.succ j.succ
  obtain ⟨F, hF⟩ := S'.exists_gauge T
  obtain ⟨N, e, hto, -⟩ := exists_blockDestabilisation c j T w hn hz
  refine ⟨S, blockEquivGrid c j S hF hS hS₁ hn rfl rfl rfl rfl e, fun k v => ?_⟩
  obtain ⟨v₁, v₂⟩ := v
  have hzi := isHomogeneous_of_isUnit (IsUnit.of_mul_eq_one _ hz)
  have hb : (w (blockCol c up, blockRow j (!up)) * zi).IsHomogeneous
      (d (blockCol c up, blockRow j (!up))) := by simpa using (hw _).mul hzi
  have hlift := isDegreeShift_destabLift (c := c) (j := j) hn T up N hw hr hγ hb
    (hw (blockCol c (!up), blockRow j (!up)))
  simp only [blockEquivGrid, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    hto]
  set a := (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2) with ha
  have h₀ := isDegreeShift_gaugeStates (σ := σ) (K := K) F γ k
  simp only [add_zero] at h₀
  refine Eq.trans (congrArg (gaugeStates F) ?_) (h₀ _).symm
  apply (splitEquiv (A := MvPolynomial σ K) (c.succ, j.succ)).injective
  rw [stateDegreeProj_splitEquiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [pairProj_apply, ← ha, LinearEquiv.prodCongr_apply, BlockAlgebra.destabIncl,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.snd_apply]
  have t₁ := stateDegreeProj_throughSigned (c := c) (j := j) γ (a := a) (fun x => rfl) k v₁
  have t₂ := stateDegreeProj_throughSigned (c := c) (j := j) γ (a := a) (fun x => rfl) (k - a) v₂
  rw [sub_add_cancel] at t₂
  rw [hlift, t₁, t₂]

end FarTopology.KH
