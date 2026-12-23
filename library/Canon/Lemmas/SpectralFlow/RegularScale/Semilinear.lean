/-
Quadratic perturbations of a block of a solvable operator on its scale.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.Index
import Canon.Lemmas.SpectralFlow.RegularScale.Graded
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SpectralFlow.RegularScale.Semilinear.Basic

/-!
# Semilinear equations on the scale

For idempotents `P`, `Q` exchanged by `T`, a bilinear map `B` with values in the image of `Q`
bounded in every order from four on and a smooth section `c` there, the equation
`T u + B u u + c = 0` on the image of `P` extends to a polynomial map `eqMap` from order `m + 1`
to order `m`, `m ≥ 3`.  Its derivatives are Fredholm with the index of the block, its zeros and
the kernels of its derivatives at them consist of smooth sections, so neither depends on `m`, and
the orders induce one topology on the zeros.

## Main definitions and results

* `SpectralFlow.SemilinearEquation`: the data.
* `SpectralFlow.SemilinearEquation.eqMap`, `eqDeriv`: the map and its derivative.
* `SpectralFlow.SemilinearEquation.index_eqDeriv`: the index.
* `SpectralFlow.SemilinearEquation.exists_embed_of_eqMap_eq_zero`: zeros are smooth.
* `SpectralFlow.SemilinearEquation.surjective_eqDeriv_iff`: regularity in one order is regularity
  in every order.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- A semilinear equation for a block of a solvable operator. -/
structure SemilinearEquation (hT : SolvableOperator T) where
  /-- The idempotent of the unknowns. -/
  P : S →ₗ[ℝ] S
  /-- The idempotent of the equations. -/
  Q : S →ₗ[ℝ] S
  /-- The first is idempotent. -/
  apply_P : ∀ u, P (P u) = P u
  /-- The second is idempotent. -/
  apply_Q : ∀ u, Q (Q u) = Q u
  /-- The operator carries the first to the second. -/
  apply_T_P : ∀ u, T (P u) = Q (T u)
  /-- The operator carries the second to the first. -/
  apply_T_Q : ∀ u, T (Q u) = P (T u)
  /-- The first is bounded in every order. -/
  isScaleBounded_P : ∀ m, hT.IsScaleBounded m m P
  /-- The second is bounded in every order. -/
  isScaleBounded_Q : ∀ m, hT.IsScaleBounded m m Q
  /-- The bilinear term. -/
  B : S →ₗ[ℝ] S →ₗ[ℝ] S
  /-- It takes values in the equations. -/
  apply_Q_B : ∀ u v, Q (B u v) = B u v
  /-- It is bounded in every order from four on. -/
  isScaleBounded₂_B : ∀ m, 4 ≤ m → hT.IsScaleBounded₂ m m m B
  /-- The constant term. -/
  src : S
  /-- It lies in the equations. -/
  apply_Q_src : Q src = src
  /-- A point in every order is a smooth section. -/
  exists_embed : ∀ (m : ℕ) (x : Completion S), (∀ n, x ∈ (hT.inclusion ^ n).range) →
    ∃ p, hT.embed m p = x

section Bilinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (A : E →L[ℝ] F) (q : E →L[ℝ] E →L[ℝ] F) (c : F)

/-- A quadratic polynomial map is smooth. -/
theorem contDiff_add_bilinear_add_const : ContDiff ℝ ∞ fun x => A x + q x x + c :=
  (A.contDiff.add (q.contDiff.clm_apply contDiff_id)).add contDiff_const

/-- The derivative of a quadratic polynomial map. -/
theorem hasFDerivAt_add_bilinear_add_const (x : E) :
    HasFDerivAt (fun x => A x + q x x + c) (A + (q x + q.flip x)) x := by
  have h := (A.hasFDerivAt.add (q.hasFDerivAt.clm_apply (hasFDerivAt_id x))).add_const c
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)

end Bilinear

namespace SemilinearEquation

variable {hT : SolvableOperator T} (D : SemilinearEquation hT)

/-- The unknowns in order `m + 1`. -/
abbrev dom (m : ℕ) : Submodule ℝ (Completion S) :=
  SolvableOperator.part (D.isScaleBounded_P (m + 1))

/-- The equations in order `m`. -/
abbrev cod (m : ℕ) : Submodule ℝ (Completion S) :=
  SolvableOperator.part (D.isScaleBounded_Q m)

/-- The bilinear term in order `m`. -/
abbrev term (m : ℕ) (hm : 4 ≤ m) : Completion S →L[ℝ] Completion S →L[ℝ] Completion S :=
  SolvableOperator.scaleMap₂ (D.isScaleBounded₂_B m hm)

/-- The bilinear term takes values in the equations. -/
theorem term_mem_part (m : ℕ) (hm : 4 ≤ m) (x y : Completion S) :
    D.term m hm x y ∈ SolvableOperator.part (D.isScaleBounded_Q m) := by
  rw [SolvableOperator.mem_part_iff _ D.apply_Q]
  induction x using (hT.denseRange_embed m).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    induction y using (hT.denseRange_embed m).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v =>
      simp [SolvableOperator.scaleMap₂_embed, SolvableOperator.scaleMap_embed, D.apply_Q_B]

/-- The inclusion keeps the equations. -/
theorem inclusion_mem_cod {m : ℕ} {z : Completion S}
    (hz : z ∈ SolvableOperator.part (D.isScaleBounded_Q (m + 1))) :
    hT.inclusion z ∈ D.cod m := by
  obtain ⟨y, rfl⟩ := hz
  refine ⟨hT.inclusion y, ?_⟩
  have h : (SolvableOperator.scaleMap (D.isScaleBounded_Q m)).comp hT.inclusion =
      hT.inclusion.comp (SolvableOperator.scaleMap (D.isScaleBounded_Q (m + 1))) :=
    SolvableOperator.ext_embed (hT := hT) (m := m + 1) fun u => by
      simp [SolvableOperator.scaleMap_embed, SolvableOperator.inclusion_embed]
  exact congrArg (fun f => f y) h

/-- The inclusion of several orders carries the bilinear term of the higher to that of the
lower order. -/
theorem inclusion_pow_term {m : ℕ} (hm : 4 ≤ m) (n : ℕ) (x y : Completion S) :
    (hT.inclusion ^ n) (D.term (m + n) (hm.trans (Nat.le_add_right m n)) x y) =
      D.term m hm ((hT.inclusion ^ n) x) ((hT.inclusion ^ n) y) := by
  induction x using (hT.denseRange_embed (m + n)).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    induction y using (hT.denseRange_embed (m + n)).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v =>
      simp only [SolvableOperator.scaleMap₂_embed, SolvableOperator.inclusion_pow_embed]

variable {m : ℕ} (hm : 3 ≤ m)

/-- The linear part. -/
abbrev block (m : ℕ) : D.dom m →L[ℝ] D.cod m :=
  SolvableOperator.blockMap (D.isScaleBounded_P (m + 1)) (D.isScaleBounded_Q m) D.apply_T_P

/-- The quadratic part: a compact bilinear map. -/
def quad : D.dom m →L[ℝ] D.dom m →L[ℝ] D.cod m :=
  (ContinuousLinearMap.compL ℝ (D.dom m) (Completion S) (D.cod m)
      ((SolvableOperator.scaleMap (D.isScaleBounded_Q m)).rangeRestrict.comp hT.inclusion)).comp
    ((D.term (m + 1) (by omega)).bilinearComp (D.dom m).subtypeL (D.dom m).subtypeL)

/-- The value of the quadratic part. -/
theorem coe_quad (x y : D.dom m) :
    (D.quad hm x y : Completion S) = hT.inclusion (D.term (m + 1) (by omega) x y) :=
  (SolvableOperator.mem_part_iff _ D.apply_Q).mp
    (D.inclusion_mem_cod (D.term_mem_part (m + 1) (by omega) x y))

/-- The constant in order `m`. -/
def srcPoint (m : ℕ) : D.cod m :=
  ⟨hT.embed m D.src, SolvableOperator.embed_mem_part _ D.apply_Q_src⟩

/-- The equation from order `m + 1` to order `m`. -/
def eqMap (x : D.dom m) : D.cod m := D.block m x + D.quad hm x x + D.srcPoint m

/-- The derivative of the equation. -/
def eqDeriv (x : D.dom m) : D.dom m →L[ℝ] D.cod m :=
  D.block m + (D.quad hm x + (D.quad hm).flip x)

/-- The equation is smooth. -/
theorem contDiff_eqMap : ContDiff ℝ ∞ (D.eqMap hm) :=
  contDiff_add_bilinear_add_const (D.block m) (D.quad hm) (D.srcPoint m)

/-- The derivative of the equation. -/
theorem hasFDerivAt_eqMap (x : D.dom m) : HasFDerivAt (D.eqMap hm) (D.eqDeriv hm x) x :=
  hasFDerivAt_add_bilinear_add_const (D.block m) (D.quad hm) (D.srcPoint m) x

/-- The equation on a smooth section. -/
theorem coe_eqMap_embed (p : S) (hp : D.P p = p) :
    (D.eqMap hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩ : Completion S) =
      hT.embed m (T p + D.B p p + D.src) := by
  simp [eqMap, coe_quad, srcPoint, SolvableOperator.coe_blockMap, SolvableOperator.baseMap_embed,
    SolvableOperator.scaleMap₂_embed, SolvableOperator.inclusion_embed]

/-- The derivative at a smooth section on a smooth section. -/
theorem coe_eqDeriv_embed {p v : S} (hp : D.P p = p) (hv : D.P v = v) :
    (D.eqDeriv hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩
        ⟨hT.embed (m + 1) v, SolvableOperator.embed_mem_part _ hv⟩ : Completion S) =
      hT.embed m (T v + D.B p v + D.B v p) := by
  simp [eqDeriv, coe_quad, SolvableOperator.coe_blockMap, SolvableOperator.baseMap_embed,
    SolvableOperator.scaleMap₂_embed, SolvableOperator.inclusion_embed, add_assoc]

/-- The derivative differs from the block by a compact operator. -/
theorem isCompactOperator_eqDeriv_sub (x : D.dom m) :
    IsCompactOperator (D.eqDeriv hm x - D.block m) := by
  have h (b : D.dom m →L[ℝ] Completion S) : IsCompactOperator
      ((SolvableOperator.scaleMap (D.isScaleBounded_Q m)).rangeRestrict.comp
        (hT.inclusion.comp b)) :=
    (hT.isCompactOperator_inclusion.comp_clm b).clm_comp
      (SolvableOperator.scaleMap (D.isScaleBounded_Q m)).rangeRestrict
  rw [eqDeriv, add_sub_cancel_left]
  exact (h ((D.term (m + 1) (by omega) (x : Completion S)).comp (D.dom m).subtypeL)).add
    (h (((D.term (m + 1) (by omega)).flip (x : Completion S)).comp (D.dom m).subtypeL))

/-- **The derivative is Fredholm.** -/
theorem isFredholm_eqDeriv (x : D.dom m) : (D.eqDeriv hm x).IsFredholm := by
  have : CompleteSpace (D.dom m) :=
    (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
  have : CompleteSpace (D.cod m) :=
    (SolvableOperator.isClosed_part _ D.apply_Q).completeSpace_coe
  exact (ParametrisedTransversality.finrank_ker_of_add_compact
    (SolvableOperator.isFredholm_blockMap _ _ D.apply_P D.apply_Q D.apply_T_P D.apply_T_Q)
    (D.isCompactOperator_eqDeriv_sub hm x)).1

/-- **The index of the derivative** is the difference of the smooth kernels. -/
theorem index_eqDeriv (x : D.dom m) :
    (D.eqDeriv hm x).toLinearMap.index =
      (finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.P) : ℤ) -
        finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.Q) := by
  have : CompleteSpace (D.dom m) :=
    (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
  have : CompleteSpace (D.cod m) :=
    (SolvableOperator.isClosed_part _ D.apply_Q).completeSpace_coe
  rw [(ParametrisedTransversality.finrank_ker_of_add_compact
    (SolvableOperator.isFredholm_blockMap _ _ D.apply_P D.apply_Q D.apply_T_P D.apply_T_Q)
    (D.isCompactOperator_eqDeriv_sub hm x)).2.1]
  exact SolvableOperator.index_blockMap _ _ D.apply_P D.apply_Q D.apply_T_P D.apply_T_Q

/-- **Zeros are smooth.** -/
theorem exists_embed_of_eqMap_eq_zero {x : D.dom m} (hx : D.eqMap hm x = 0) :
    ∃ p, D.P p = p ∧ hT.embed (m + 1) p = (x : Completion S) ∧ T p + D.B p p + D.src = 0 := by
  have hx0 : hT.baseMap x = -(hT.inclusion (D.term (m + 1) (by omega) x x)) - hT.embed m D.src := by
    have h := congrArg Subtype.val hx
    simp only [eqMap, Submodule.coe_add, coe_quad, srcPoint, SolvableOperator.coe_blockMap,
      ZeroMemClass.coe_zero] at h
    linear_combination (norm := abel) h
  have hall : ∀ n, (x : Completion S) ∈ (hT.inclusion ^ n).range := fun n => by
    induction n with
    | zero => exact ⟨_, rfl⟩
    | succ n ih =>
      refine hT.mem_range_inclusion_pow (n + 1) ?_
      obtain ⟨y, hy⟩ := ih
      rw [hx0]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_)
        (hT.embed_mem_range_inclusion_pow m (n + 1) D.src)
      refine ⟨D.term (m + 1 + n) (by omega) y y, ?_⟩
      show (hT.inclusion ^ (n + 1)) _ = _
      rw [pow_succ', mul_apply_eq_comp, D.inclusion_pow_term (by omega) n,
        show (hT.inclusion ^ n) y = (x : Completion S) from hy]
  obtain ⟨p, hp⟩ := D.exists_embed (m + 1) x hall
  have hPp : D.P p = p := hT.embed_injective (m + 1) (by
    rw [← SolvableOperator.scaleMap_embed (D.isScaleBounded_P (m + 1)), hp]
    exact (SolvableOperator.mem_part_iff _ D.apply_P).mp x.2)
  refine ⟨p, hPp, hp, hT.embed_injective m ?_⟩
  rw [map_zero, ← D.coe_eqMap_embed hm p hPp,
    show (⟨hT.embed (m + 1) p, _⟩ : D.dom m) = x from Subtype.ext hp, hx, ZeroMemClass.coe_zero]

/-- **The kernel of the derivative at a smooth section is smooth.** -/
theorem exists_embed_of_eqDeriv_eq_zero {p : S} (hp : D.P p = p) {v : D.dom m}
    (hv : D.eqDeriv hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩ v = 0) :
    ∃ w, D.P w = w ∧ hT.embed (m + 1) w = (v : Completion S) ∧
      T w + D.B p w + D.B w p = 0 := by
  have hv0 : hT.baseMap v =
      -(hT.inclusion (D.term (m + 1) (by omega) (hT.embed (m + 1) p) v)) -
        hT.inclusion (D.term (m + 1) (by omega) v (hT.embed (m + 1) p)) := by
    have h := congrArg Subtype.val hv
    simp only [eqDeriv, add_apply, ContinuousLinearMap.flip_apply, Submodule.coe_add, coe_quad,
      SolvableOperator.coe_blockMap, ZeroMemClass.coe_zero] at h
    linear_combination (norm := abel) h
  have hall : ∀ n, (v : Completion S) ∈ (hT.inclusion ^ n).range := fun n => by
    induction n with
    | zero => exact ⟨_, rfl⟩
    | succ n ih =>
      refine hT.mem_range_inclusion_pow (n + 1) ?_
      obtain ⟨y, hy⟩ := ih
      have hy' : (hT.inclusion ^ n) y = (v : Completion S) := hy
      rw [hv0]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
      · refine ⟨D.term (m + 1 + n) (by omega) (hT.embed (m + 1 + n) p) y, ?_⟩
        show (hT.inclusion ^ (n + 1)) _ = _
        rw [pow_succ', mul_apply_eq_comp, D.inclusion_pow_term (by omega) n, hy',
          SolvableOperator.inclusion_pow_embed]
      · refine ⟨D.term (m + 1 + n) (by omega) y (hT.embed (m + 1 + n) p), ?_⟩
        show (hT.inclusion ^ (n + 1)) _ = _
        rw [pow_succ', mul_apply_eq_comp, D.inclusion_pow_term (by omega) n, hy',
          SolvableOperator.inclusion_pow_embed]
  obtain ⟨w, hw⟩ := D.exists_embed (m + 1) v hall
  have hPw : D.P w = w := hT.embed_injective (m + 1) (by
    rw [← SolvableOperator.scaleMap_embed (D.isScaleBounded_P (m + 1)), hw]
    exact (SolvableOperator.mem_part_iff _ D.apply_P).mp v.2)
  refine ⟨w, hPw, hw, hT.embed_injective m ?_⟩
  rw [map_zero, ← D.coe_eqDeriv_embed hm hp hPw,
    show (⟨hT.embed (m + 1) w, _⟩ : D.dom m) = v from Subtype.ext hw, hv, ZeroMemClass.coe_zero]

/-- The smooth solutions of the linearised equation at `p`. -/
def linearSolutions (p : S) : Submodule ℝ S :=
  LinearMap.range D.P ⊓ LinearMap.ker (T + D.B p + D.B.flip p)

/-- The kernel of the derivative at a smooth section is the space of smooth linearised
solutions, whatever the order. -/
theorem finrank_ker_eqDeriv {p : S} (hp : D.P p = p) :
    finrank ℝ (D.eqDeriv hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩).ker =
      finrank ℝ (D.linearSolutions p) := by
  set f := D.eqDeriv hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩ with hf
  have hmap : f.ker.map (D.dom m).subtype = (D.linearSolutions p).map (hT.embed (m + 1)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hPw, hw, hw0⟩ := D.exists_embed_of_eqDeriv_eq_zero hm hp hv
      exact ⟨w, ⟨⟨w, hPw⟩, by simpa using hw0⟩, hw⟩
    · rintro _ ⟨_, ⟨⟨b, rfl⟩, hb⟩, rfl⟩
      refine ⟨⟨hT.embed (m + 1) (D.P b), SolvableOperator.embed_mem_part _ (D.apply_P b)⟩,
        Subtype.ext ?_, rfl⟩
      refine (D.coe_eqDeriv_embed hm hp (D.apply_P b)).trans ?_
      have hb' : T (D.P b) + D.B p (D.P b) + D.B (D.P b) p = 0 := by simpa using hb
      rw [hb', map_zero]
      rfl
  rw [(Submodule.equivMapOfInjective _ (D.dom m).injective_subtype f.ker).finrank_eq, hmap]
  exact (Submodule.equivMapOfInjective _ (hT.embed_injective (m + 1)) _).finrank_eq.symm

/-- **Regularity does not depend on the order**: the derivative at a smooth section is onto
exactly when the smooth linearised solutions have the dimension of the index. -/
theorem surjective_eqDeriv_iff {p : S} (hp : D.P p = p) :
    Function.Surjective
        (D.eqDeriv hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩) ↔
      (finrank ℝ (D.linearSolutions p) : ℤ) =
        (finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.P) : ℤ) -
          finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.Q) := by
  set f := D.eqDeriv hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩ with hf
  have hk := D.finrank_ker_eqDeriv hm hp
  have hi := D.index_eqDeriv hm ⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩
  rw [← hf, LinearMap.index] at hi
  rw [← hf] at hk
  have : Module.Finite ℝ (D.cod m ⧸ f.range) := (D.isFredholm_eqDeriv hm _).finite_coker
  rw [← hi, hk, show Function.Surjective f ↔ f.range = ⊤ from LinearMap.range_eq_top.symm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : finrank ℝ (D.cod m ⧸ f.range) = 0 := by
      have : Subsingleton (D.cod m ⧸ f.range) := Submodule.Quotient.subsingleton_iff.mpr h
      exact Module.finrank_zero_of_subsingleton
    simp [h0]
  · have h0 : finrank ℝ (D.cod m ⧸ f.range) = 0 := by
      simp only [sub_eq_self, Nat.cast_eq_zero,
        eq_comm (a := (finrank ℝ (D.linearSolutions p) : ℤ))] at h
      exact h
    have := Module.finrank_zero_iff.mp h0
    exact Submodule.Quotient.subsingleton_iff.mp this

/-- **One topology on the zeros**: smooth solutions that converge in an order converge in the
next. -/
theorem tendsto_embed_succ {k : ℕ} (hk : 4 ≤ k) {α : Type*} {l : Filter α} {u : α → S}
    {p : S}
    (hu : ∀ n, T (u n) + D.B (u n) (u n) + D.src = 0) (hp : T p + D.B p p + D.src = 0)
    (h : Tendsto (fun n => hT.embed k (u n)) l (𝓝 (hT.embed k p))) :
    Tendsto (fun n => hT.embed (k + 1) (u n)) l (𝓝 (hT.embed (k + 1) p)) := by
  have he : ∀ q : S, T q + D.B q q + D.src = 0 → hT.embed (k + 1) q =
      -(D.term k hk (hT.embed k q) (hT.embed k q)) - hT.embed k D.src -
        hT.shiftConst • hT.embed k q := fun q hq => by
    rw [hT.embed_succ_eq, SolvableOperator.scaleMap₂_embed, ← map_neg, ← map_sub]
    congr 2
    linear_combination (norm := abel) hq
  rw [he p hp]
  simp only [he _ (hu _)]
  refine ((Tendsto.neg ?_).sub_const _).sub (h.const_smul _)
  exact ((D.term k hk).isBoundedBilinearMap.continuous.tendsto _).comp (h.prodMk_nhds h)

end SemilinearEquation

end SpectralFlow
