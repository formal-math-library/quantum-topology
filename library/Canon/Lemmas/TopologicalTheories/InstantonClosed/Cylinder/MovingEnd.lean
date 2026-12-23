/-
An operator `d/dt + A(t) + B(t)` with a moving first order part, fixed near both ends and with
Green operators on short windows of time, has kernel and cokernel of finite dimension.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Fredholm theory with a moving first order part

When the operator of the equation `v' + A(t) v + B(t) v = f` changes with the time, a Green
operator is only available on windows of time on which `A` is close to a fixed operator.  Finitely
many windows and the two ends, glued by a partition of unity in the time, give a left and a right
parametrix whose errors are terms of order zero small at infinity applied after Green operators,
hence close to finite rank.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsPathOperator i A B G`: a Green operator of a moving
  equation.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_finiteDimensional_solutions_of_pieces`,
  `exists_finiteDimensional_cokernel_of_pieces`: kernel and cokernel from a partition of unity.
* `FarTopology.InstantonClosed.Cylinder.exists_finiteDimensional_solutions_moving`,
  `exists_finiteDimensional_cokernel_moving`: kernel and cokernel from windows and ends.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- A Green operator for the equation with the moving operator `A`, finite dimensional and
Lipschitz in time up to small errors. -/
structure IsPathOperator (i : S →ₗ[ℝ] H) (A : ℝ → S →ₗ[ℝ] H) (B : ℝ → H →L[ℝ] H)
    (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) : Prop where
  /-- It solves the equation. -/
  isWeak : ∀ f : ℝ →ᵇ H, IsWeakPath i A B f (G f)
  /-- Bounded solutions are unique. -/
  eq_zero : ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → v = 0
  /-- It is close to operators with values in spaces of finite dimension, Lipschitz in time. -/
  exists_low : ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
    FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
      ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|

variable {i : S →ₗ[ℝ] H} {A A' : ℝ → S →ₗ[ℝ] H} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- A Green operator of an end is one of the equation which does not move. -/
theorem IsEndOperator.isPathOperator {A : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H}
    (hG : IsEndOperator i A B₀ G) : IsPathOperator i (fun _ => A) (fun _ => B₀) G :=
  ⟨hG.isWeak, hG.eq_zero, hG.exists_low⟩

/-- A Green operator gives the bounded solution. -/
theorem IsPathOperator.apply_eq {B : ℝ → H →L[ℝ] H} (hG : IsPathOperator i A B G)
    {f v : ℝ →ᵇ H} (h : IsWeakPath i A B f v) : G f = v := by
  refine sub_eq_zero.1 (hG.eq_zero _ ?_)
  have h' := (hG.isWeak f).sub h
  rwa [sub_self] at h'

/-- Finitely many solutions add. -/
theorem IsWeakPath.sum {ι : Type*} {B : ℝ → H →L[ℝ] H} {f v : ι → ℝ → H} (s : Finset ι)
    (h : ∀ j ∈ s, IsWeakPath i A B (f j) (v j)) :
    IsWeakPath i A B (∑ j ∈ s, f j) (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun φ t => by simpa using hasDerivAt_const t (0 : ℝ)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- A cut-off and a term of order zero as one term of order zero, small at infinity. -/
theorem exists_pieceTerm {ξ d : ℝ → ℝ} (hξ : Continuous ξ) (hd : Continuous d) {C : ℝ}
    (hC : ∀ t, |ξ t| ≤ C ∧ |d t| ≤ C) (n : ℝ →ᵇ (H →L[ℝ] H))
    (hsmall : ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → |d t| + |ξ t| * ‖n t‖ ≤ η) :
    ∃ m : ℝ →ᵇ (H →L[ℝ] H), (∀ t x, m t x = d t • x + ξ t • n t x) ∧
      ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m t‖ ≤ η := by
  refine ⟨scalePath d hd (fun t => (hC t).2)
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)) +
    scalePath ξ hξ (fun t => (hC t).1) n, fun t x => by simp, fun η hη => ?_⟩
  obtain ⟨a, ha⟩ := hsmall η hη
  refine ⟨a, fun t ht => le_trans ?_ (ha t ht)⟩
  rw [BoundedContinuousFunction.add_apply, scalePath_apply, scalePath_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  · rw [norm_smul, Real.norm_eq_abs]

section Pieces

variable {J : Type*} [Fintype J] {B : ℝ →ᵇ (H →L[ℝ] H)} {Aj : J → ℝ → S →ₗ[ℝ] H}
  {Bj : J → ℝ →ᵇ (H →L[ℝ] H)} {Gj : J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} {ξ d : J → ℝ → ℝ} {C : ℝ}
  (hG : ∀ j, IsPathOperator i (Aj j) (Bj j) (Gj j))
  (hξ : ∀ j t, HasDerivAt (ξ j) (d j t) t) (hd : ∀ j, Continuous (d j))
  (hC : ∀ j t, |ξ j t| ≤ C ∧ |d j t| ≤ C) (hone : ∀ t, ∑ j, ξ j t = 1)
  (hA : ∀ j t, ξ j t ≠ 0 → A t = Aj j t)
  (hsmall : ∀ j, ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → |d j t| + |ξ j t| * ‖B t - Bj j t‖ ≤ η)

include hG hξ hd hC hone hA hsmall in
/-- **The kernel from pieces.**  The bounded solutions of the homogeneous equation are found from
the products of the cut-off terms with them, which a nearly finite rank matrix fixes. -/
theorem exists_finiteDimensional_solutions_of_pieces :
    ∃ K : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ K ∧
      ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → v ∈ K := by
  have hξc : ∀ j, Continuous (ξ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hξ j t).continuousAt
  choose m hm hms using fun j => exists_pieceTerm (hξc j) (hd j) (hC j) (Bj j - B) fun η hη => by
    obtain ⟨a, ha⟩ := hsmall j η hη
    exact ⟨a, fun t ht => by
      simpa [norm_sub_rev (Bj j t) (B t)] using ha t ht⟩
  set ζ : ℝ := 1 / (2 * (Fintype.card J + 1)) with hζ
  have hζ0 : 0 < ζ := by positivity
  choose F hF hFle using fun k j => exists_finiteRank_of_low (hG j).exists_low (m k) (hms k)
    (ContinuousLinearMap.id ℝ (ℝ →ᵇ H)) hζ0
  let K : Submodule ℝ (ℝ →ᵇ H) :=
    { carrier := {v | IsWeakPath i A B 0 v}
      zero_mem' := fun φ t => by simpa using hasDerivAt_const t (0 : ℝ)
      add_mem' := fun {x y} hx hy => by
        have h := hx.add hy
        rwa [add_zero] at h
      smul_mem' := fun c x hx => by
        have h := hx.smul c
        rwa [smul_zero] at h }
  refine ⟨K, ?_, fun v hv => hv⟩
  have hfix : ∀ v ∈ K, v = ∑ j, Gj j (mulOp (m j) v) := fun v hv => by
    let one : ℝ →ᵇ (H →L[ℝ] H) :=
      BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
    have hu : ∀ j, Gj j (mulOp (m j) v) =
        mulOp (scalePath (ξ j) (hξc j) (fun t => (hC j t).1) one) v := fun j => by
      refine (hG j).apply_eq ?_
      have h := (((show IsWeakPath i A B 0 v from hv).timeSmul (hξ j)).congr_operator
        (A := Aj j) fun t => (eq_or_ne (ξ j t) 0).imp (fun h0 => by simp [h0])
          fun h0 => (hA j t h0).symm).change (Bj j)
      convert h using 1
      · funext t
        simp [hm, smul_sub]
      · funext t
        simp [one]
    ext t
    simp only [hu, one, BoundedContinuousFunction.coe_sum, Finset.sum_apply, mulOp_apply,
      scalePath_apply, smul_apply, BoundedContinuousFunction.const_apply,
      ContinuousLinearMap.id_apply]
    rw [← Finset.sum_smul, hone t, one_smul]
  let Φ : K →ₗ[ℝ] ((p : J × J) → LinearMap.range (F p.1 p.2).toLinearMap) :=
    LinearMap.pi fun p => (F p.1 p.2).toLinearMap.rangeRestrict ∘ₗ
      (mulOp (m p.2)).toLinearMap ∘ₗ K.subtype
  have : ∀ p : J × J, FiniteDimensional ℝ (LinearMap.range (F p.1 p.2).toLinearMap) :=
    fun p => hF p.1 p.2
  refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun v hv => ?_)
  set w : J → (ℝ →ᵇ H) := fun j => mulOp (m j) v with hw
  have hF0 : ∀ k j, F k j (w j) = 0 := fun k j =>
    congrArg Subtype.val (congrFun hv (k, j))
  have hstep : ∀ k, ‖w k‖ ≤ ζ * ∑ j, ‖w j‖ := fun k => by
    have heq : w k = ∑ j, (mulOp (m k) ∘L Gj j ∘L ContinuousLinearMap.id ℝ _ - F k j) (w j) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hF0,
        sub_zero, ← map_sum]
      exact congrArg (mulOp (m k)) (hfix v v.2)
    rw [heq, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hFle k j) (norm_nonneg _)))
  have hnn : 0 ≤ ∑ j, ‖w j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hzero : ∑ j, ‖w j‖ = 0 := by
    have h1 : ∑ j, ‖w j‖ ≤ Fintype.card J * (ζ * ∑ j, ‖w j‖) := by
      refine (Finset.sum_le_sum fun k _ => hstep k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card J : ℝ) * ζ ≤ 1 / 2 := by
      rw [hζ, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hnn]
  have hw0 : ∀ j, w j = 0 := fun j => norm_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg _).1 hzero j (Finset.mem_univ j))
  refine Subtype.ext ((hfix v v.2).trans ?_)
  simp [show ∀ j, mulOp (m j) (v : ℝ →ᵇ H) = 0 from hw0]

include hG hξ hd hC hone hA hsmall in
/-- **The cokernel from pieces.**  The partition of unity after the Green operators is a right
parametrix. -/
theorem exists_finiteDimensional_cokernel_of_pieces [CompleteSpace H] :
    ∃ V : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ V ∧
      ∀ f : ℝ →ᵇ H, ∃ v g : ℝ →ᵇ H, IsWeakPath i A B g v ∧ f - g ∈ V := by
  have hξc : ∀ j, Continuous (ξ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hξ j t).continuousAt
  choose m hm hms using fun j => exists_pieceTerm (hξc j) (hd j) (hC j) (B - Bj j) fun η hη => by
    obtain ⟨a, ha⟩ := hsmall j η hη
    exact ⟨a, fun t ht => by simpa using ha t ht⟩
  set ζ : ℝ := 1 / (2 * (Fintype.card J + 1)) with hζ
  have hζ0 : 0 < ζ := by positivity
  choose F hF hFle using fun j => exists_finiteRank_of_low (hG j).exists_low (m j) (hms j)
    (ContinuousLinearMap.id ℝ (ℝ →ᵇ H)) hζ0
  set T := ∑ j, mulOp (m j) ∘L Gj j
  set K := ∑ j, F j
  have hsmallTK : ‖-(T - K)‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun j _ => ?_).trans_lt
      (b := ∑ _j : J, ζ) ?_)
    · simpa using hFle j
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hζ, ← mul_div_assoc, mul_one,
        div_lt_iff₀ (by positivity)]
      linarith
  set U := Units.oneSub (-(T - K)) hsmallTK
  have hfin : FiniteDimensional ℝ (LinearMap.range K.toLinearMap) := by
    have : ∀ j, FiniteDimensional ℝ (LinearMap.range (F j).toLinearMap) := hF
    refine Submodule.finiteDimensional_of_le
      (S₂ := ⨆ j, LinearMap.range (F j).toLinearMap) ?_
    rintro _ ⟨f, rfl⟩
    simp only [K, ContinuousLinearMap.coe_coe, sum_apply]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.mem_iSup_of_mem j ⟨f, rfl⟩
  refine ⟨LinearMap.range K.toLinearMap, hfin, fun f => ?_⟩
  set r := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) f
  have hr : r + (T r - K r) = f := by
    have h := congrArg (fun L : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) => L f) U.mul_inv
    simp only [U, r, Units.val_oneSub, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      neg_apply] at h ⊢
    refine Eq.trans ?_ h
    abel
  let one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
  refine ⟨∑ j, mulOp (scalePath (ξ j) (hξc j) (fun t => (hC j t).1) one) (Gj j r), r + T r, ?_,
    -r, ?_⟩
  · have hsum := IsWeakPath.sum (i := i) (A := A) (B := B) Finset.univ fun j _ =>
      ((((hG j).isWeak r).timeSmul (hξ j)).congr_operator (A := A) fun t =>
        (eq_or_ne (ξ j t) 0).imp (fun h0 => by simp [h0]) (hA j t)).change B
    convert hsum using 1
    · funext t
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, T, sum_apply,
        BoundedContinuousFunction.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        mulOp_apply, hm, BoundedContinuousFunction.sub_apply, sub_apply, map_smul,
        Finset.sum_add_distrib, ← Finset.sum_smul, hone t, one_smul]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    · funext t
      simp [one]
  · simp only [← hr, map_neg, ContinuousLinearMap.coe_coe]
    abel

end Pieces

section Windows

variable {a : ℝ} {Ap Am : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}
  {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hp : IsEndOperator i Ap Bp Gp)
  (hm : IsEndOperator i Am Bm Gm) (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am)
  (hBp : ∀ η > 0, ∃ c, ∀ t, c ≤ t → ‖B t - Bp‖ ≤ η)
  (hBm : ∀ η > 0, ∃ c, ∀ t, t ≤ -c → ‖B t - Bm‖ ≤ η)
  (hwin : ∀ t₀ ∈ Icc (-a) a, ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H) (B' : ℝ →ᵇ (H →L[ℝ] H))
    (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), IsPathOperator i A' B' G ∧
      ∀ t, |t - t₀| < η → A t = A' t)

include hp hm hAp hAm hBp hBm hwin in
/-- Finitely many windows and the two ends with a partition of unity in the time. -/
theorem exists_pieces :
    ∃ (N : ℕ) (Aj : Fin N ⊕ Bool → ℝ → S →ₗ[ℝ] H) (Bj : Fin N ⊕ Bool → ℝ →ᵇ (H →L[ℝ] H))
      (Gj : Fin N ⊕ Bool → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (ξ d : Fin N ⊕ Bool → ℝ → ℝ) (C : ℝ),
      (∀ j, IsPathOperator i (Aj j) (Bj j) (Gj j)) ∧ (∀ j t, HasDerivAt (ξ j) (d j t) t) ∧
        (∀ j, Continuous (d j)) ∧ (∀ j t, |ξ j t| ≤ C ∧ |d j t| ≤ C) ∧
        (∀ t, ∑ j, ξ j t = 1) ∧ (∀ j t, ξ j t ≠ 0 → A t = Aj j t) ∧
        ∀ j, ∀ η > 0, ∃ c, ∀ t, c ≤ |t| → |d j t| + |ξ j t| * ‖B t - Bj j t‖ ≤ η := by
  set a₁ := |a| + 1 with ha₁
  have ha : a ≤ a₁ := by linarith [le_abs_self a]
  have ha0 : 0 < a₁ := by positivity
  have hwin' : ∀ t₀ ∈ Icc (-a₁) a₁, ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H)
      (B' : ℝ →ᵇ (H →L[ℝ] H)) (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), IsPathOperator i A' B' G ∧
        ∀ t, |t - t₀| < η → A t = A' t := fun t₀ _ => by
    by_cases h1 : a < t₀
    · exact ⟨t₀ - a, by linarith, fun _ => Ap, BoundedContinuousFunction.const ℝ Bp, Gp,
        hp.isPathOperator, fun t ht => hAp t (by linarith [(abs_lt.1 ht).1])⟩
    by_cases h2 : t₀ < -a
    · exact ⟨-a - t₀, by linarith, fun _ => Am, BoundedContinuousFunction.const ℝ Bm, Gm,
        hm.isPathOperator, fun t ht => hAm t (by linarith [(abs_lt.1 ht).2])⟩
    exact hwin t₀ ⟨not_lt.1 h2, not_lt.1 h1⟩
  choose η hη A' B' G' hG' hA' using hwin'
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -a₁) (b := a₁))
    (c := fun t₀ : Icc (-a₁) a₁ => Metric.ball (t₀ : ℝ) (η t₀ t₀.2))
    (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hη x hx)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * a₁ / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set h := 2 * a₁ / N with hh
  have hh0 : 0 < h := by positivity
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  set x : ℕ → ℝ := fun k => -a₁ + k * h with hx
  have hxN : x N = a₁ := by
    simp only [hx, hh]
    field_simp
    ring
  have hxmem : ∀ k : Fin (N + 1), x k ∈ Icc (-a₁) a₁ := fun k => by
    refine ⟨by simp only [hx]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k : ℕ)) hh0.le],
      hxN ▸ ?_⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) hh0.le)
  choose w hw using fun k : Fin (N + 1) => hleb (x k) (hxmem k)
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  choose χ d hχ hdc hχ01 hχ0 hχ1 hdC hd0 using fun k : ℕ => hstep ((x k - h) / h)
  set σ : ℕ → ℝ → ℝ := fun k t => χ k (t / h) with hσ
  set τ : ℕ → ℝ → ℝ := fun k t => d k (t / h) / h with hτ
  have hσd : ∀ k t, HasDerivAt (σ k) (τ k t) t := fun k t => by
    simpa [hσ, hτ, div_eq_mul_inv, Function.comp_def] using
      (hχ k (t / h)).comp t ((hasDerivAt_id t).div_const h)
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    ((hdc k).comp (continuous_id.div_const h)).div_const h
  have hσ01 : ∀ k t, σ k t ∈ Icc (0 : ℝ) 1 := fun k t => hχ01 k _
  have hσ0 : ∀ k t, t ≤ x k - h → σ k t = 0 := fun k t ht =>
    hχ0 k _ ((div_le_div_iff_of_pos_right hh0).2 ht)
  have hσ1 : ∀ k t, x k ≤ t → σ k t = 1 := fun k t ht => hχ1 k _ (by
    rw [sub_div, div_self hh0.ne', sub_add_cancel]
    exact (div_le_div_iff_of_pos_right hh0).2 ht)
  have hτC : ∀ k t, |τ k t| ≤ Cd / h := fun k t => by
    simp only [hτ, abs_div, abs_of_pos hh0]
    exact (div_le_div_iff_of_pos_right hh0).2 (hdC k _)
  have hτ0 : ∀ k t, t < x k - h ∨ x k < t → τ k t = 0 := fun k t ht => by
    simp only [hτ, hd0 k (t / h) (by
      rcases ht with ht | ht
      · exact .inl ((div_lt_div_iff_of_pos_right hh0).2 ht)
      · right
        rw [sub_div, div_self hh0.ne', sub_add_cancel]
        exact (div_lt_div_iff_of_pos_right hh0).2 ht), zero_div]
  have hxsucc : ∀ k : ℕ, x (k + 1) = x k + h := fun k => by
    simp only [hx, Nat.cast_succ]
    ring
  let ξ : Fin (N + 1) ⊕ Bool → ℝ → ℝ := Sum.elim (fun k t => σ k t - σ (k + 1) t)
    fun s => if s then σ (N + 1) else fun t => 1 - σ 0 t
  let dξ : Fin (N + 1) ⊕ Bool → ℝ → ℝ := Sum.elim (fun k t => τ k t - τ (k + 1) t)
    fun s => if s then τ (N + 1) else fun t => -τ 0 t
  refine ⟨N + 1, Sum.elim (fun k => A' _ (w k).2) (fun s => if s then fun _ => Ap else fun _ => Am),
    Sum.elim (fun k => B' _ (w k).2)
      (fun s => BoundedContinuousFunction.const ℝ (if s then Bp else Bm)),
    Sum.elim (fun k => G' _ (w k).2) (fun s => if s then Gp else Gm), ξ, dξ,
    max 2 (2 * (Cd / h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (k | _ | _)
    · exact hG' _ (w k).2
    · exact hm.isPathOperator
    · exact hp.isPathOperator
  · rintro (k | _ | _) t
    · exact (hσd k t).sub (hσd (k + 1) t)
    · simpa [ξ, dξ] using (hσd 0 t).const_sub 1
    · simpa [ξ, dξ] using hσd (N + 1) t
  · rintro (k | _ | _)
    · exact (hτc k).sub (hτc (k + 1))
    · exact (hτc 0).neg
    · exact hτc (N + 1)
  · intro j t
    have hb : ∀ k, 0 ≤ σ k t ∧ σ k t ≤ 1 ∧ |τ k t| ≤ Cd / h := fun k =>
      ⟨(hσ01 k t).1, (hσ01 k t).2, hτC k t⟩
    have hCdh : 0 ≤ Cd / h := by positivity
    rcases j with k | _ | _ <;>
      simp only [ξ, dξ, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, abs_neg]
    · obtain ⟨a1, a2, a3⟩ := hb k
      obtain ⟨b1, b2, b3⟩ := hb (k + 1)
      exact ⟨le_max_of_le_left (abs_le.2 ⟨by linarith, by linarith⟩),
        le_max_of_le_right ((abs_sub _ _).trans (by linarith))⟩
    · obtain ⟨a1, a2, a3⟩ := hb 0
      exact ⟨le_max_of_le_left (abs_le.2 ⟨by linarith, by linarith⟩),
        le_max_of_le_right (a3.trans (by linarith))⟩
    · obtain ⟨a1, a2, a3⟩ := hb (N + 1)
      exact ⟨le_max_of_le_left (abs_le.2 ⟨by linarith, by linarith⟩),
        le_max_of_le_right (a3.trans (by linarith))⟩
  · intro t
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, ξ, Sum.elim_inl, Sum.elim_inr, if_true,
      Bool.false_eq_true, if_false]
    rw [Fin.sum_univ_eq_sum_range (fun k => σ k t - σ (k + 1) t),
      Finset.sum_range_sub' (fun k => σ k t)]
    ring
  · rintro (k | _ | _) t ht
    · refine hA' _ (w k).2 t (Metric.mem_ball.1 (hw k (Metric.mem_ball.2 ?_)))
      rw [Real.dist_eq, abs_lt]
      constructor
      · by_contra hc
        exact ht (by simp [ξ, hσ0 k t (by linarith), hσ0 (k + 1) t
          (by linarith [hxsucc k])])
      · by_contra hc
        exact ht (by simp [ξ, hσ1 k t (by linarith), hσ1 (k + 1) t
          (by linarith [hxsucc k])])
    · refine hAm t (not_lt.1 fun hlt => ht ?_)
      simp [ξ, hσ1 0 t (by simp only [hx, Nat.cast_zero, zero_mul, add_zero]; linarith)]
    · refine hAp t (not_lt.1 fun hlt => ht ?_)
      simp [ξ, hσ0 (N + 1) t (by linarith [hxsucc N])]
  · rintro (k | _ | _) η hη
    · refine ⟨a₁ + 3 * h, fun t ht => ?_⟩
      have hk := hxmem k
      have h0 : ξ (Sum.inl k) t = 0 ∧ dξ (Sum.inl k) t = 0 := by
        rcases le_abs.1 ht with ht | ht
        · simp [ξ, dξ, hσ1 k t (by linarith [hk.2]), hσ1 (k + 1) t (by linarith [hk.2, hxsucc k]),
            hτ0 k t (.inr (by linarith [hk.2])),
            hτ0 (k + 1) t (.inr (by linarith [hk.2, hxsucc k]))]
        · simp [ξ, dξ, hσ0 k t (by linarith [hk.1]), hσ0 (k + 1) t (by linarith [hk.1, hxsucc k]),
            hτ0 k t (.inl (by linarith [hk.1])),
            hτ0 (k + 1) t (.inl (by linarith [hk.1, hxsucc k]))]
      simp [h0.1, h0.2, hη.le]
    · obtain ⟨c, hc⟩ := hBm η hη
      refine ⟨max |c| (a₁ + 2 * h), fun t ht => ?_⟩
      have hx0 : x 0 = -a₁ := by simp [hx]
      rcases le_abs.1 ((le_max_right _ _).trans ht) with h' | h'
      · simp [ξ, dξ, hσ1 0 t (by linarith), hτ0 0 t (.inr (by linarith)), hη.le]
      · have hneg : t < 0 := by linarith
        have h'' := (le_max_left _ _).trans ht
        rw [abs_of_neg hneg] at h''
        simp only [ξ, dξ, Sum.elim_inr, Bool.false_eq_true, if_false,
          BoundedContinuousFunction.const_apply, hτ0 0 t (.inl (by linarith)),
          hσ0 0 t (by linarith), neg_zero, abs_zero, sub_zero, abs_one, one_mul, zero_add]
        exact hc t (by linarith [le_abs_self c])
    · obtain ⟨c, hc⟩ := hBp η hη
      refine ⟨max |c| (a₁ + 2 * h), fun t ht => ?_⟩
      have hxs := hxsucc N
      rcases le_abs.1 ((le_max_right _ _).trans ht) with h' | h'
      · have hpos : 0 ≤ t := by linarith
        have h'' := (le_max_left _ _).trans ht
        rw [abs_of_nonneg hpos] at h''
        simp only [ξ, dξ, Sum.elim_inr, if_true, BoundedContinuousFunction.const_apply,
          hτ0 (N + 1) t (.inr (by linarith)), hσ1 (N + 1) t (by linarith), abs_zero, abs_one,
          one_mul, zero_add]
        exact hc t (by linarith [le_abs_self c])
      · simp [ξ, dξ, hσ0 (N + 1) t (by linarith), hτ0 (N + 1) t (.inl (by linarith)), hη.le]

include hp hm hAp hAm hBp hBm hwin in
/-- **The kernel of a moving equation.**  The bounded solutions of the homogeneous equation form a
space of finite dimension. -/
theorem exists_finiteDimensional_solutions_moving :
    ∃ K : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ K ∧
      ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → v ∈ K := by
  obtain ⟨N, Aj, Bj, Gj, ξ, d, C, hG, hξ, hd, hC, hone, hA, hsmall⟩ :=
    exists_pieces hp hm hAp hAm hBp hBm hwin
  exact exists_finiteDimensional_solutions_of_pieces hG hξ hd hC hone hA hsmall

include hp hm hAp hAm hBp hBm hwin in
/-- **The cokernel of a moving equation.**  Up to a space of finite dimension every bounded
continuous right hand side has a bounded solution. -/
theorem exists_finiteDimensional_cokernel_moving [CompleteSpace H] :
    ∃ V : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ V ∧
      ∀ f : ℝ →ᵇ H, ∃ v g : ℝ →ᵇ H, IsWeakPath i A B g v ∧ f - g ∈ V := by
  obtain ⟨N, Aj, Bj, Gj, ξ, d, C, hG, hξ, hd, hC, hone, hA, hsmall⟩ :=
    exists_pieces hp hm hAp hAm hBp hBm hwin
  exact exists_finiteDimensional_cokernel_of_pieces hG hξ hd hC hone hA hsmall

end Windows

end FarTopology.InstantonClosed.Cylinder
