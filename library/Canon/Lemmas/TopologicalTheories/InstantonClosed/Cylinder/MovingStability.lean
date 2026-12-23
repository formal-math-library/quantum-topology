/-
The index of a moving equation does not change when the operator moves a little in windows.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations

/-!
# Stability of the index of a moving equation

The pairs of right hand sides and solutions of two operators are identified by `1 + N`, where `N`
replaces in each window the Green operator of the first by that of the second.  If these Green
operators are close in norm then so are the two projections to the right hand sides, and the index
is the same, although the operators differ by terms of first order, and unique solvability passes
from one to the other with a bound.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_windowCorrection`: the operator `N`.
* `FarTopology.InstantonClosed.Cylinder.exists_pos_pathIndex_eq`: stability of the index.
* `FarTopology.InstantonClosed.Cylinder.exists_norm_le_of_correction`: stability of unique
  solvability.
-/

open Set Filter Topology Module
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A A' : ℝ → S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}

section Windows

variable {J : Type*} [Fintype J] {Aj Aj' : J → ℝ → S →ₗ[ℝ] H} {Bj : J → ℝ →ᵇ (H →L[ℝ] H)}
  {Gj Gj' : J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} {ξ d η dη : J → ℝ → ℝ} {C : ℝ}
  (hd : ∀ j, Continuous (d j)) (hdη : ∀ j, Continuous (dη j))
  (hC : ∀ j t, |ξ j t| ≤ C ∧ |d j t| ≤ C ∧ |η j t| ≤ C ∧ |dη j t| ≤ C)
  (hξc : ∀ j, Continuous (ξ j)) (hηc : ∀ j, Continuous (η j))

variable (Bj) in
/-- The right hand side of the window `j` of a pair. -/
def windowRhs (B : ℝ →ᵇ (H →L[ℝ] H)) (j : J) :
    ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] (ℝ →ᵇ H) :=
  mulOp (scalePath (ξ j) (hξc j) (fun t => (hC j t).1)
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) ∘L
      ContinuousLinearMap.fst ℝ _ _ +
    mulOp (scalePath (d j) (hd j) (fun t => (hC j t).2.1)
        (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)) +
      scalePath (ξ j) (hξc j) (fun t => (hC j t).1) (Bj j - B)) ∘L
      ContinuousLinearMap.snd ℝ _ _

variable (Bj Gj Gj') in
/-- The change of a pair when the Green operators of the windows change. -/
def windowChange (B : ℝ →ᵇ (H →L[ℝ] H)) :
    ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)) :=
  ∑ j, ContinuousLinearMap.prod
    (mulOp (scalePath (dη j) (hdη j) (fun t => (hC j t).2.2.2)
        (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)) +
      scalePath (η j) (hηc j) (fun t => (hC j t).2.2.1) (B - Bj j)))
    (mulOp (scalePath (η j) (hηc j) (fun t => (hC j t).2.2.1)
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)))) ∘L
    (Gj' j - Gj j) ∘L windowRhs Bj hd hC hξc B j

variable (hξ : ∀ j t, HasDerivAt (ξ j) (d j t) t) (hη : ∀ j t, HasDerivAt (η j) (dη j t) t)
  (hηξ : ∀ j t, ξ j t ≠ 0 → η j t = 1) (hG : ∀ j, IsPathOperator i (Aj j) (Bj j) (Gj j))
  (hG' : ∀ j, IsPathOperator i (Aj' j) (Bj j) (Gj' j))
  (hA : ∀ j t, η j t ≠ 0 → A t = Aj j t) (hA' : ∀ j t, η j t ≠ 0 → A' t = Aj' j t)
  (hout : ∀ t, ∑ j, ξ j t ≠ 1 → A' t = A t)

include hξ hη hηξ hG hG' hA hA' hout in
/-- **The change maps the pairs of one operator to those of the other.** -/
theorem add_windowChange_mem {p : (ℝ →ᵇ H) × (ℝ →ᵇ H)} (hp : p ∈ weakGraph i A B) :
    p + windowChange Bj Gj Gj' hd hdη hC hξc hηc B p ∈ weakGraph i A' B := by
  obtain ⟨f, v⟩ := p
  set g : J → ℝ →ᵇ H := fun j => windowRhs Bj hd hC hξc B j (f, v)
  have hgv : ∀ j t, g j t = ξ j t • f t + d j t • v t + ξ j t • (Bj j - B) t (v t) := fun j t => by
    simp [g, windowRhs, smul_sub, add_assoc]
  -- the windows of the first operator give back the solution
  have hfix : ∀ j t, Gj j (g j) t = ξ j t • v t := fun j => by
    let u : ℝ →ᵇ H := mulOp (scalePath (ξ j) (hξc j) (fun t => (hC j t).1)
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) v
    have h := ((mem_weakGraph.1 hp).timeSmul (hξ j)).congr_operator (A := Aj j) fun t =>
      (eq_or_ne (ξ j t) 0).imp (fun h0 => by simp [h0]) fun h0 =>
        (hA j t (by rw [hηξ j t h0]; exact one_ne_zero)).symm
    have h' : IsWeakPath i (Aj j) (Bj j) (g j) u := by
      convert h.change (Bj j) using 1
      · funext t
        simp [hgv]
      · funext t
        simp [u]
    intro t
    rw [(hG j).apply_eq h']
    simp [u]
  -- outside the windows the two operators agree
  let rest : ℝ → ℝ := fun t => 1 - ∑ j, ξ j t
  have hrest : IsWeakPath i A' B (fun t => rest t • f t + (-∑ j, d j t) • v t)
      (fun t => rest t • v t) :=
    ((mem_weakGraph.1 hp).timeSmul fun t =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hξ j t).const_sub 1).congr_operator
        fun t => (eq_or_ne (∑ j, ξ j t) 1).imp (fun h => by simp [h]) (hout t)
  have hwin : ∀ j, IsWeakPath i A' B
      (fun t => η j t • g j t + dη j t • Gj' j (g j) t +
        η j t • (B t - Bj j t) (Gj' j (g j) t))
      (fun t => η j t • Gj' j (g j) t) := fun j => by
    have h := (((hG' j).isWeak (g j)).timeSmul (hη j)).congr_operator (A := A') fun t =>
      (eq_or_ne (η j t) 0).imp (fun h0 => by simp [h0]) fun h0 => hA' j t h0
    convert h.change B using 1
    funext t
    simp only [map_smul]
  have hsum := hrest.add (IsWeakPath.sum Finset.univ fun j _ => hwin j)
  have hηg : ∀ j t, η j t • g j t = g j t := fun j t => by
    rcases eq_or_ne (η j t) 1 with h1 | h1
    · rw [h1, one_smul]
    · have hz : ξ j =ᶠ[𝓝 t] fun _ => 0 :=
        eventually_of_mem ((isOpen_ne_fun (hηc j) continuous_const).mem_nhds h1)
          fun s hs => by_contra fun h => hs (hηξ j s h)
      have hd0 : d j t = 0 :=
        (hξ j t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz)
      simp [hgv, hd0, hz.eq_of_nhds]
  have hηv : ∀ j t, η j t • Gj j (g j) t = ξ j t • v t := fun j t => by
    rcases eq_or_ne (ξ j t) 0 with h0 | h0
    · simp [hfix, h0]
    · rw [hηξ j t h0, one_smul, hfix]
  have hdηv : ∀ j t, dη j t • Gj j (g j) t = 0 := fun j t => by
    rcases eq_or_ne (ξ j t) 0 with h0 | h0
    · simp [hfix, h0]
    · have he : η j =ᶠ[𝓝 t] fun _ => 1 :=
        eventually_of_mem ((isOpen_ne_fun (hξc j) continuous_const).mem_nhds h0)
          fun s hs => hηξ j s hs
      have : dη j t = 0 :=
        (hη j t).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq he)
      simp [this]
  have hchange : ∀ t, (windowChange Bj Gj Gj' hd hdη hC hξc hηc B (f, v)).1 t =
        ∑ j, (dη j t • (Gj' j (g j) t - Gj j (g j) t) +
          η j t • (B t - Bj j t) (Gj' j (g j) t - Gj j (g j) t)) ∧
      (windowChange Bj Gj Gj' hd hdη hC hξc hηc B (f, v)).2 t =
        ∑ j, η j t • (Gj' j (g j) t - Gj j (g j) t) := fun t => by
    constructor <;>
      simp [windowChange, g, sum_apply, Prod.fst_sum, Prod.snd_sum, map_sub, smul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hper : ∀ j t, η j t • g j t + dη j t • Gj' j (g j) t +
        η j t • (B t - Bj j t) (Gj' j (g j) t) =
      (dη j t • (Gj' j (g j) t - Gj j (g j) t) +
        η j t • (B t - Bj j t) (Gj' j (g j) t - Gj j (g j) t)) +
      (ξ j t • f t + d j t • v t) := fun j t => by
    rw [map_sub, smul_sub, smul_sub, hdηv, hηg, ← map_smul (B t - Bj j t) (η j t) (Gj j (g j) t),
      hηv, map_smul, hgv]
    simp only [sub_apply, BoundedContinuousFunction.sub_apply, smul_sub]
    abel
  rw [Prod.mk_add_mk, mem_weakGraph]
  convert hsum using 1
  · funext t
    simp only [rest, Pi.add_apply, Finset.sum_apply, BoundedContinuousFunction.coe_add,
      (hchange t).1, hper, Finset.sum_add_distrib, sub_smul, one_smul, neg_smul, ← Finset.sum_smul]
    abel
  · funext t
    simp only [rest, Pi.add_apply, Finset.sum_apply, BoundedContinuousFunction.coe_add,
      (hchange t).2, smul_sub, hηv, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
    abel

omit [InnerProductSpace ℝ H] in
/-- A sum of norms bounds the norm of a sum of products. -/
theorem norm_sum_comp_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : J → Y →L[ℝ] Z) (D : J → X →L[ℝ] Y) {K ζ : ℝ} (hK : ∀ j, ‖P j‖ ≤ K) (hζ : ∀ j, ‖D j‖ ≤ ζ)
    (hK0 : 0 ≤ K) : ‖∑ j, P j ∘L D j‖ ≤ Fintype.card J * (K * ζ) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hK j) (hζ j) (norm_nonneg (D j)) hK0)).trans ?_)
  simp

end Windows

/-- **A correction between the pairs of two operators**, from windows whose Green operators are
close. -/
theorem exists_windowCorrection {J : Type*} [Fintype J] {Bj : J → ℝ →ᵇ (H →L[ℝ] H)}
    {ξ d η dη : J → ℝ → ℝ} {C : ℝ} (hξ : ∀ j t, HasDerivAt (ξ j) (d j t) t)
    (hη : ∀ j t, HasDerivAt (η j) (dη j t) t) (hd : ∀ j, Continuous (d j))
    (hdη : ∀ j, Continuous (dη j))
    (hC : ∀ j t, |ξ j t| ≤ C ∧ |d j t| ≤ C ∧ |η j t| ≤ C ∧ |dη j t| ≤ C)
    (hηξ : ∀ j t, ξ j t ≠ 0 → η j t = 1) (B : ℝ →ᵇ (H →L[ℝ] H)) :
    ∃ K : ℝ, ∀ (A A' : ℝ → S →ₗ[ℝ] H) (Aj Aj' : J → ℝ → S →ₗ[ℝ] H)
      (Gj Gj' : J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (ζ : ℝ), (∀ j, ‖Gj' j - Gj j‖ ≤ ζ) →
      (∀ j, IsPathOperator i (Aj j) (Bj j) (Gj j)) →
      (∀ j, IsPathOperator i (Aj' j) (Bj j) (Gj' j)) →
      (∀ j t, η j t ≠ 0 → A t = Aj j t) → (∀ j t, η j t ≠ 0 → A' t = Aj' j t) →
      (∀ t, ∑ j, ξ j t ≠ 1 → A' t = A t) →
      ∃ N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)), ‖N‖ ≤ K * ζ ∧
        (∀ p ∈ weakGraph i A B, p + N p ∈ weakGraph i A' B) ∧
        ∀ p ∈ weakGraph i A' B, p - N p ∈ weakGraph i A B := by
  have hξc : ∀ j, Continuous (ξ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hξ j t).continuousAt
  have hηc : ∀ j, Continuous (η j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hη j t).continuousAt
  set P : J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) × (ℝ →ᵇ H) := fun j => ContinuousLinearMap.prod
    (mulOp (scalePath (dη j) (hdη j) (fun t => (hC j t).2.2.2)
        (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)) +
      scalePath (η j) (hηc j) (fun t => (hC j t).2.2.1) (B - Bj j)))
    (mulOp (scalePath (η j) (hηc j) (fun t => (hC j t).2.2.1)
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))))
  set R : ℝ := ∑ j, ‖P j‖
  set Q : ℝ := ∑ j, ‖windowRhs Bj hd hC hξc B j‖
  refine ⟨Fintype.card J * (R * Q), fun A A' Aj Aj' Gj Gj' ζ hζ hG hG' hA hA' hout =>
    ⟨windowChange Bj Gj Gj' hd hdη hC hξc hηc B, ?_,
      fun p hp => add_windowChange_mem hd hdη hC hξc hηc hξ hη hηξ hG hG' hA hA' hout hp,
      fun p hp => ?_⟩⟩
  · refine (norm_sum_comp_le P (fun j => (Gj' j - Gj j) ∘L windowRhs Bj hd hC hξc B j)
      (K := R) (ζ := ζ * Q) (fun j => Finset.single_le_sum (fun j _ => norm_nonneg (P j))
        (Finset.mem_univ j)) (fun j => ?_)
      (Finset.sum_nonneg fun j _ => norm_nonneg (P j))).trans_eq
      (by ring)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hζ j)
      (Finset.single_le_sum (fun j _ => norm_nonneg (windowRhs Bj hd hC hξc B j))
        (Finset.mem_univ j)) (norm_nonneg _) ((norm_nonneg (Gj' j - Gj j)).trans (hζ j)))
  · have h := add_windowChange_mem hd hdη hC hξc hηc hξ hη hηξ hG' hG hA' hA
      (fun t ht => (hout t ht).symm) hp
    convert h using 1
    rw [sub_eq_add_neg]
    congr 1
    simp only [windowChange, sum_apply, ← Finset.sum_neg_distrib,
      ContinuousLinearMap.comp_apply, ← map_neg, sub_apply, neg_sub]

/-- **Stability.**  A correction small enough keeps the index, for a second operator or term. -/
theorem exists_pos_pathIndex_eq [CompleteSpace H]
    (hcA : IsClosed (weakGraph i A B : Set ((ℝ →ᵇ H) × (ℝ →ᵇ H))))
    (hF : ContinuousLinearMap.IsFredholm (graphMap i A B)) :
    ∃ δ > 0, ∀ (A' : ℝ → S →ₗ[ℝ] H) (B' : ℝ →ᵇ (H →L[ℝ] H)),
      IsClosed (weakGraph i A' B' : Set ((ℝ →ᵇ H) × (ℝ →ᵇ H))) →
      ∀ N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)), ‖N‖ < δ →
      (∀ p ∈ weakGraph i A B, p + N p ∈ weakGraph i A' B') →
      (∀ p ∈ weakGraph i A' B', p - N p ∈ weakGraph i A B) →
      ContinuousLinearMap.IsFredholm (graphMap i A' B') ∧
        pathIndex i A' B' = pathIndex i A B := by
  have : CompleteSpace (weakGraph i A B) := hcA.completeSpace_coe
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (FloerAnalysis.eventually_isFredholm_index_eq hF)
  refine ⟨min δ 1, lt_min hδ one_pos, fun A' B' hcA' N hN hto hfrom => ?_⟩
  have : CompleteSpace (weakGraph i A' B') := hcA'.completeSpace_coe
  set X := weakGraph i A B
  set X' := weakGraph i A' B'
  let T : X →L[ℝ] X' := ((ContinuousLinearMap.id ℝ _ + N) ∘L X.subtypeL).codRestrict X'
    fun p => by simpa using hto p p.2
  let T' : X' →L[ℝ] X := ((ContinuousLinearMap.id ℝ _ - N) ∘L X'.subtypeL).codRestrict X
    fun p => by simpa using hfrom p p.2
  have hTT : ‖(1 : X' →L[ℝ] X') - T ∘L T'‖ < 1 := by
    have hN1 : ‖N‖ < 1 := hN.trans_le (min_le_right _ _)
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖N‖) fun p => ?_)
      (pow_lt_one₀ (norm_nonneg N) hN1 two_ne_zero)
    show ‖(p : (ℝ →ᵇ H) × (ℝ →ᵇ H)) - ((p - N p) + N (p - N p))‖ ≤ _
    rw [map_sub, sub_add_sub_cancel, sub_sub_cancel, sq, mul_assoc]
    exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left (N.le_opNorm _) (norm_nonneg N))
  have hsurj : Function.Surjective T := fun y => by
    set U := Units.oneSub ((1 : X' →L[ℝ] X') - T ∘L T') hTT
    have hU : (U : X' →L[ℝ] X') = T ∘L T' := by
      rw [Units.val_oneSub]
      exact sub_sub_cancel (1 : X' →L[ℝ] X') (T ∘L T')
    refine ⟨T' ((↑U⁻¹ : X' →L[ℝ] X') y), ?_⟩
    show (T ∘L T') ((↑U⁻¹ : X' →L[ℝ] X') y) = y
    rw [← hU, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun p hp => by
    have h0 : (p : (ℝ →ᵇ H) × (ℝ →ᵇ H)) + N p = 0 := congrArg Subtype.val hp
    refine Subtype.ext (norm_le_zero_iff.1 ?_)
    have h1 : ‖(p : (ℝ →ᵇ H) × (ℝ →ᵇ H))‖ ≤ ‖N‖ * ‖(p : (ℝ →ᵇ H) × (ℝ →ᵇ H))‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      exact N.le_opNorm _
    nlinarith [norm_nonneg (p : (ℝ →ᵇ H) × (ℝ →ᵇ H)), hN.trans_le (min_le_right δ 1)]
  set e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)
  have he : (e : X →L[ℝ] X') = T := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hclose : dist (graphMap i A' B' ∘L T) (graphMap i A B) < δ := by
    refine (dist_eq_norm (E := X →L[ℝ] (ℝ →ᵇ H)) _ _).trans_lt ?_
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun p => ?_)
      (hN.trans_le (min_le_left _ _))
    show ‖(p : (ℝ →ᵇ H) × (ℝ →ᵇ H)).1 + (N p).1 - (p : (ℝ →ᵇ H) × (ℝ →ᵇ H)).1‖ ≤ _
    rw [add_sub_cancel_left]
    exact (norm_fst_le _).trans (N.le_opNorm _)
  obtain ⟨hFT, hind⟩ := hball hclose
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hFT e.symm
    (ContinuousLinearEquiv.refl ℝ (ℝ →ᵇ H))
  have heq : (ContinuousLinearEquiv.refl ℝ (ℝ →ᵇ H) : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) ∘L
      (graphMap i A' B' ∘L T) ∘L (e.symm : X' →L[ℝ] X) = graphMap i A' B' := by
    refine ContinuousLinearMap.ext fun p => ?_
    show graphMap i A' B' (T (e.symm p)) = graphMap i A' B' p
    rw [← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  rw [heq] at h1 h2
  exact ⟨h1, by rw [pathIndex_eq_index_graphMap, pathIndex_eq_index_graphMap, h2, hind]⟩

/-- **Unique solvability is stable**: a correction small against the operator of solutions gives
one of the other equation of at most twice the bound and one more. -/
theorem exists_norm_le_of_correction [CompleteSpace H] {G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG₀ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v ↔ v = G₀ f)
    {N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H))} (hN : ‖N‖ * (‖G₀‖ + 1) ≤ 1 / 2)
    (hto : ∀ p ∈ weakGraph i A B, p + N p ∈ weakGraph i A' B)
    (hfrom : ∀ p ∈ weakGraph i A' B, p - N p ∈ weakGraph i A B) (f : ℝ →ᵇ H) :
    ∃ v : ℝ →ᵇ H, IsWeakPath i A' B f v ∧ ‖v‖ ≤ (2 * ‖G₀‖ + 1) * ‖f‖ ∧
      ∀ w : ℝ →ᵇ H, IsWeakPath i A' B f w → w = v := by
  have hbound : ∀ f w : ℝ →ᵇ H, IsWeakPath i A' B f w → ‖w‖ ≤ (2 * ‖G₀‖ + 1) * ‖f‖ :=
    fun f w hw => by
    have h := (hG₀ _ _).1 (mem_weakGraph.1 (hfrom (f, w) (mem_weakGraph.2 hw)))
    have h' : w = G₀ f - G₀ (N (f, w)).1 + (N (f, w)).2 := by
      rw [← map_sub, ← h, sub_add_cancel]
    have hn : ‖N (f, w)‖ ≤ ‖N‖ * (‖f‖ + ‖w‖) := (N.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (norm_nonneg w))
        (le_add_of_nonneg_left (norm_nonneg f))) (norm_nonneg N))
    have hle : ‖w‖ ≤ ‖G₀‖ * ‖f‖ + ‖N‖ * (‖G₀‖ + 1) * (‖f‖ + ‖w‖) := by
      conv_lhs => rw [h']
      refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
        (G₀.le_opNorm f) ((G₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_fst_le _).trans hn) (norm_nonneg G₀))))) ((norm_snd_le _).trans hn)).trans_eq ?_)
      ring
    nlinarith [mul_le_mul_of_nonneg_right hN (add_nonneg (norm_nonneg f) (norm_nonneg w))]
  -- right hand sides of corrected pairs fill the space
  let E : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
    -(ContinuousLinearMap.fst ℝ _ _ ∘L N ∘L (ContinuousLinearMap.id ℝ _).prod G₀)
  have hE : ‖E‖ < 1 := by
    refine lt_of_le_of_lt ?_ (hN.trans_lt (by norm_num : (1 : ℝ) / 2 < 1))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    simp only [E, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, norm_neg]
    refine (norm_fst_le _).trans ((N.le_opNorm _).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg N)
    refine max_le ?_ ((G₀.le_opNorm g).trans ?_) <;>
      nlinarith [norm_nonneg g, norm_nonneg G₀]
  set U := Units.oneSub E hE
  set g := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) f
  have hg : g + (N (g, G₀ g)).1 = f := by
    have h : (U : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) g = f := by
      rw [← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
    simpa [U, E] using h
  have hv := mem_weakGraph.1 (hto (g, G₀ g) (mem_weakGraph.2 ((hG₀ _ _).2 rfl)))
  rw [hg] at hv
  refine ⟨_, hv, hbound _ _ hv, fun w hw => sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
  have h0 := hbound 0 (w - (G₀ g + (N (g, G₀ g)).2)) (by simpa using hw.sub hv)
  simpa using h0

end FarTopology.InstantonClosed.Cylinder
