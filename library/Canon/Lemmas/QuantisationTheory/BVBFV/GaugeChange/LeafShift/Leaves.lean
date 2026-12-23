/-
The changes of representatives and of the propagator of a change of leaves.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Pairs
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Products
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Representatives

/-!
# The exact changes given by test forms

Test forms `β t` with targets give exact changes of the representatives, the derivatives `dβ t`,
and the sum of their products with the dual representatives, whose derivative is the change of the
kernel for representatives moved on one side.

## Main definitions

* `QuantisationTheory.BVBFV.leafA`, `QuantisationTheory.BVBFV.leafB`: the changes.
* `QuantisationTheory.BVBFV.leafEdge`: the products.

## Main results

* `QuantisationTheory.BVBFV.extDeriv_leafEdge`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)

omit [Fintype T] in
include hp htarget in
/-- The derivative of a test form has the degree of its target. -/
theorem probeDegree_target (t : T) : probeDegree n p inA (t, true) = W.deg (target t) := by
  have := htarget t
  have := hp t
  have := W.deg_le (target t)
  cases hb : inA t <;> simp [probeDegree, hb] at * <;> omega

variable (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

/-- A test form has Dirichlet conditions on the part of its side. -/
def leafPrimA (t : T) (h : inA t = false) :
    relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p t) :=
  ⟨β t, hβ t, fun y hy => hβ0 t y (by rw [h]; exact fun hy' => hy' hy)⟩

/-- A test form has Dirichlet conditions on the part of its side. -/
def leafPrimB (t : T) (h : inA t = true) :
    relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (p t) :=
  ⟨β t, hβ t, fun y hy => hβ0 t y (by rw [h]; exact hy)⟩

omit [Fintype T] in
include hβ hβ0 in
/-- The derivative for the `A`-fields is exact. -/
theorem probeChi_true_exact (t : T) :
    probeChi inA β (t, true) ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (probeDegree n p inA (t, true)) := by
  unfold probeChi
  split
  next h => exact castForm_mem_relativeExactForms _ ⟨leafPrimA hβ hβ0 t h, rfl⟩
  next => exact Submodule.zero_mem _

omit [Fintype T] in
include hβ hβ0 in
/-- The derivative for the `B`-fields is exact. -/
theorem probeChiDual_true_exact (t : T) :
    probeChiDual inA hp β (t, true) ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
      (n + 1 - probeDegree n p inA (t, true)) := by
  unfold probeChiDual
  split
  next h => exact castForm_mem_relativeExactForms _ ⟨leafPrimB hβ hβ0 t h, rfl⟩
  next => exact Submodule.zero_mem _

/-- An exact form is relative. -/
theorem mem_relativeForms_of_exact {s : Set P.N} (hs : IsClopen s) {q : ℕ}
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : η ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) :
    η ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q := by
  cases q with
  | zero =>
    obtain rfl := (Submodule.mem_bot ℝ).1 h
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨ν, rfl⟩ := h
    exact extDeriv_mem_relativeForms hs ν

open Classical in
/-- The change of the representative of `r` for the `A`-fields. -/
def leafA (r : W.Res) : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r) :=
  ∑ t, if h : target t = r then
    ⟨castForm ((probeDegree_target W (hp := hp) target htarget t).trans (congrArg W.deg h))
        (probeChi inA β (t, true)),
      mem_relativeForms_of_exact P.isClopen_aPart
        (castForm_mem_relativeExactForms _ (probeChi_true_exact hβ hβ0 t))⟩
  else 0

open Classical in
/-- The change of the representative of `r` for the `B`-fields. -/
def leafB (r : W.Res) :
    relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r) :=
  ∑ t, if h : target t = r then
    ⟨castForm (congrArg (n + 1 - ·)
        ((probeDegree_target W (hp := hp) target htarget t).trans (congrArg W.deg h)))
        (probeChiDual inA hp β (t, true)),
      mem_relativeForms_of_exact P.isClopen_aPart.compl
        (castForm_mem_relativeExactForms _ (probeChiDual_true_exact hβ hβ0 t))⟩
  else 0

include htarget hβ hβ0 in
/-- The change for the `A`-fields is exact. -/
theorem leafA_exact (r : W.Res) : (leafA W (hp := hp) target htarget hβ hβ0 r).1 ∈
    relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r) := by
  rw [leafA, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  split
  next h => exact castForm_mem_relativeExactForms _ (probeChi_true_exact hβ hβ0 t)
  next => exact Submodule.zero_mem _

include htarget hβ hβ0 in
/-- The change for the `B`-fields is exact. -/
theorem leafB_exact (r : W.Res) : (leafB W (hp := hp) target htarget hβ hβ0 r).1 ∈
    relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r) := by
  rw [leafB, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  split
  next h => exact castForm_mem_relativeExactForms _ (probeChiDual_true_exact hβ hβ0 t)
  next => exact Submodule.zero_mem _

open Classical in
/-- The values of the change for the `A`-fields. -/
theorem leafA_apply (r : W.Res) (x : P.M)
    (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) :
    (leafA W (hp := hp) target htarget hβ hβ0 r).1 x w =
      ∑ t ∈ Finset.univ.filter (fun t => target t = r ∧ true = !inA t),
        wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr (t, true)) x⟩] w := by
  show evaluation x w (leafA W (hp := hp) target htarget hβ hβ0 r) = _
  rw [leafA, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : target t = r
  · rw [dif_pos h]
    cases hb : inA t
    · rw [if_pos ⟨h, rfl⟩]
      exact castForm_apply_eq_wedgeValue _ _ x w
    · rw [if_neg (by simp)]
      show castForm _ (probeChi inA β (t, true)) x w = 0
      rw [castForm_apply_eq_wedgeValue, probeChi, dif_neg (by simp [hb])]
      exact wedgeValue_eq_zero_of_mem (List.mem_singleton_self _) w
  · rw [dif_neg h, if_neg fun h' => h h'.1]
    rfl

open Classical in
/-- The values of the change for the `B`-fields. -/
theorem leafB_apply (r : W.Res) (x : P.M)
    (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) :
    (leafB W (hp := hp) target htarget hβ hβ0 r).1 x w =
      ∑ t ∈ Finset.univ.filter (fun t => target t = r ∧ false = !inA t),
        wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr (t, true)) x⟩] w := by
  show evaluation x w (leafB W (hp := hp) target htarget hβ hβ0 r) = _
  rw [leafB, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : target t = r
  · rw [dif_pos h]
    cases hb : inA t
    · rw [if_neg (by simp)]
      show castForm _ (probeChiDual inA hp β (t, true)) x w = 0
      rw [castForm_apply_eq_wedgeValue, probeChiDual, dif_neg (by simp [hb])]
      exact wedgeValue_eq_zero_of_mem (List.mem_singleton_self _) w
    · rw [if_pos ⟨h, rfl⟩]
      exact castForm_apply_eq_wedgeValue _ _ x w
  · rw [dif_neg h, if_neg fun h' => h h'.1]
    rfl

/-- The left coordinate of a pair is one degree below the right one. -/
theorem deg_leafPair (hp : ∀ t, p t ≤ n)
    (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1) (t : T) :
    (withTests W inA hp β).deg (leafPairLeft W target t) +
      (n + 1 - (withTests W inA hp β).deg (leafPairRight W target t)) = n := by
  have := htarget t
  have := hp t
  have := W.deg_le (target t)
  cases hb : inA t <;>
    simp [leafPairLeft, leafPairRight, withTests, probeDegree, hb] at * <;> omega

/-- The products of a change of leaves. -/
def leafEdge : P.PairForm n :=
  ∑ t, ((leafPairSign n p inA t : ℝ) *
      (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1)) •
    castForm (deg_leafPair W target hp htarget t)
      (externalWedge ((withTests W inA hp β).chi (leafPairLeft W target t))
        ((withTests W inA hp β).chiDual (leafPairRight W target t)))

/-- The values of the products. -/
theorem leafEdge_apply (q : P.M × P.M)
    (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    leafEdge W (hp := hp) (β := β) target htarget q u = ∑ t, (leafPairSign n p inA t : ℝ) *
      (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1) *
        crossValue ((withTests W inA hp β).chi (leafPairLeft W target t) q.1)
          ((withTests W inA hp β).chiDual (leafPairRight W target t) q.2) u := by
  simp only [leafEdge, Finset.sum_apply]
  refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
  exact congrArg (_ * ·) (crossValue_eq_externalWedge (deg_leafPair W target hp htarget t)
    ((withTests W inA hp β).chi (leafPairLeft W target t))
    ((withTests W inA hp β).chiDual (leafPairRight W target t)) q u).symm

include htarget hβ in
/-- The products are smooth. -/
theorem isSmoothForm_leafEdge : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (leafEdge W (hp := hp) (β := β) target htarget) := by
  show leafEdge W (hp := hp) (β := β) target htarget ∈
    smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) n
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  exact isSmoothForm_castForm _ (isSmoothForm_externalWedge
    (isSmoothForm_chi_withTests W hβ _) (isSmoothForm_chiDual_withTests W hβ _))

include hβ hβ0 in
/-- The first factor of a pair has Dirichlet conditions on `∂₁M`. -/
theorem chi_leafPairLeft_mem (t : T) :
    (withTests W inA hp β).chi (leafPairLeft W target t) ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n)
      P.incl P.aPart ((withTests W inA hp β).deg (leafPairLeft W target t)) := by
  cases hb : inA t
  · have e : (leafPairLeft W target t : (withTests W inA hp β).Res) = Sum.inr (t, false) :=
      congrArg (cond · _ _) hb
    rw [e]
    show probeChi inA β (t, false) ∈
      relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (probeDegree n p inA (t, false))
    rw [probeChi, dif_pos hb]
    exact castForm_mem_relativeForms _ (leafPrimA hβ hβ0 t hb)
  · have e : (leafPairLeft W target t : (withTests W inA hp β).Res) = Sum.inl (target t) :=
      congrArg (cond · _ _) hb
    rw [e]
    exact (W.chi (target t)).2

include hβ hβ0 in
/-- The second factor of a pair has Dirichlet conditions on `∂₂M`. -/
theorem chiDual_leafPairRight_mem (t : T) :
    (withTests W inA hp β).chiDual (leafPairRight W target t) ∈ relativeForms (𝓡∂ (n + 1)) P.M
      (𝓡 n) P.incl P.bPart
        (n + 1 - (withTests W inA hp β).deg (leafPairRight W target t)) := by
  cases hb : inA t
  · have e : (leafPairRight W target t : (withTests W inA hp β).Res) = Sum.inl (target t) :=
      congrArg (cond · _ _) hb
    rw [e]
    exact (W.chiDual (target t)).2
  · have e : (leafPairRight W target t : (withTests W inA hp β).Res) = Sum.inr (t, false) :=
      congrArg (cond · _ _) hb
    rw [e]
    show probeChiDual inA hp β (t, false) ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
      (n + 1 - probeDegree n p inA (t, false))
    rw [probeChiDual, dif_pos hb]
    exact castForm_mem_relativeForms _ (leafPrimB hβ hβ0 t hb)

include htarget hβ hβ0 in
/-- The products vanish with the first point on `∂₁M`. -/
theorem leafEdge_aPart (z : P.N) (hz : z ∈ P.aPart) (y : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y) :
    leafEdge W (hp := hp) (β := β) target htarget (P.incl z, y)
      (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 := by
  refine (leafEdge_apply W target htarget _ _).trans
    (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ ?_)
  let A : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.fst ℝ _ _)
  have hA : (show EuclideanSpace ℝ (Fin (n + 1))
      [⋀^Fin ((withTests W inA hp β).deg (leafPairLeft W target t))]→L[ℝ] ℝ from
      (withTests W inA hp β).chi (leafPairLeft W target t) (P.incl z)).compContinuousLinearMap A =
        0 := ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun
      ((chi_leafPairLeft_mem W target hβ hβ0 t).2 z hz) fun i => (v i).1
  exact crossValue_eq_zero_left _ _ A (ContinuousLinearMap.snd ℝ _ _) hA fun i => (u i, w i)

include htarget hβ hβ0 in
/-- The products vanish with the second point on `∂₂M`. -/
theorem leafEdge_bPart (z : P.N) (hz : z ∈ P.bPart) (x : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x) :
    leafEdge W (hp := hp) (β := β) target htarget (x, P.incl z)
      (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  refine (leafEdge_apply W target htarget _ _).trans
    (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ ?_)
  let B : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.snd ℝ _ _)
  have hB : (show EuclideanSpace ℝ (Fin (n + 1))
      [⋀^Fin (n + 1 - (withTests W inA hp β).deg (leafPairRight W target t))]→L[ℝ] ℝ from
      (withTests W inA hp β).chiDual (leafPairRight W target t)
        (P.incl z)).compContinuousLinearMap B = 0 :=
    ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun
      ((chiDual_leafPairRight_mem W target hβ hβ0 t).2 z hz) fun i => (v i).2
  exact crossValue_eq_zero_right _ _ (ContinuousLinearMap.fst ℝ _ _) B hB fun i => (w i, u i)

/-- Zero as a first factor. -/
theorem crossValue_zero_left {i j N : ℕ}
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin j]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin i]→L[ℝ] ℝ) b w = 0 := by
  refine wedgeValue_eq_zero_of_mem (List.mem_cons.2 (Or.inl (congrArg (Sigma.mk i) ?_))) w
  ext v
  simp

/-- Zero as a second factor. -/
theorem crossValue_zero_right {i j N : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin i]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin j]→L[ℝ] ℝ) w = 0 := by
  refine wedgeValue_eq_zero_of_mem
    (List.mem_cons_of_mem _ (List.mem_singleton.2 (congrArg (Sigma.mk j) ?_))) w
  ext v
  simp

open Classical in
/-- The change for the `A`-fields as a first factor. -/
theorem crossValue_leafA (r : W.Res) (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((leafA W (hp := hp) target htarget hβ hβ0 r).1 x.1) ((W.chiDual r).1 x.2) w =
      ∑ t, if target t = r then
        crossValue (probeChi inA β (t, true) x.1) ((W.chiDual r).1 x.2) w else 0 := by
  have hdeg : W.deg r + (n + 1 - W.deg r) = n + 1 := by have := W.deg_le r; omega
  rw [← crossLeft_apply hdeg (leafA W (hp := hp) target htarget hβ hβ0 r).1 (W.chiDual r).1 x w,
    leafA, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split
  next h =>
    exact (crossLeft_apply hdeg _ _ x w).trans (crossValue_castForm_left _ _ _ _ w)
  next h => exact map_zero _

open Classical in
/-- The change for the `B`-fields as a second factor. -/
theorem crossValue_leafB (r : W.Res) (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((W.chi r).1 x.1) ((leafB W (hp := hp) target htarget hβ hβ0 r).1 x.2) w =
      ∑ t, if target t = r then
        crossValue ((W.chi r).1 x.1) (probeChiDual inA hp β (t, true) x.2) w else 0 := by
  have hdeg : W.deg r + (n + 1 - W.deg r) = n + 1 := by have := W.deg_le r; omega
  rw [← crossRight_apply hdeg (W.chi r).1 (leafB W (hp := hp) target htarget hβ hβ0 r).1 x w,
    leafB, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split
  next h =>
    exact (crossRight_apply hdeg _ _ x w).trans (crossValue_castForm _ _ _ _ w)
  next h => exact map_zero _

include htarget in
/-- One pair, differentiated. -/
theorem leafEdge_term (hW : ∀ r s, W.differential r s = 0) (t : T) (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    (leafPairSign n p inA t : ℝ) *
        (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1) *
      (crossValue (Manifold.extDeriv (𝓡∂ (n + 1))
          ((withTests W inA hp β).chi (leafPairLeft W target t)) x.1)
          ((withTests W inA hp β).chiDual (leafPairRight W target t) x.2) w +
        (-1) ^ (withTests W inA hp β).deg (leafPairLeft W target t) *
          crossValue ((withTests W inA hp β).chi (leafPairLeft W target t) x.1)
            (Manifold.extDeriv (𝓡∂ (n + 1))
              ((withTests W inA hp β).chiDual (leafPairRight W target t)) x.2) w) =
      -((-1) ^ (n + (n + 1) * W.deg (target t)) *
        (crossValue (probeChi inA β (t, true) x.1) ((W.chiDual (target t)).1 x.2) w +
          crossValue ((W.chi (target t)).1 x.1) (probeChiDual inA hp β (t, true) x.2) w)) := by
  have hcast : ∀ {i j : ℕ} (h : i = j)
      (η : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin i]→L[ℝ] ℝ),
      Manifold.extDeriv (𝓡∂ (n + 1)) (castForm h η) =
        castForm (congrArg (· + 1) h) (Manifold.extDeriv (𝓡∂ (n + 1)) η) :=
    fun h η => FieldTheoryResults.BV.extDeriv_castForm h η
  have ht := htarget t
  have := hp t
  have := W.deg_le (target t)
  have hsign : ∀ z : ℤ, ((((z.negOnePow : ℤˣ) : ℤ)) : ℝ) = (-1 : ℝ) ^ z := fun z =>
    Int.cast_negOnePow ℝ z
  cases hb : inA t
  · rw [hb, cond_false] at ht
    have el : (leafPairLeft W target t : (withTests W inA hp β).Res) = Sum.inr (t, false) :=
      congrArg (cond · _ _) hb
    have er : (leafPairRight W target t : (withTests W inA hp β).Res) = Sum.inl (target t) :=
      congrArg (cond · _ _) hb
    rw [el, er]
    show (leafPairSign n p inA t : ℝ) * (-1) ^ (probeDegree n p inA (t, false) + 1) *
      (crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (probeChi inA β (t, false)) x.1)
          ((W.chiDual (target t)).1 x.2) w +
        (-1) ^ probeDegree n p inA (t, false) *
          crossValue (probeChi inA β (t, false) x.1)
            (Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual (target t)).1 x.2) w) = _
    have v₁ : crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (probeChi inA β (t, false)) x.1)
        ((W.chiDual (target t)).1 x.2) w =
          crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (β t) x.1) ((W.chiDual (target t)).1 x.2) w :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue (f x.1) ((W.chiDual (target t)).1 x.2) w)
          ((congrArg (Manifold.extDeriv (𝓡∂ (n + 1))) (dif_pos hb)).trans (hcast _ _))).trans
        (crossValue_castForm_left _ _ _ _ w)
    have v₂ : crossValue (probeChi inA β (t, false) x.1)
        (Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual (target t)).1 x.2) w = 0 :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue (probeChi inA β (t, false) x.1) (f x.2) w)
          (extDeriv_chiDual_of_zero W hW (target t))).trans (crossValue_zero_right _ w)
    have v₃ : crossValue (probeChi inA β (t, true) x.1) ((W.chiDual (target t)).1 x.2) w =
        crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (β t) x.1) ((W.chiDual (target t)).1 x.2) w :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue (f x.1) ((W.chiDual (target t)).1 x.2) w) (dif_pos hb)).trans
        (crossValue_castForm_left _ _ _ _ w)
    have v₄ : crossValue ((W.chi (target t)).1 x.1) (probeChiDual inA hp β (t, true) x.2) w = 0 :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue ((W.chi (target t)).1 x.1) (f x.2) w)
          (dif_neg (by simp [hb]))).trans (crossValue_zero_right _ w)
    rw [v₁, v₂, v₃, v₄, mul_zero, add_zero]
    rw [← neg_mul]
    refine congrArg (· * _) ?_
    rw [leafPairSign, hb, cond_false, hsign, ← zpow_natCast (-1 : ℝ) (_ + 1),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_natCast (-1 : ℝ) (n + _),
      ← neg_one_mul ((-1 : ℝ) ^ _), ← zpow_one_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← hsign, ← hsign]
    refine congrArg (fun u : ℤˣ => (((u : ℤ)) : ℝ)) ((Int.negOnePow_eq_iff _ _).2 ?_)
    simp only [probeDegree, hb, cond_false, Bool.toNat_false, add_zero, ht]
    push_cast
    exact ⟨-(n : ℤ), by ring⟩
  · rw [hb, cond_true] at ht
    have el : (leafPairLeft W target t : (withTests W inA hp β).Res) = Sum.inl (target t) :=
      congrArg (cond · _ _) hb
    have er : (leafPairRight W target t : (withTests W inA hp β).Res) = Sum.inr (t, false) :=
      congrArg (cond · _ _) hb
    rw [el, er]
    show (leafPairSign n p inA t : ℝ) * (-1) ^ (W.deg (target t) + 1) *
      (crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi (target t)).1 x.1)
          (probeChiDual inA hp β (t, false) x.2) w +
        (-1) ^ W.deg (target t) * crossValue ((W.chi (target t)).1 x.1)
            (Manifold.extDeriv (𝓡∂ (n + 1)) (probeChiDual inA hp β (t, false)) x.2) w) = _
    have v₁ : crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi (target t)).1 x.1)
        (probeChiDual inA hp β (t, false) x.2) w = 0 :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue (f x.1) (probeChiDual inA hp β (t, false) x.2) w)
          (extDeriv_chi_of_zero W hW (target t))).trans (crossValue_zero_left _ w)
    have v₂ : crossValue ((W.chi (target t)).1 x.1)
        (Manifold.extDeriv (𝓡∂ (n + 1)) (probeChiDual inA hp β (t, false)) x.2) w =
          crossValue ((W.chi (target t)).1 x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) (β t) x.2) w :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue ((W.chi (target t)).1 x.1) (f x.2) w)
          ((congrArg (Manifold.extDeriv (𝓡∂ (n + 1))) (dif_pos hb)).trans (hcast _ _))).trans
        (crossValue_castForm _ _ _ _ w)
    have v₃ : crossValue (probeChi inA β (t, true) x.1) ((W.chiDual (target t)).1 x.2) w = 0 :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue (f x.1) ((W.chiDual (target t)).1 x.2) w)
          (dif_neg (by simp [hb]))).trans (crossValue_zero_left _ w)
    have v₄ : crossValue ((W.chi (target t)).1 x.1) (probeChiDual inA hp β (t, true) x.2) w =
        crossValue ((W.chi (target t)).1 x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) (β t) x.2) w :=
      (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin _]→L[ℝ] ℝ =>
        crossValue ((W.chi (target t)).1 x.1) (f x.2) w) (dif_pos hb)).trans
        (crossValue_castForm _ _ _ _ w)
    rw [v₁, v₂, v₃, v₄, zero_add, zero_add, ← mul_assoc]
    rw [← neg_mul]
    refine congrArg (· * _) ?_
    have hd : (W.deg (target t) : ℤ) = (n : ℤ) - p t := by omega
    rw [leafPairSign, hb, cond_true, hsign, ← zpow_natCast (-1 : ℝ) (_ + 1),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_natCast (-1 : ℝ) (W.deg _),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_natCast (-1 : ℝ) (n + _),
      ← neg_one_mul ((-1 : ℝ) ^ _), ← zpow_one_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← hsign, ← hsign]
    refine congrArg (fun u : ℤˣ => (((u : ℤ)) : ℝ)) ((Int.negOnePow_eq_iff _ _).2 ?_)
    push_cast
    rw [hd]
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
    exact ⟨-k + n * p t, by linear_combination -hk⟩

open Classical in
include hβ hβ0 in
/-- **The derivative of the products is the change of the kernel.** -/
theorem extDeriv_leafEdge (hW : ∀ r s, W.differential r s = 0) (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (leafEdge W (hp := hp) (β := β) target htarget) x w =
      -∑ r, (-1) ^ (n + (n + 1) * W.deg r) *
        (crossValue ((leafA W (hp := hp) target htarget hβ hβ0 r).1 x.1) ((W.chiDual r).1 x.2) w +
          crossValue ((W.chi r).1 x.1) ((leafB W (hp := hp) target htarget hβ hβ0 r).1 x.2) w) := by
  have hterm : ∀ t, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (castForm (deg_leafPair W target hp htarget t)
        (externalWedge ((withTests W inA hp β).chi (leafPairLeft W target t))
          ((withTests W inA hp β).chiDual (leafPairRight W target t)))) := fun t =>
    isSmoothForm_castForm _ (isSmoothForm_externalWedge
      (isSmoothForm_chi_withTests W hβ _) (isSmoothForm_chiDual_withTests W hβ _))
  rw [leafEdge, FieldTheoryResults.BV.extDeriv_sum _ fun t _ => (hterm t).const_smul _, Finset.sum_apply]
  refine (ContinuousAlternatingMap.sum_apply _ _).trans (Eq.trans (Finset.sum_congr rfl fun t _ =>
    (congrArg (fun f : TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin (n + 1)]→L[ℝ] ℝ =>
      f w) (congrFun (Manifold.extDeriv_smul _ _) x)).trans
      ((congrArg (_ * ·) (extDeriv_product (deg_leafPair W target hp htarget t)
        (isSmoothForm_chi_withTests W hβ _) (isSmoothForm_chiDual_withTests W hβ _) x w)).trans
        (leafEdge_term W target htarget hW t x w))) ?_)
  rw [Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_
  simp only [crossValue_leafA, crossValue_leafB, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single (target t) fun r hr => by simp [Ne.symm hr]]
  simp

end QuantisationTheory.BVBFV
