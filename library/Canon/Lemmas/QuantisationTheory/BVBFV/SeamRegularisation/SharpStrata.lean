/-
Forms of sharp orders along strata and their differentials.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SideData
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Sharp orders along strata

A form on `X × (ι → ℝ)` has sharp orders along the strata when its restriction to each stratum is
smooth and each part grows of order `δ` in a height which occurs once among the vectors and
vanishes of order `1 - δ` in a height which does not occur.  For `δ < 1` it is regular along the
strata, for `δ < 1 / 2` of less than half the orders, and the differential, formed on each stratum,
has sharp orders again.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp`: the conditions.
* `QuantisationTheory.BVBFV.SeamRegularisation.strataDeriv`: the differential on each stratum.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp.isStrataRegular`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp.exists_halfOrder`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp.strataDeriv`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {U : Set X}

/-- Zero grows of every order. -/
theorem hasOrder_const_zero : ∀ {r : ℕ} {k : ι → ℝ},
    HasOrder U r k fun _ : X × (ι → ℝ) => (0 : W)
  | 0, _ => hasOrder_zero.2 fun x _ b => ⟨0, Eventually.of_forall fun u t _ => by simp⟩
  | r + 1, _ => hasOrder_succ.2 ⟨hasOrder_const_zero, fun v => by
      simpa using (hasOrder_const_zero : HasOrder U r _ fun _ : X × (ι → ℝ) => (0 : W)), fun j => by
      simpa using (hasOrder_const_zero : HasOrder U r _ fun _ : X × (ι → ℝ) => (0 : W))⟩

/-- Growth passes to finite combinations. -/
theorem HasOrder.sum_smul {σ : Type*} (hU : IsOpen U) (s : Finset σ) (a : σ → ℝ) {r : ℕ}
    {k : ι → ℝ} {G : σ → X × (ι → ℝ) → W}
    (hG : ∀ i ∈ s, ContDiffOn ℝ ∞ (G i) (U ×ˢ univ.pi fun _ => Ioi 0))
    (h : ∀ i ∈ s, HasOrder U r k (G i)) : HasOrder U r k fun z => ∑ i ∈ s, a i • G i z := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasOrder_const_zero : HasOrder U r k fun _ : X × (ι → ℝ) => (0 : W))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact HasOrder.add hU ((hG i (Finset.mem_insert_self i s)).const_smul (a i))
      (ContDiffOn.sum fun j hj => (hG j (Finset.mem_insert_of_mem hj)).const_smul (a j))
      ((h i (Finset.mem_insert_self i s)).const_smul hU (a i)
        (hG i (Finset.mem_insert_self i s)))
      (ih (fun j hj => hG j (Finset.mem_insert_of_mem hj)) fun j hj =>
        h j (Finset.mem_insert_of_mem hj))

/-- The heights in `S`, times their signs. -/
def signedProjection (S : Finset ι) (c : S → Bool) : X × (ι → ℝ) →L[ℝ] X × (S → ℝ) :=
  (ContinuousLinearMap.id ℝ X).prodMap (ContinuousLinearMap.pi fun i : S =>
    (if c i then (1 : ℝ) else -1) • ContinuousLinearMap.proj (i : ι))

/-- The heights of a smaller set. -/
def restrictHeights {S T : Finset ι} (h : T ⊆ S) : X × (S → ℝ) →L[ℝ] X × (T → ℝ) :=
  (ContinuousLinearMap.id ℝ X).prodMap (ContinuousLinearMap.pi fun i : T =>
    ContinuousLinearMap.proj (⟨i, h i.2⟩ : S))

omit [Fintype ι] in
/-- It inverts the signed inclusion. -/
theorem signedProjection_signedHeights (S : Finset ι) (c : S → Bool) (z : X × (S → ℝ)) :
    signedProjection S c (signedHeights S c z) = z := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hc : c i <;> simp [signedProjection, signedHeights_apply, hc]

omit [Fintype ι] in
/-- Keeping a smaller set of signed heights. -/
theorem keepHeights_comp_signedHeights {S T : Finset ι} (h : T ⊆ S) (c : S → Bool) :
    (keepHeights T : X × (ι → ℝ) →L[ℝ] X × (ι → ℝ)).comp (signedHeights S c) =
      (signedHeights T fun i => c ⟨i, h i.2⟩).comp (restrictHeights h) := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, keepHeights_apply,
    signedHeights_apply, signedHeights_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i ∈ T
  · simp [hi, h hi, restrictHeights]
  · simp [hi]

/-- A pull-back by linear maps in steps. -/
theorem linearPullback_comp {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : B →L[ℝ] C) (g : A →L[ℝ] B) (F : C → C [⋀^Fin p]→L[ℝ] ℝ) :
    linearPullback g (linearPullback f F) = linearPullback (f.comp g) F :=
  funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl

/-- A pull-back by a linear map of a smooth form is smooth. -/
theorem contDiffOn_linearPullback {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ∞ω} (L : A →L[ℝ] B)
    {G : B → B [⋀^Fin p]→L[ℝ] ℝ} {s : Set A} {t : Set B} (hG : ContDiffOn ℝ n G t)
    (hm : MapsTo L s t) : ContDiffOn ℝ n (linearPullback L G) s :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
    (B [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] A [⋀^Fin p]→L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hG.comp L.contDiff.contDiffOn hm)

/-- A part as a combination of the restrictions to the strata below. -/
theorem strataPart_eq_sum (S : Finset ι) (c : S → Bool)
    (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) :
    strataPart S c F = fun z => ∑ T : S.powerset, (-1 : ℝ) ^ (S \ (T : Finset ι)).card •
      linearPullback (restrictHeights (Finset.mem_powerset.1 T.2))
        (linearPullback (signedHeights (T : Finset ι)
          fun i => c ⟨i, Finset.mem_powerset.1 T.2 i.2⟩) F) z := by
  funext z
  simp only [linearPullback_comp, ← keepHeights_comp_signedHeights]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [strataPart, stratumSum, linearPullback,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply]
  exact (Finset.sum_coe_sort S.powerset fun T => (-1 : ℝ) ^ (S \ T).card • _).symm

/-- The order of a coefficient: `δ` in a height which occurs once, `δ - 1` in one which does not
occur. -/
def sharpOrder {κ : Type*} (δ : ℝ) (w : Fin p → κ ⊕ ι) (i : ι) : ℝ :=
  normalCount w i + (δ - 1)

/-- **Sharp orders along the strata**: the restrictions to the strata are smooth and the parts
grow of the sharp orders. -/
structure IsSharp {κ : Type*} (b : Basis κ ℝ X) (U : Set X) (δ : ℝ)
    (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ∀ (S : Finset ι) (c : S → Bool),
    ContDiffOn ℝ ∞ (linearPullback (signedHeights S c) F) (U ×ˢ univ.pi fun _ => Ioi 0)
  order : ∀ (S : Finset ι) (c : S → Bool) (w : Fin p → κ ⊕ S) (r : ℕ),
    HasOrder U r (sharpOrder δ w) fun z => strataPart S c F z fun s => heightVector b (w s)

variable {κ : Type*} {b : Basis κ ℝ X} {δ : ℝ}
  {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Positive heights stay positive on fewer of them. -/
theorem mapsTo_restrictHeights {S T : Finset ι} (h : T ⊆ S) :
    MapsTo (restrictHeights h : X × (S → ℝ) → X × (T → ℝ)) (U ×ˢ univ.pi fun _ => Ioi 0)
      (U ×ˢ univ.pi fun _ => Ioi 0) :=
  fun _ hz => ⟨hz.1, fun i _ => hz.2 ⟨i, h i.2⟩ (mem_univ _)⟩

/-- Its parts are smooth. -/
theorem IsSharp.contDiffOn_strataPart (h : IsSharp b U δ F) (S : Finset ι) (c : S → Bool) :
    ContDiffOn ℝ ∞ (strataPart S c F) (U ×ˢ univ.pi fun _ => Ioi 0) := by
  rw [strataPart_eq_sum]
  exact ContDiffOn.sum fun T _ =>
    (contDiffOn_linearPullback _ (h.smooth _ _) (mapsTo_restrictHeights _)).const_smul _

/-- **It is regular along the strata.** -/
theorem IsSharp.isStrataRegular (h : IsSharp b U δ F) (hδ : δ < 1) : IsStrataRegular b U F where
  isOpen := h.isOpen
  contDiffOn := h.contDiffOn_strataPart
  order S c w r := ⟨sharpOrder δ w, fun i => by simp only [sharpOrder]; linarith, h.order S c w r⟩

/-- **Less than half the orders.** -/
theorem IsSharp.exists_halfOrder (h : IsSharp b U δ F) (hδ : δ < 1 / 2) (S : Finset ι)
    (c : S → Bool) (w : Fin p → κ ⊕ S) : ∃ k : S → ℝ, (∀ i, k i < normalCount w i / 2) ∧
      HasOrder U 0 k fun z => strataPart S c F z fun s => heightVector b (w s) := by
  classical
  by_cases hw : ∃ s s', s ≠ s' ∧ w s = w s'
  · obtain ⟨s, s', hne, he⟩ := hw
    refine ⟨fun i => normalCount w i / 2 - 1, fun i => sub_one_lt _, ?_⟩
    refine HasOrder.congr h.isOpen hasOrder_const_zero fun z _ => ?_
    exact ((strataPart S c F z).map_eq_zero_of_eq _
      (congrArg (heightVector b) he) hne).symm
  · refine ⟨sharpOrder δ w, fun i => ?_, h.order S c w 0⟩
    have hle : normalCount w i ≤ 1 := by
      by_cases hs : ∃ s, w s = Sum.inr i
      · obtain ⟨s, hs⟩ := hs
        rw [normalCount, Finset.sum_apply, Finset.sum_eq_single s (fun t _ ht => ?_) (by simp)]
        · simp [normalOrder, hs]
        · rcases hwt : w t with a | a
          · simp [normalOrder]
          · have : a ≠ i := fun e => hw ⟨t, s, ht, by rw [hwt, hs, e]⟩
            simp [normalOrder, this.symm]
      · rw [normalCount, Finset.sum_apply, Finset.sum_eq_zero fun t _ => ?_]
        · exact zero_le_one
        · rcases hwt : w t with a | a
          · simp [normalOrder]
          · have : a ≠ i := fun e => hs ⟨t, by rw [hwt, e]⟩
            simp [normalOrder, this.symm]
    simp only [sharpOrder]
    linarith

/-- The differential formed on the stratum of each point. -/
def strataDeriv (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (z : X × (ι → ℝ)) :
    (X × (ι → ℝ)) [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  let T := Finset.univ.filter fun i => z.2 i ≠ 0
  let c : T → Bool := fun i => decide (0 < z.2 i)
  (extDeriv (linearPullback (signedHeights T c) F)
    (signedProjection T c z)).compContinuousLinearMap (signedProjection T c)

/-- On a stratum it is the differential of the restriction. -/
theorem linearPullback_strataDeriv (S : Finset ι) (c : S → Bool) {y : X × (S → ℝ)}
    (hy : ∀ i, 0 < y.2 i) :
    linearPullback (signedHeights S c) (strataDeriv F) y =
      extDeriv (linearPullback (signedHeights S c) F) y := by
  classical
  set z := signedHeights S c y with hz
  have hzi : ∀ i, z.2 i = if h : i ∈ S then (if c ⟨i, h⟩ then (1 : ℝ) else -1) * y.2 ⟨i, h⟩
      else 0 := fun i => by rw [hz, signedHeights_apply]
  have hT : (Finset.univ.filter fun i => z.2 i ≠ 0) = S := by
    ext i
    by_cases hi : i ∈ S
    · by_cases hc : c ⟨i, hi⟩ <;> simp [hzi, hi, hc, (hy ⟨i, hi⟩).ne']
    · simp [hzi, hi]
  have key : ∀ (T : Finset ι) (c' : T → Bool), T = S →
      (∀ i (h : i ∈ T) (h' : i ∈ S), c' ⟨i, h⟩ = c ⟨i, h'⟩) →
      linearPullback (signedHeights S c) (fun z =>
        (extDeriv (linearPullback (signedHeights T c') F)
          (signedProjection T c' z)).compContinuousLinearMap (signedProjection T c')) y =
        extDeriv (linearPullback (signedHeights S c) F) y := by
    rintro T c' rfl hc
    obtain rfl : c' = c := funext fun i => hc _ i.2 i.2
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      signedProjection_signedHeights, comp_def]
  refine Eq.trans ?_
    (key (Finset.univ.filter fun i => z.2 i ≠ 0) (fun i => decide (0 < z.2 i)) hT
      fun i h h' => ?_)
  · simp only [linearPullback, SeamRegularisation.strataDeriv, ← hz]
    rfl
  by_cases hc : c ⟨i, h'⟩
  · simp [hzi, h', hc, hy ⟨i, h'⟩]
  · simp [hzi, h', hc, (hy ⟨i, h'⟩).le]

omit [DecidableEq ι] [Fintype ι] in
/-- The differential commutes with linear pull-backs. -/
theorem extDeriv_linearPullback {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) {G : B → B [⋀^Fin p]→L[ℝ] ℝ} {x : A}
    (hG : DifferentiableAt ℝ G (L x)) :
    extDeriv (linearPullback L G) x = linearPullback L (extDeriv G) x := by
  have h := extDeriv_pullback hG (L.contDiff.contDiffAt (n := ⊤)) le_top
  simp only [L.fderiv] at h
  exact h

/-- Its parts are the differentials of the parts. -/
theorem IsSharp.strataPart_strataDeriv (h : IsSharp b U δ F) (S : Finset ι) (c : S → Bool)
    {y : X × (S → ℝ)} (hy : y ∈ U ×ˢ univ.pi fun _ => Ioi 0) :
    strataPart S c (SeamRegularisation.strataDeriv F) y = extDeriv (strataPart S c F) y := by
  classical
  have hO : ∀ T : Finset ι, IsOpen (U ×ˢ univ.pi fun _ : T => Ioi (0 : ℝ)) := fun T =>
    h.isOpen.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  simp only [strataPart_eq_sum]
  have hd : ∀ T : S.powerset, DifferentiableAt ℝ
      (linearPullback (signedHeights (T : Finset ι)
        fun i => c ⟨i, Finset.mem_powerset.1 T.2 i.2⟩) F)
      (restrictHeights (Finset.mem_powerset.1 T.2) y) := fun T =>
    ((h.smooth _ _).contDiffAt ((hO _).mem_nhds (mapsTo_restrictHeights _ hy))).differentiableAt
      (by simp)
  have hd' : ∀ T : S.powerset, DifferentiableAt ℝ
      (linearPullback (restrictHeights (Finset.mem_powerset.1 T.2))
        (linearPullback (signedHeights (T : Finset ι)
          fun i => c ⟨i, Finset.mem_powerset.1 T.2 i.2⟩) F)) y := fun T =>
    ((contDiffOn_linearPullback _ (h.smooth _ _) (mapsTo_restrictHeights _)).contDiffAt
      ((hO S).mem_nhds hy)).differentiableAt (by simp)
  have hsum : DifferentiableAt ℝ (fun z => ∑ T : S.powerset,
      (-1 : ℝ) ^ (S \ (T : Finset ι)).card • linearPullback
        (restrictHeights (Finset.mem_powerset.1 T.2)) (linearPullback (signedHeights (T : Finset ι)
          fun i => c ⟨i, Finset.mem_powerset.1 T.2 i.2⟩) F) z) y :=
    DifferentiableAt.fun_sum fun T _ => (hd' T).fun_const_smul _
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_apply hsum]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  have hterm : ∀ T : S.powerset, linearPullback (restrictHeights (Finset.mem_powerset.1 T.2))
      (linearPullback (signedHeights (T : Finset ι)
        fun i => c ⟨i, Finset.mem_powerset.1 T.2 i.2⟩) (SeamRegularisation.strataDeriv F)) y v =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun z =>
        linearPullback (restrictHeights (Finset.mem_powerset.1 T.2))
          (linearPullback (signedHeights (T : Finset ι)
            fun i => c ⟨i, Finset.mem_powerset.1 T.2 i.2⟩) F) z (i.removeNth v)) y (v i) :=
    fun T => by
    rw [← extDeriv_apply (hd' T), extDeriv_linearPullback _ (hd T)]
    exact congrArg (fun G : (X × (↥(T : Finset ι) → ℝ)) [⋀^Fin (p + 1)]→L[ℝ] ℝ =>
      G fun i => restrictHeights (Finset.mem_powerset.1 T.2) (v i))
      (linearPullback_strataDeriv _ _ fun i => (mapsTo_restrictHeights _ hy).2 i (mem_univ _))
  simp only [hterm]
  have hv : ∀ (T : S.powerset) (i : Fin (p + 1)), DifferentiableAt ℝ (fun z =>
      linearPullback (restrictHeights (Finset.mem_powerset.1 T.2))
        (linearPullback (signedHeights (T : Finset ι)
          fun i => c ⟨i, Finset.mem_powerset.1 T.2 i.2⟩) F) z (i.removeNth v)) y := fun T i =>
    (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth v)).differentiableAt.comp y (hd' T)
  simp only [smul_eq_mul, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_sum fun T _ => (hv T i).const_mul _]
  simp only [sum_apply, fderiv_const_mul (hv _ i), smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- **The differential has sharp orders.** -/
theorem IsSharp.strataDeriv (h : IsSharp b U δ F) :
    IsSharp b U δ (SeamRegularisation.strataDeriv F) := by
  classical
  have hO : ∀ T : Finset ι, IsOpen (U ×ˢ univ.pi fun _ : T => Ioi (0 : ℝ)) := fun T =>
    h.isOpen.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  refine ⟨h.isOpen, fun S c => ?_, fun S c w r => ?_⟩
  · exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ).contDiff.comp_contDiffOn
      ((h.smooth S c).fderiv_of_isOpen (hO S) le_rfl)).congr fun y hy =>
        linearPullback_strataDeriv S c fun i => hy.2 i (mem_univ _)
  set G : Fin (p + 1) → X × (S → ℝ) → ℝ := fun i z => fderiv ℝ
    (fun z => strataPart S c F z fun s => heightVector b (w (i.succAbove s))) z
      (heightVector b (w i))
  have hG : ∀ i, ContDiffOn ℝ ∞ (G i) (U ×ˢ univ.pi fun _ => Ioi 0) := fun i =>
    (((ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
      fun s => heightVector b (w (i.succAbove s))).contDiff.comp_contDiffOn
        (h.contDiffOn_strataPart S c)).fderiv_of_isOpen (hO S) le_rfl).clm_apply contDiffOn_const
  have hk : ∀ i, sharpOrder δ w = fun j =>
      normalOrder (w i) j + sharpOrder δ (fun s => w (i.succAbove s)) j :=
    fun i => funext fun j => by
    simp only [sharpOrder, normalCount, Finset.sum_apply, Fin.sum_univ_succAbove _ i]
    ring
  refine (HasOrder.sum_smul h.isOpen Finset.univ (fun i : Fin (p + 1) => (-1 : ℝ) ^ (i : ℕ))
    (fun i _ => hG i) fun i _ => ?_).congr h.isOpen fun z hz => ?_
  · obtain ⟨-, h1, h2⟩ := hasOrder_succ.1
      (h.order S c (fun s => w (i.succAbove s)) (r + 1))
    rw [hk i]
    rcases hwi : w i with a | j
    · convert h1 (b a) using 1
      · funext j
        simp [normalOrder]
      · simp only [G, hwi]
        rfl
    · convert h2 j using 1
      · funext l
        simp [normalOrder, add_comm]
      · simp only [G, hwi]
        rfl
  · show _ = strataPart S c (SeamRegularisation.strataDeriv F) z fun s => heightVector b (w s)
    rw [h.strataPart_strataDeriv S c hz, extDeriv_apply (((h.contDiffOn_strataPart S c).contDiffAt
      ((hO S).mem_nhds hz)).differentiableAt (by simp))]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [G, smul_eq_mul, zsmul_eq_mul]; push_cast; rfl

end QuantisationTheory.BVBFV.SeamRegularisation

end
