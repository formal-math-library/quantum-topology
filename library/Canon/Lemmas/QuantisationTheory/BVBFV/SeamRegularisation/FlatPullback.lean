/-
Pull-backs of forms of moderate growth by maps that meet the faces flatly.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FlatFunctions
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Flat pull-back of forms

A form on `X × (ι → ℝ)`, defined where all heights are positive, is pulled back by a map whose
heights are flat functions and continued by zero where one of them vanishes.  If its coefficient on
each tuple of coordinate vectors grows of lower order in each height than the number of times
that height occurs in the tuple, the pull-back is smooth.  Normal coefficients may so grow like
any power less than one of `1 / t`, while tangential ones have to vanish at the face.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.flatPullback`: the pull-back continued by zero.
* `QuantisationTheory.BVBFV.SeamRegularisation.normalCount`: the occurrences of a height.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.contDiffOn_flatPullback`: it is smooth.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped ContDiff Topology

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] (b : Basis κ ℝ X) {p : ℕ}

/-- The coordinate vectors of a space with heights. -/
def heightVector : κ ⊕ ι → X × (ι → ℝ) :=
  Sum.elim (fun a => (b a, 0)) fun i => (0, Pi.single i 1)

/-- The orders at which coordinates decay: one for the heights, in their own place. -/
def normalOrder : κ ⊕ ι → ι → ℝ :=
  Sum.elim (fun _ => 0) fun i => Pi.single i 1

/-- The number of times each height occurs among the coordinate vectors `w`. -/
def normalCount (w : Fin p → κ ⊕ ι) : ι → ℝ :=
  ∑ s, normalOrder (w s)

open scoped Classical in
/-- The pull-back of `F` by `(φ, g)` where all heights are positive, and zero elsewhere. -/
def flatPullback (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (φ : E → X)
    (g : ι → E → ℝ) (y : E) : E [⋀^Fin p]→L[ℝ] ℝ :=
  if ∀ i, 0 < g i y then
    (F (φ y, fun i => g i y)).compContinuousLinearMap
      ((fderiv ℝ φ y).prod (ContinuousLinearMap.pi fun i => fderiv ℝ (g i) y))
  else 0

/-- A map into forms is smooth when its values on every tuple of vectors are. -/
theorem contDiffOn_form_of_apply {G : E → E [⋀^Fin p]→L[ℝ] ℝ} {V : Set E}
    (h : ∀ v : Fin p → E, ContDiffOn ℝ ∞ (fun y => G y v) V) : ContDiffOn ℝ ∞ G V := by
  set B := finBasis ℝ E
  let val : (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ((Fin p → Fin (finrank ℝ E)) → ℝ) :=
    ContinuousLinearMap.pi fun l => ContinuousAlternatingMap.apply ℝ E ℝ fun i => B (l i)
  have hinj : Function.Injective val := fun a c hac =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Module.Basis.ext_multilinear (fun _ => B) fun l => by simpa [val] using congrFun hac l))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  exact ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun l => h fun i => B (l i) : ContDiffOn ℝ ∞ (fun y => val (G y)) V)).congr
    fun y _ => (DFunLike.congr_fun hL (G y)).symm

variable {U : Set X} {V : Set E} {g : ι → E → ℝ} {φ : E → X}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [Fintype κ] [DecidableEq ι] in
/-- A product decays with the sum of the orders. -/
theorem decays_prod {σ : Type*} (hV : IsOpen V) (hg : ∀ i, ContinuousOn (g i) V) (s : Finset σ)
    {m : σ → E → ℝ} {l : σ → ι → ℝ} {r : ℕ} (hm : ∀ a, ContDiffOn ℝ ∞ (m a) V)
    (h : ∀ a, Decays g V r (l a) (m a)) :
    Decays g V r (∑ a ∈ s, l a) (∏ a ∈ s, m a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using decays_of_contDiffOn hV hg (m := 1) contDiffOn_const
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a).mul hV (hm a)
      ((contDiffOn_prod fun b _ => hm b).congr fun z _ => Finset.prod_apply z t m) ih

/-- **The flat pull-back is smooth.** -/
theorem contDiffOn_flatPullback {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hg : ∀ i, IsFlat V (g i)) (hφ : ContDiffOn ℝ ∞ φ V)
    (hmap : MapsTo φ V U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => Ioi 0))
    (hord : ∀ (w : Fin p → κ ⊕ ι) (r : ℕ), ∃ k : ι → ℝ, (∀ i, k i < normalCount w i) ∧
      HasOrder U r k fun z => F z fun s => heightVector b (w s)) :
    ContDiffOn ℝ ∞ (flatPullback F φ g) V := by
  classical
  refine contDiffOn_form_of_apply fun v => ?_
  have hgc : ∀ i, ContinuousOn (g i) V := fun i => (hg i).1.continuousOn
  set c : Fin p → κ ⊕ ι → E → ℝ := fun s => Sum.elim (fun a y => b.repr (fderiv ℝ φ y (v s)) a)
    fun i y => fderiv ℝ (g i) y (v s)
  have hc : ∀ s o, ContDiffOn ℝ ∞ (c s o) V := fun s o => by
    rcases o with a | i
    · exact (LinearMap.toContinuousLinearMap (b.coord a)).contDiff.comp_contDiffOn
        ((hφ.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const)
    · exact ((hg i).1.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const
  have hcd : ∀ s o r, Decays g V r (normalOrder o) (c s o) := fun s o r => by
    rcases o with a | i
    · exact decays_of_contDiffOn hV hgc (hc s (Sum.inl a))
    · exact Decays.single hV hgc i ((decays_succ.1 ((hg i).2.2 (r + 1))).2 (v s))
  have hterm : ∀ w : Fin p → κ ⊕ ι, ContDiffOn ℝ ∞
      (flatComp (fun z => F z fun s => heightVector b (w s)) φ g (∏ s, c s (w s))) V := fun w =>
    contDiffOn_infty.2 fun r => by
      obtain ⟨k, hk, hord'⟩ := hord w r
      exact contDiffOn_flatComp hV hg hφ hmap hU hk hord'
        ((ContinuousAlternatingMap.apply ℝ (X × (ι → ℝ)) ℝ
          fun s => heightVector b (w s)).contDiff.comp_contDiffOn hF)
        (decays_prod hV hgc Finset.univ (fun s => hc s (w s)) fun s => hcd s (w s) r)
        ((contDiffOn_prod fun s _ => hc s (w s)).congr fun z _ => Finset.prod_apply z _ _)
  refine (ContDiffOn.sum (s := Finset.univ) fun w _ => hterm w).congr fun y _ => ?_
  simp only [flatPullback, flatComp]
  by_cases h0 : ∀ i, 0 < g i y
  · simp only [h0, implies_true, if_true, Finset.prod_apply]
    have hdec : ∀ s, ((fderiv ℝ φ y).prod (ContinuousLinearMap.pi fun i => fderiv ℝ (g i) y)) (v s) =
        ∑ o, c s o y • heightVector b o := fun s => by
      rw [Fintype.sum_sum_type]
      refine Prod.ext ?_ ?_
      · simp [c, heightVector, Prod.fst_sum, b.sum_repr]
      · funext i
        simp [c, heightVector, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, funext hdec,
      ← ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
      ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun w _ => ContinuousMultilinearMap.map_smul_univ _ _ _
  · simp only [h0, if_false]
    simp

end QuantisationTheory.BVBFV.SeamRegularisation
