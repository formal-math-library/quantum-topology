/-
Forms on one side of a face with a tangential limit.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.PolarIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TwoSides

/-!
# One side of a face

A form at positive height whose coefficients grow of some order, on tangential vectors with their
height derivative, and tend there to a given form is one side of a form regular along the strata.
These conditions are linear in the form.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit`: the conditions.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.isStrataRegular_joinSides`: two sides.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U U' : Set X}

/-- Growth passes to smaller sets of parameters. -/
theorem HasOrder.mono {ι : Type*} [Fintype ι] [DecidableEq ι] (hU : U' ⊆ U) :
    ∀ {r : ℕ} {k : ι → ℝ} {Φ : X × (ι → ℝ) → W}, HasOrder U r k Φ → HasOrder U' r k Φ
  | 0, _, _, h => hasOrder_zero.2 fun x hx => hasOrder_zero.1 h x (hU hx)
  | _ + 1, _, _, h => hasOrder_succ.2 ⟨(hasOrder_succ.1 h).1.mono hU,
      fun v => ((hasOrder_succ.1 h).2.1 v).mono hU, fun j => ((hasOrder_succ.1 h).2.2 j).mono hU⟩

/-- Growth passes to multiples. -/
theorem HasOrder.const_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (hU : IsOpen U) :
    ∀ {r : ℕ} {k : ι → ℝ} (a : ℝ) {G : X × (ι → ℝ) → W},
      ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0) → HasOrder U r k G →
        HasOrder U r k fun p => a • G p
  | 0, k, a, G, _, h => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h x hx b
    refine ⟨|a| * C, hC.mono fun u hu t ht => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu t ht) (abs_nonneg a)
  | r + 1, k, a, G, hG, h => by
    have hO : IsOpen (U ×ˢ univ.pi fun _ : ι => Ioi (0 : ℝ)) :=
      hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v => (hG.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have he : ∀ v, EqOn (fun p => a • fderiv ℝ G p v)
        (fun p => fderiv ℝ (fun p => a • G p) p v) (U ×ˢ univ.pi fun _ => Ioi 0) := fun v p hp => by
      simp only [fderiv_fun_const_smul
        ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)),
        smul_apply]
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    exact hasOrder_succ.2 ⟨HasOrder.const_smul hU a hG h0,
      fun v => (HasOrder.const_smul hU a (hd _) (h1 v)).congr hU (he _),
      fun j => (HasOrder.const_smul hU a (hd _) (h2 j)).congr hU (he _)⟩

variable {κ : Type*} {p : ℕ}

/-- **One side**: smooth, of order `δ`, on tangential vectors with height derivative of order `δ`
and the limit `L`. -/
structure HasSideLimit (b : Basis κ ℝ X) (U : Set X) (δ : ℝ)
    (G : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (L : X → X [⋀^Fin p]→L[ℝ] ℝ) :
    Prop where
  smooth : ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0)
  order : ∀ (w : Fin p → κ ⊕ Unit) (r : ℕ),
    HasOrder U r (fun _ => δ) fun z => G z fun s => heightVector b (w s)
  order_heightDeriv : ∀ (w : Fin p → κ) (r : ℕ),
    HasOrder U r (fun _ => δ) (heightDeriv fun z => G z fun s => (b (w s), 0))
  tendsto : ∀ (w : Fin p → κ), ∀ u ∈ U,
    Tendsto (fun a => G (u, fun _ => a) fun s => (b (w s), 0)) (𝓝[>] 0)
      (𝓝 (L u fun s => b (w s)))

variable {b : Basis κ ℝ X} {δ : ℝ}
  {G G' Gp Gm : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
  {L L' : X → X [⋀^Fin p]→L[ℝ] ℝ}

/-- The zero form is one side. -/
theorem hasSideLimit_zero (hδ : 0 ≤ δ) :
    HasSideLimit b U δ (fun _ => (0 : (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)) fun _ => 0 where
  smooth := contDiffOn_const
  order _ _ := (hasOrder_of_contDiff (fun _ => hδ) contDiff_const)
  order_heightDeriv _ _ := by
    unfold heightDeriv
    simpa using hasOrder_of_contDiff (U := U) (fun _ => hδ) (contDiff_const (c := (0 : ℝ)))
  tendsto _ _ _ := by simp

/-- It passes to smaller sets. -/
theorem HasSideLimit.mono (h : HasSideLimit b U δ G L) (hU : U' ⊆ U) :
    HasSideLimit b U' δ G L where
  smooth := h.smooth.mono (prod_mono hU subset_rfl)
  order w r := (h.order w r).mono hU
  order_heightDeriv w r := (h.order_heightDeriv w r).mono hU
  tendsto w u hu := h.tendsto w u (hU hu)

/-- It passes to sums. -/
theorem HasSideLimit.add (hU : IsOpen U) (h : HasSideLimit b U δ G L)
    (h' : HasSideLimit b U δ G' L') :
    HasSideLimit b U δ (fun z => G z + G' z) fun u => L u + L' u := by
  have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
    hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hv : ∀ {F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} (v),
      ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => Ioi 0) →
        ContDiffOn ℝ ∞ (fun z => F z v) (U ×ˢ univ.pi fun _ => Ioi 0) := fun v hF =>
    (ContinuousAlternatingMap.apply ℝ (X × (Unit → ℝ)) ℝ v).contDiff.comp_contDiffOn hF
  have hd : ∀ {F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} (v),
      ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => Ioi 0) →
        ContDiffOn ℝ ∞ (heightDeriv fun z => F z v) (U ×ˢ univ.pi fun _ => Ioi 0) := fun v hF =>
    ((hv v hF).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
  refine ⟨h.smooth.add h'.smooth, fun w r => ?_, fun w r => ?_, fun w u hu => ?_⟩
  · exact (HasOrder.add hU (hv _ h.smooth) (hv _ h'.smooth) (h.order w r) (h'.order w r))
  · refine (HasOrder.add hU (hd _ h.smooth) (hd _ h'.smooth) (h.order_heightDeriv w r)
      (h'.order_heightDeriv w r)).congr hU fun z hz => ?_
    simp only [heightDeriv, ContinuousAlternatingMap.add_apply]
    rw [fderiv_fun_add (((hv _ h.smooth).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      (((hv _ h'.smooth).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)), add_apply]
  · exact (h.tendsto w u hu).add (h'.tendsto w u hu)

/-- It passes to multiples. -/
theorem HasSideLimit.const_smul (hU : IsOpen U) (a : ℝ) (h : HasSideLimit b U δ G L) :
    HasSideLimit b U δ (fun z => a • G z) fun u => a • L u := by
  have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
    hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hv : ∀ v, ContDiffOn ℝ ∞ (fun z => G z v) (U ×ˢ univ.pi fun _ => Ioi 0) := fun v =>
    (ContinuousAlternatingMap.apply ℝ (X × (Unit → ℝ)) ℝ v).contDiff.comp_contDiffOn h.smooth
  refine ⟨h.smooth.const_smul a, fun w r => ?_, fun w r => ?_, fun w u hu => ?_⟩
  · exact (h.order w r).const_smul hU a (hv _)
  · refine ((h.order_heightDeriv w r).const_smul hU a
      (((hv _).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const)).congr hU fun z hz => ?_
    simp only [heightDeriv, ContinuousAlternatingMap.smul_apply]
    rw [fderiv_fun_const_smul (((hv _).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)),
      smul_apply]
  · exact (h.tendsto w u hu).const_smul a

/-- **Two sides make a form regular along the strata.** -/
theorem HasSideLimit.isStrataRegular_joinSides (hδ : δ < 1) (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U) (hp : HasSideLimit b U δ Gp L) (hm : HasSideLimit b U δ Gm L) :
    IsStrataRegular b U (joinSides Gp Gm L) := by
  refine SeamRegularisation.isStrataRegular_joinSides hδ hU hL ?_ ?_ ?_ <;>
    rintro G (rfl | rfl)
  exacts [hp.smooth, hm.smooth, hp.order, hm.order,
    fun w => ⟨hp.order_heightDeriv w, hp.tendsto w⟩,
    fun w => ⟨hm.order_heightDeriv w, hm.tendsto w⟩]

end QuantisationTheory.BVBFV.SeamRegularisation

end
