/-
Forms at a face put together from two sides.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FaceStrata

/-!
# Two sides of a face

Two forms given where the height is positive, read on the two sides of a face, and a tangential
form on it make a form regular along the strata when their coefficients with a normal vector grow
moderately, the others have height derivative growing moderately and tend to the tangential form.
A form smooth up to the face has all these orders.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.joinSides`: the form with these sides.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isStrataRegular_joinSides`: it is regular along the
  strata.
* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_of_contDiff`: smooth forms have every order.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set X} {p : ℕ}

/-- The form which is `Gp` at positive height, `Gm` reflected at negative height and `L` on the
face. -/
def joinSides (Gp Gm : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)
    (L : X → X [⋀^Fin p]→L[ℝ] ℝ) (z : X × (Unit → ℝ)) : (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ :=
  if 0 < z.2 () then Gp z
  else if z.2 () < 0 then (Gm (z.1, -z.2)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ X).prodMap (-ContinuousLinearMap.id ℝ (Unit → ℝ)))
  else (L z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X (Unit → ℝ))

variable {Gp Gm : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
  {L : X → X [⋀^Fin p]→L[ℝ] ℝ}

/-- Its tangential part on the face. -/
theorem faceForm_joinSides (u : X) : faceForm (joinSides Gp Gm L) u =
    (L u).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) :=
  ContinuousAlternatingMap.ext fun v => by simp [faceForm, joinSides, comp_def]

/-- Its two sides are the two forms, less the tangential one. -/
theorem sidePart_joinSides {z : X × (Unit → ℝ)} (hz : 0 < z.2 ()) :
    sidePart 1 (joinSides Gp Gm L) z =
        Gp z - (L z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) ∧
      sidePart (-1) (joinSides Gp Gm L) z =
        Gm z - (L z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) := by
  constructor <;> refine ContinuousAlternatingMap.ext fun v => ?_
  · simp [sidePart, faceForm_joinSides, joinSides, hz, comp_def]
  · simp [sidePart, faceForm_joinSides, joinSides, hz, hz.not_gt, comp_def, Prod.map]

/-- It is smooth off the face. -/
theorem contDiffOn_joinSides (hU : IsOpen U)
    (hp : ContDiffOn ℝ ∞ Gp (U ×ˢ univ.pi fun _ => Ioi 0))
    (hm : ContDiffOn ℝ ∞ Gm (U ×ˢ univ.pi fun _ => Ioi 0)) :
    ContDiffOn ℝ ∞ (joinSides Gp Gm L) (U ×ˢ {t | t () ≠ 0}) := fun z hz => by
  have hproj : Continuous fun w : X × (Unit → ℝ) => w.2 () :=
    (continuous_apply ()).comp continuous_snd
  have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
    hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  rcases (show z.2 () ≠ 0 from hz.2).lt_or_gt with h | h
  · have hr : ContDiff ℝ ∞ fun w : X × (Unit → ℝ) => (w.1, -w.2) :=
      contDiff_fst.prodMk contDiff_snd.neg
    have hzm : (z.1, -z.2) ∈ U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ) :=
      ⟨hz.1, fun i _ => by simpa using h⟩
    refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((ContinuousLinearMap.id ℝ X).prodMap (-ContinuousLinearMap.id ℝ (Unit → ℝ)))).contDiff
      |>.contDiffAt.comp z ((hm.contDiffAt (hO.mem_nhds hzm)).comp z hr.contDiffAt)
      |>.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt hproj continuous_const).mem_nhds h] with w hw
    simp [joinSides, hw, (show w.2 () < 0 from hw).not_gt]
  · refine ((hp.contDiffAt (hO.mem_nhds ⟨hz.1, fun i _ => h⟩)).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_const hproj).mem_nhds h] with w hw
    simp [joinSides, show 0 < w.2 () from hw]

variable {κ : Type*} {b : Basis κ ℝ X}

/-- It is smooth on the face. -/
theorem contDiffOn_faceForm_joinSides (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (faceForm (joinSides Gp Gm L)) U :=
  ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.fst ℝ X (Unit → ℝ))).contDiff.comp_contDiffOn hL).congr
      fun u _ => faceForm_joinSides u

/-- **The orders of its sides.** -/
theorem exists_order_sidePart_joinSides {δ θ : ℝ} (hδ : δ < θ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hsmooth : ∀ G ∈ ({Gp, Gm} : Set _), ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0))
    (hnormal : ∀ G ∈ ({Gp, Gm} : Set _), ∀ (w : Fin p → κ ⊕ Unit) (r : ℕ),
      HasOrder U r (fun _ => δ) fun z => G z fun s => heightVector b (w s))
    (htangent : ∀ G ∈ ({Gp, Gm} : Set _), ∀ w : Fin p → κ,
      (∀ r, HasOrder U r (fun _ => δ) (heightDeriv fun z => G z fun s => (b (w s), 0))) ∧
      ∀ u ∈ U, Tendsto (fun a => G (u, fun _ => a) fun s => (b (w s), 0)) (𝓝[>] 0)
        (𝓝 (L u fun s => b (w s))))
    {c : ℝ} (hc : c ∈ ({1, -1} : Set ℝ)) (w : Fin p → κ ⊕ Unit) (r : ℕ) :
    ∃ k : Unit → ℝ, (∀ i, k i < θ * normalCount w i) ∧
      HasOrder U r k fun z => sidePart c (joinSides Gp Gm L) z fun s => heightVector b (w s) := by
  have hoff : ContDiffOn ℝ ∞ (joinSides Gp Gm L) (U ×ˢ {t | t () ≠ 0}) :=
    contDiffOn_joinSides hU (hsmooth _ (Or.inl rfl)) (hsmooth _ (Or.inr rfl))
  have hface : ContDiffOn ℝ ∞ (faceForm (joinSides Gp Gm L)) U := contDiffOn_faceForm_joinSides hL
  have hcne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨G, hG, heq⟩ : ∃ G ∈ ({Gp, Gm} : Set _), ∀ z ∈ U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ),
      sidePart c (joinSides Gp Gm L) z =
        G z - (L z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) := by
    rcases hc with rfl | rfl
    · exact ⟨Gp, Or.inl rfl, fun z hz => (sidePart_joinSides (hz.2 () (mem_univ _))).1⟩
    · exact ⟨Gm, Or.inr rfl, fun z hz => (sidePart_joinSides (hz.2 () (mem_univ _))).2⟩
  refine exists_order_sidePart b hδ hθ₀ hθ₁ hU (contDiffOn_sidePart hcne hoff hface) w r
    (fun ⟨s, hs⟩ => ?_) fun hw => ?_
  · refine (hnormal G hG w r).congr hU fun z hz => ?_
    obtain ⟨a, ha⟩ := Sum.isRight_iff.1 hs
    show _ = sidePart c (joinSides Gp Gm L) z _
    rw [heq z hz, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      (L z.1).map_coord_zero s (by simp [heightVector, ha]), sub_zero]
  · choose w' hw' using fun s => Sum.isLeft_iff.1 (hw s)
    have hvec : (fun s => heightVector b (w s)) = fun s => ((b (w' s) : X), (0 : Unit → ℝ)) :=
      funext fun s => by simp [heightVector, hw']
    obtain ⟨hd, ht⟩ := htangent G hG w'
    rw [hvec]
    refine ⟨(hd r).congr hU fun z hz => ?_, fun u hu => ?_⟩
    · have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
        hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
      have hLd : DifferentiableAt ℝ (fun u => L u fun s => b (w' s)) z.1 :=
        ((ContinuousAlternatingMap.apply ℝ X ℝ fun s => b (w' s)).contDiff.contDiffAt.comp z.1
          (hL.contDiffAt (hU.mem_nhds hz.1))).differentiableAt (by simp)
      have hGd : DifferentiableAt ℝ (fun z => G z fun s => ((b (w' s) : X), (0 : Unit → ℝ))) z :=
        (((ContinuousAlternatingMap.apply ℝ (X × (Unit → ℝ)) ℝ
          fun s => ((b (w' s) : X), (0 : Unit → ℝ))).contDiff.comp_contDiffOn
            (hsmooth G hG)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      have hev : (fun z => sidePart c (joinSides Gp Gm L) z
            fun s => ((b (w' s) : X), (0 : Unit → ℝ))) =ᶠ[𝓝 z]
          fun z => (G z fun s => ((b (w' s) : X), (0 : Unit → ℝ))) - L z.1 fun s => b (w' s) :=
        eventually_of_mem (hO.mem_nhds hz) fun y hy => by simp [heq y hy, comp_def]
      have hLf : HasFDerivAt (fun z : X × (Unit → ℝ) => L z.1 fun s => b (w' s))
          ((fderiv ℝ (fun u => L u fun s => b (w' s)) z.1).comp
            (ContinuousLinearMap.fst ℝ X (Unit → ℝ))) z :=
        hLd.hasFDerivAt.comp z hasFDerivAt_fst
      rw [heightDeriv, heightDeriv, hev.fderiv_eq, fderiv_fun_sub hGd hLf.differentiableAt,
        hLf.fderiv]
      simp
    · refine Tendsto.congr' ?_ (tendsto_sub_nhds_zero_iff.2 (ht u hu))
      filter_upwards [self_mem_nhdsWithin] with a ha
      rw [heq (u, fun _ => a) ⟨hu, fun i _ => ha⟩]
      simp [comp_def]

/-- **The joined form is regular along the strata.** -/
theorem isStrataRegular_joinSides {δ : ℝ} (hδ : δ < 1) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hsmooth : ∀ G ∈ ({Gp, Gm} : Set _), ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0))
    (hnormal : ∀ G ∈ ({Gp, Gm} : Set _), ∀ (w : Fin p → κ ⊕ Unit) (r : ℕ),
      HasOrder U r (fun _ => δ) fun z => G z fun s => heightVector b (w s))
    (htangent : ∀ G ∈ ({Gp, Gm} : Set _), ∀ w : Fin p → κ,
      (∀ r, HasOrder U r (fun _ => δ) (heightDeriv fun z => G z fun s => (b (w s), 0))) ∧
      ∀ u ∈ U, Tendsto (fun a => G (u, fun _ => a) fun s => (b (w s), 0)) (𝓝[>] 0)
        (𝓝 (L u fun s => b (w s)))) :
    IsStrataRegular b U (joinSides Gp Gm L) :=
  isStrataRegular_of_sides hU (contDiffOn_joinSides hU (hsmooth _ (Or.inl rfl))
    (hsmooth _ (Or.inr rfl))) (contDiffOn_faceForm_joinSides hL) fun c hc w r => by
      simpa only [one_mul] using
        exists_order_sidePart_joinSides hδ zero_le_one le_rfl hU hL hsmooth hnormal htangent hc w r

/-- **Smooth forms have every order which is not negative.** -/
theorem hasOrder_of_contDiff :
    ∀ {r : ℕ} {k : Unit → ℝ} {G : X × (Unit → ℝ) → W}, (∀ i, 0 ≤ k i) → ContDiff ℝ ∞ G →
      HasOrder U r k G
  | 0, k, G, hk, hG => hasOrder_zero.2 fun x _ b => by
    have hK : IsCompact ((fun t : ℝ => (x, fun _ : Unit => t)) '' Icc 0 b) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨M, hM⟩ := hK.bddAbove_image (f := fun z => ‖G z‖) hG.continuous.norm.continuousOn
    refine ⟨(M + 1) * b ^ k (), ?_⟩
    have hsub : ({x} : Set X) ×ˢ Icc 0 b ⊆
        (fun p : X × ℝ => (p.1, fun _ : Unit => p.2)) ⁻¹' {z | ‖G z‖ < M + 1} := by
      rintro ⟨y, t⟩ ⟨rfl, ht⟩
      exact (hM (mem_image_of_mem _ ⟨t, ht, rfl⟩)).trans_lt (lt_add_one M)
    obtain ⟨A, I, hA, -, hxA, hI, hAI⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
      ((isOpen_lt hG.continuous.norm continuous_const).preimage (by fun_prop)) hsub
    filter_upwards [hA.mem_nhds (hxA rfl)] with u hu t ht
    have ht' := ht ()
    have h1 : ‖G (u, t)‖ < M + 1 := hAI (show (u, t ()) ∈ A ×ˢ I from
      ⟨hu, hI ⟨ht'.1.le, ht'.2⟩⟩)
    have hM0 : 0 ≤ M + 1 := (norm_nonneg _).trans h1.le
    rw [Finset.univ_unique, Finset.prod_singleton, mul_assoc, Real.rpow_neg ht'.1.le]
    refine h1.le.trans (le_mul_of_one_le_right hM0 ?_)
    rw [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht'.1 _)]
    exact Real.rpow_le_rpow ht'.1.le ht'.2 (hk _)
  | r + 1, k, G, hk, hG => hasOrder_succ.2 ⟨hasOrder_of_contDiff hk hG,
      fun v => hasOrder_of_contDiff hk ((hG.fderiv_right le_rfl).clm_apply contDiff_const),
      fun j => hasOrder_of_contDiff (fun i => add_nonneg (hk i)
        (by rw [Pi.single_apply]; split <;> norm_num))
        ((hG.fderiv_right le_rfl).clm_apply contDiff_const)⟩

end QuantisationTheory.BVBFV.SeamRegularisation

end
