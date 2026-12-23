/-
Primitives of flat closed forms by contractions onto a face.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold3.KKT.Primitive.Flat
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TimeIntegral

/-!
# Contractions onto faces

A contraction `H (x, t)`, the identity at `t = 1`, that lifts to polar parameters so as to reach a
face for `t ≤ 0`, gives a primitive of a closed flat form: the integral over `0 ≤ t ≤ 1` of its
pull-back by `H`, which extends by zero to `t ≤ 0`.  The primitive is flat along every polar map
from which `H` lifts.

## Main definitions and results

* `Manifold3.KKT.contractedForm`, `Manifold3.KKT.contractionPrimitive`: the form and its integral.
* `Manifold3.KKT.IsLift`: a lift of the contraction to polar parameters.
* `Manifold3.KKT.extDeriv_contractionPrimitive`: it is a primitive.
* `Manifold3.KKT.isFlatAt_contractionPrimitive`: it is flat.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H₀ X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {m m' k : ℕ}

variable (I) in
/-- The pull-back of a form by a contraction, extended by zero to the times `t ≤ 0`. -/
def contractedForm (H : X × ℝ → X) (δ : (x : X) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (p : X × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  fun p => if p.2 ≤ 0 then 0 else pullback (I.prod 𝓘(ℝ)) I H δ p

variable (I) in
/-- The integral of the contracted form over `0 ≤ t ≤ 1`. -/
def contractionPrimitive (H : X × ℝ → X)
    (δ : (x : X) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
  timeIntegral (contractedForm I H δ) 0 1

/-- The map `R` of parameters lifts the contraction `H` from the polar map `Q'` near the convex
set `U` to the polar map `Q`, reaches a face for `t ≤ 0` and carries faces to faces. -/
structure IsLift (H : X × ℝ → X) (Q : P → X) (dom : Set P) (depth : Fin m → P →L[ℝ] ℝ)
    (Q' : P' → X) (dom' : Set P') (depth' : Fin m' → P' →L[ℝ] ℝ) (U : Set P')
    (R : P' × ℝ → P) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The set is convex. -/
  convex : Convex ℝ U
  /-- The domain is there cut out by the depths. -/
  mem_dom_iff : ∀ x ∈ U, x ∈ dom' ↔ ∀ i, 0 ≤ depth' i x
  /-- The lift is smooth. -/
  smooth : ContDiffOn ℝ ∞ R (U ×ˢ univ)
  /-- It maps into the domain. -/
  mapsTo : ∀ x ∈ U, x ∈ dom' → ∀ t : ℝ, R (x, t) ∈ dom
  /-- Positive depths go to positive depths for positive times. -/
  pos : ∀ x ∈ U, (∀ i, 0 < depth' i x) → ∀ t : ℝ, 0 < t → ∀ j, 0 < depth j (R (x, t))
  /-- It lifts the contraction. -/
  apply_eq : ∀ x ∈ U, (∀ i, 0 < depth' i x) → ∀ t : ℝ, 0 < t → Q (R (x, t)) = H (Q' x, t)
  /-- For `t ≤ 0` it reaches a face. -/
  collapse : ∀ x ∈ U, (∀ i, 0 < depth' i x) → ∀ t : ℝ, t ≤ 0 → ∃ j, depth j (R (x, t)) = 0
  /-- It carries faces to faces. -/
  face : ∀ i, ∃ j, ∀ x ∈ U, depth' i x = 0 → ∀ t : ℝ, depth j (R (x, t)) = 0

variable {H : X × ℝ → X} {Q : P → X} {dom : Set P} {depth : Fin m → P →L[ℝ] ℝ}
  {Q' : P' → X} {dom' : Set P'} {depth' : Fin m' → P' →L[ℝ] ℝ} {U : Set P'} {R : P' × ℝ → P}
  {δ : (x : X) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} {V : Set X}

/-- The derivative of the product of a parametrisation with the time. -/
theorem mfderiv_prodMap_time {x : P'} {t : ℝ} (hQ : MDifferentiableAt 𝓘(ℝ, P') I Q' x)
    (v : P' × ℝ) :
    mfderiv 𝓘(ℝ, P' × ℝ) (I.prod 𝓘(ℝ)) (fun y : P' × ℝ => (Q' y.1, y.2)) (x, t) v =
      ((show E from mfderiv 𝓘(ℝ, P') I Q' x v.1), v.2) := by
  have h : HasMFDerivAt 𝓘(ℝ, P' × ℝ) (I.prod 𝓘(ℝ)) (fun y : P' × ℝ => (Q' y.1, y.2)) (x, t)
      ((show P' × ℝ →L[ℝ] E from (show P' →L[ℝ] E from mfderiv 𝓘(ℝ, P') I Q' x).comp
        (ContinuousLinearMap.fst ℝ P' ℝ)).prod (ContinuousLinearMap.snd ℝ P' ℝ)) :=
    (hQ.hasMFDerivAt.comp (x, t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, t))).hasMFDerivAt).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, t))).hasMFDerivAt
  rw [h.mfderiv]
  rfl

/-- **The contracted form in parameters**: it extends smoothly to the faces and vanishes there. -/
theorem IsLift.exists_pullback (hl : IsLift H Q dom depth Q' dom' depth' U R)
    (hδ : IsFlatAlong I δ Q dom depth) (hnonneg : ∀ y ∈ dom, ∀ j, 0 ≤ depth j y)
    (hQ : ∀ y ∈ dom, (∀ j, 0 < depth j y) → MDifferentiableAt 𝓘(ℝ, P) I Q y)
    (hH : ∀ x ∈ V, ∀ t : ℝ, MDifferentiableAt (I.prod 𝓘(ℝ)) I H (x, t))
    (hQ' : ∀ x ∈ U, (∀ i, 0 < depth' i x) → Q' x ∈ V ∧ MDifferentiableAt 𝓘(ℝ, P') I Q' x) :
    ∃ G : P' × ℝ → (P' × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ G ((dom' ∩ U) ×ˢ univ) ∧
      (∀ x ∈ U, (∀ i, 0 < depth' i x) → ∀ t : ℝ, G (x, t) =
        pullback 𝓘(ℝ, P' × ℝ) (I.prod 𝓘(ℝ)) (fun y : P' × ℝ => (Q' y.1, y.2))
          (contractedForm I H δ) (x, t)) ∧
      ∀ i, ∀ x ∈ U, x ∈ dom' → depth' i x = 0 → ∀ (t : ℝ) (w : Fin (k + 1) → P' × ℝ),
        (∀ l, depth' i (w l).1 = 0) → G (x, t) w = 0 := by
  obtain ⟨F, hF, hFi, hFf⟩ := hδ
  have hUR : IsOpen (U ×ˢ (univ : Set ℝ)) := hl.isOpen.prod isOpen_univ
  have hRd : ∀ y ∈ U ×ˢ (univ : Set ℝ), DifferentiableAt ℝ R y := fun y hy =>
    (hl.smooth.differentiableOn (by simp)).differentiableAt (hUR.mem_nhds hy)
  refine ⟨fun y => (F (R y)).compContinuousLinearMap (fderiv ℝ R y), ?_, fun x hx hpos t => ?_,
    fun i x hx hxd h0 t w hw => ?_⟩
  · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (f := fun y => (F (R y), fderiv ℝ R y))
      ((hF.comp (hl.smooth.mono fun y hy => ⟨hy.1.2, hy.2⟩)
        fun y hy => hl.mapsTo y.1 hy.1.2 hy.1.1 y.2).prodMk
        ((hl.smooth.fderiv_of_isOpen hUR (by simp)).mono fun y hy => ⟨hy.1.2, hy.2⟩))
  · have hxd : x ∈ dom' := (hl.mem_dom_iff x hx).2 fun i => (hpos i).le
    have hW : ∀ᶠ y in 𝓝 (x, t), y.1 ∈ U ∧ ∀ i, 0 < depth' i y.1 :=
      (continuousAt_fst (p := (x, t))).eventually ((hl.isOpen.eventually_mem hx).and
        (eventually_all.2 fun i => (depth' i).continuous.continuousAt.eventually
          (lt_mem_nhds (hpos i))))
    refine ContinuousAlternatingMap.ext fun (w : Fin (k + 1) → P' × ℝ) => ?_
    show F (R (x, t)) (fun l => fderiv ℝ R (x, t) (w l)) =
      (contractedForm I H δ (Q' x, t)) fun l =>
        mfderiv 𝓘(ℝ, P' × ℝ) (I.prod 𝓘(ℝ)) (fun y : P' × ℝ => (Q' y.1, y.2)) (x, t) (w l)
    by_cases ht : t ≤ 0
    · rw [show contractedForm I H δ (Q' x, t) = 0 from if_pos ht]
      obtain ⟨j, hj⟩ := hl.collapse x hx hpos t ht
      have hd0 : fderiv ℝ (fun y => depth j (R y)) (x, t) = 0 := by
        refine IsLocalMin.fderiv_eq_zero ?_
        filter_upwards [hW] with y hy
        rw [hj]
        exact hnonneg _ (hl.mapsTo y.1 hy.1 ((hl.mem_dom_iff _ hy.1).2 fun i => (hy.2 i).le) y.2) j
      have hc : (fderiv ℝ (fun y => depth j (R y)) (x, t)) =
          (depth j).comp (fderiv ℝ R (x, t)) :=
        ((depth j).hasFDerivAt.comp (x, t) (hRd _ ⟨hx, mem_univ t⟩).hasFDerivAt).fderiv
      rw [hd0] at hc
      exact hFf j _ (hl.mapsTo x hx hxd t) hj _ fun l =>
        (congrArg (fun L : P' × ℝ →L[ℝ] ℝ => L (w l)) hc).symm
    · rw [show contractedForm I H δ (Q' x, t) = pullback (I.prod 𝓘(ℝ)) I H δ (Q' x, t) from
        if_neg ht]
      have ht' : 0 < t := lt_of_not_ge ht
      rw [hFi _ (hl.mapsTo x hx hxd t) (hl.pos x hx hpos t ht')]
      have hev : (fun y : P' × ℝ => H (Q' y.1, y.2)) =ᶠ[𝓝 (x, t)] fun y => Q (R y) := by
        filter_upwards [hW, continuousAt_snd.eventually (lt_mem_nhds ht')] with y hy hy2
        exact (hl.apply_eq y.1 hy.1 hy.2 y.2 hy2).symm
      obtain ⟨hxV, hQd⟩ := hQ' x hx hpos
      have hP : MDifferentiableAt 𝓘(ℝ, P' × ℝ) (I.prod 𝓘(ℝ))
          (fun y : P' × ℝ => (Q' y.1, y.2)) (x, t) :=
        (hQd.comp (x, t) differentiableAt_fst.mdifferentiableAt).prodMk
          differentiableAt_snd.mdifferentiableAt
      have key := mfderiv_comp (x, t) (hH (Q' x) hxV t) hP
      have key' := mfderiv_comp (x, t)
        (hQ _ (hl.mapsTo x hx hxd t) (hl.pos x hx hpos t ht'))
        (hRd (x, t) ⟨hx, mem_univ t⟩).mdifferentiableAt
      rw [mfderiv_eq_fderiv] at key'
      show δ (Q (R (x, t))) _ = δ (H (Q' x, t)) _
      rw [show H (Q' x, t) = Q (R (x, t)) from hev.self_of_nhds]
      let A : P' × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, P' × ℝ) I (fun y => Q (R y)) (x, t)
      let B : P' × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, P' × ℝ) I (fun y => H (Q' y.1, y.2)) (x, t)
      have hAB : A = B := hev.symm.mfderiv_eq
      refine congrArg (δ (Q (R (x, t)))) (funext fun l => ?_)
      refine (congrArg (fun L => L (w l)) key').symm.trans ?_
      show A (w l) = _
      rw [hAB]
      exact congrArg (fun L => L (w l)) key
  · obtain ⟨j, hj⟩ := hl.face i
    refine hFf j _ (hl.mapsTo x hx hxd t) (hj x hx h0 t) _ fun l => ?_
    refine depth_fderiv_eq_zero (hRd _ ⟨hx, mem_univ t⟩)
      (l' := (depth' i).comp (ContinuousLinearMap.fst ℝ P' ℝ)) h0 ?_ (hw l)
    filter_upwards [continuousAt_fst.eventually (hl.isOpen.eventually_mem hx)] with y hy hy0
    exact hj y.1 hy hy0 y.2

section Primitive

variable [IsManifold I ∞ X] [I.Boundaryless] [FiniteDimensional ℝ E]

variable (I) in
/-- The lifts that make the contracted form smooth: from the coordinates at each point. -/
def HasLiftsFrom (H : X × ℝ → X) (δ : (x : X) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (V : Set X) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (m : ℕ) : Prop :=
  ∀ x ∈ V, ∃ (Q : P → X) (dom : Set P) (depth : Fin m → P →L[ℝ] ℝ) (U : Set E) (R : E × ℝ → P),
    extChartAt I x x ∈ U ∧ U ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V ∧
    IsFlatAlong I δ Q dom depth ∧ (∀ y ∈ dom, ∀ j, 0 ≤ depth j y) ∧
    (∀ y ∈ dom, (∀ j, 0 < depth j y) → MDifferentiableAt 𝓘(ℝ, P) I Q y) ∧
    IsLift H Q dom depth (extChartAt I x).symm (univ : Set E) (Fin.elim0 : Fin 0 → E →L[ℝ] ℝ) U R

omit [FiniteDimensional ℝ E] in
/-- **The contracted form is smooth.** -/
theorem isSmoothFormOn_contractedForm
    (hH : ∀ x ∈ V, ∀ t : ℝ, MDifferentiableAt (I.prod 𝓘(ℝ)) I H (x, t))
    (hlift : HasLiftsFrom I H δ V P m) :
    IsSmoothFormOn (I.prod 𝓘(ℝ)) (V ×ˢ (univ : Set ℝ)) (contractedForm I H δ) := by
  rintro ⟨x, t⟩ ⟨hxV, -⟩
  obtain ⟨Q, dom, depth, U, R, hxU, hUV, hδ, hnonneg, hQ, hl⟩ := hlift x hxV
  set φ := extChartAt I x with hφ
  have hψ : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z := fun z hz =>
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds (hUV hz).1)
  obtain ⟨G, hG, hGp, -⟩ := hl.exists_pullback hδ hnonneg hQ hH
    fun z hz _ => ⟨(hUV hz).2, (hψ z hz).mdifferentiableAt (by simp)⟩
  set W : Set (X × ℝ) := (φ.source ∩ φ ⁻¹' U) ×ˢ univ
  have hWo : IsOpen W :=
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hl.isOpen).prod
      isOpen_univ
  have hf : ∀ y ∈ W, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E × ℝ) ∞
      (fun p : X × ℝ => (φ p.1, p.2)) y := fun y hy =>
    ((contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hy.1.1)).comp y
      contMDiffAt_fst).prodMk_space contMDiffAt_snd
  have hUo : IsOpen (U ×ˢ (univ : Set ℝ)) := hl.isOpen.prod isOpen_univ
  have hGs : IsSmoothFormOn 𝓘(ℝ, E × ℝ) (U ×ˢ (univ : Set ℝ))
      (fun y => G y : (y : E × ℝ) → TangentSpace 𝓘(ℝ, E × ℝ) y [⋀^Fin (k + 1)]→L[ℝ] ℝ) := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ G y :=
      (hG.mono fun z hz => ⟨⟨mem_univ _, hz.1⟩, hz.2⟩).contDiffAt (hUo.mem_nhds hy)
    rw [show formInChartB 𝓘(ℝ, E × ℝ) y G = G from
      formInChart_modelSpace 𝓘(ℝ, E × ℝ) (V := ℝ) (k := k + 1) y G,
      show extChartAt 𝓘(ℝ, E × ℝ) y y = y by simp [chartAt_self_eq]]
    exact h1.contDiffWithinAt
  have hpb := hGs.pullback hWo hf fun y hy => ⟨hy.1.2, mem_univ _⟩
  refine (hpb.congr hWo fun y hy => ?_) (x, t) ⟨⟨mem_extChartAt_source x, hxU⟩, mem_univ t⟩
  obtain ⟨⟨hys, hyU⟩, -⟩ := hy
  have hd : MDifferentiableAt 𝓘(ℝ, E × ℝ) (I.prod 𝓘(ℝ))
      (fun z : E × ℝ => (φ.symm z.1, z.2)) (φ y.1, y.2) :=
    (((hψ _ hyU).mdifferentiableAt (by simp)).comp (φ y.1, y.2)
      differentiableAt_fst.mdifferentiableAt).prodMk differentiableAt_snd.mdifferentiableAt
  have hid : ((fun z : E × ℝ => (φ.symm z.1, z.2)) ∘ fun p : X × ℝ => (φ p.1, p.2)) =ᶠ[𝓝 y] id :=
    (continuousAt_fst.eventually ((isOpen_extChartAt_source x).eventually_mem hys)).mono
      fun p hp => Prod.ext (φ.left_inv hp) rfl
  have hc := mfderiv_comp y hd ((hf y ⟨⟨hys, hyU⟩, mem_univ _⟩).mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  refine ContinuousAlternatingMap.ext fun (w : Fin (k + 1) → E × ℝ) => ?_
  show contractedForm I H δ y w = G (φ y.1, y.2) fun l =>
    mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, E × ℝ) (fun p : X × ℝ => (φ p.1, p.2)) y (w l)
  rw [hGp _ hyU (fun i => i.elim0) y.2]
  show _ = contractedForm I H δ (φ.symm (φ y.1), y.2) _
  rw [φ.left_inv hys]
  exact congrArg _ (funext fun l => congrArg (fun L => L (w l)) hc)

variable {F : Set X}

omit [FiniteDimensional ℝ E] in
/-- **The contracted form is closed.** -/
theorem extDeriv_contractedForm (hV : IsOpen V)
    (hHs : ∀ x ∈ V, ∀ t : ℝ, ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ H (x, t))
    (hHF : ∀ x ∈ V, ∀ t : ℝ, 0 < t → H (x, t) ∈ F) (hδ : IsSmoothFormOn I F δ)
    (hδd : ∀ y ∈ F, Manifold.extDeriv I δ y = 0)
    (hσ : IsSmoothFormOn (I.prod 𝓘(ℝ)) (V ×ˢ (univ : Set ℝ)) (contractedForm I H δ)) :
    ∀ p ∈ V ×ˢ (univ : Set ℝ),
      Manifold.extDeriv (I.prod 𝓘(ℝ)) (contractedForm I H δ) p = 0 := by
  rintro ⟨x, t⟩ ⟨hx, -⟩
  have hneg : ∀ s : ℝ, s < 0 →
      Manifold.extDeriv (I.prod 𝓘(ℝ)) (contractedForm I H δ) (x, s) = 0 := fun s hs => by
    rw [extDeriv_congr_of_eventuallyEq (η' := (0 : ℝ) • contractedForm I H δ)
      ((continuousAt_snd.eventually (gt_mem_nhds hs)).mono fun p hp => by
        rw [Pi.smul_apply, show contractedForm I H δ p = 0 from if_pos hp.le, smul_zero]),
      Manifold.extDeriv_smul]
    simp
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact hneg t ht
  · have hd := hσ.extDeriv (hV.prod isOpen_univ)
    have hc := ((contDiffOn_formInChartB_cylinder hd x).continuousOn.comp_continuous
      (f := fun s : ℝ => ((extChartAt I x x, s) : E × ℝ)) (by fun_prop)
      fun s => ⟨⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩, mem_univ s⟩)
    have hv : ∀ s : ℝ, formInChartB (I.prod 𝓘(ℝ)) (x, (0 : ℝ))
        (Manifold.extDeriv (I.prod 𝓘(ℝ)) (contractedForm I H δ)) (extChartAt I x x, s) =
          Manifold.extDeriv (I.prod 𝓘(ℝ)) (contractedForm I H δ) (x, s) := fun s =>
      formInChartB_cylinder_self _ x 0 s
    rw [ht]
    refine (hv 0).symm.trans (show formInChartB (I.prod 𝓘(ℝ)) (x, (0 : ℝ))
      (Manifold.extDeriv (I.prod 𝓘(ℝ)) (contractedForm I H δ)) (extChartAt I x x, 0) =
        (0 : (E × ℝ) [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) from ?_)
    refine tendsto_nhds_unique ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hv s).trans (hneg s hs)
  · have hW : IsOpen (V ×ˢ Ioi (0 : ℝ)) := hV.prod isOpen_Ioi
    have heq : ∀ p ∈ V ×ˢ Ioi (0 : ℝ),
        contractedForm I H δ p = pullback (I.prod 𝓘(ℝ)) I H δ p :=
      fun p hp => if_neg (not_le.2 (show (0 : ℝ) < p.2 from hp.2))
    rw [extDeriv_congr_of_eqOn hW heq (show (x, t) ∈ V ×ˢ Ioi (0 : ℝ) from ⟨hx, ht⟩),
      hδ.extDeriv_pullback hW (fun p hp => hHs p.1 hp.1 p.2) (fun p hp => hHF p.1 hp.1 p.2 hp.2)
        (show (x, t) ∈ V ×ˢ Ioi (0 : ℝ) from ⟨hx, ht⟩)]
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [pullback_apply, hδd _ (hHF x hx t ht)]
    rfl

/-- **The integral of the contracted form is a primitive.** -/
theorem extDeriv_contractionPrimitive (hV : IsOpen V)
    (hHs : ∀ x ∈ V, ∀ t : ℝ, ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ H (x, t))
    (h1 : ∀ x ∈ V, H (x, 1) = x)
    (hσ : IsSmoothFormOn (I.prod 𝓘(ℝ)) (V ×ˢ (univ : Set ℝ)) (contractedForm I H δ))
    (hσd : ∀ p ∈ V ×ˢ (univ : Set ℝ),
      Manifold.extDeriv (I.prod 𝓘(ℝ)) (contractedForm I H δ) p = 0) {x : X} (hx : x ∈ V) :
    Manifold.extDeriv I (contractionPrimitive I H δ) x = δ x := by
  rw [contractionPrimitive, extDeriv_timeIntegral hV hσ hσd hx]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ContinuousAlternatingMap.sub_apply, pullback_apply, pullback_apply,
    show contractedForm I H δ (x, 0) = 0 from if_pos le_rfl,
    show contractedForm I H δ (x, 1) = pullback (I.prod 𝓘(ℝ)) I H δ (x, 1) from
      if_neg (not_le.2 one_pos), pullback_apply]
  have hev : (H ∘ fun y : X => (y, (1 : ℝ))) =ᶠ[𝓝 x] id :=
    (hV.eventually_mem hx).mono fun y hy => h1 y hy
  have hc := mfderiv_comp x ((hHs x hx 1).mdifferentiableAt (by simp))
    ((contMDiff_slice (I := I) (1 : ℝ)).mdifferentiable (by simp) x)
  rw [hev.mfderiv_eq, mfderiv_id] at hc
  refine (sub_zero _).trans ?_
  rw [h1 x hx]
  exact congrArg (δ x) (funext fun i => congrArg (fun L => L (v i)) hc.symm)

omit [FiniteDimensional ℝ E] in
/-- **The integral of the contracted form is flat** along a polar map from which the contraction
lifts. -/
theorem isFlatAt_contractionPrimitive [FiniteDimensional ℝ P']
    (hσ : IsSmoothFormOn (I.prod 𝓘(ℝ)) (V ×ˢ (univ : Set ℝ)) (contractedForm I H δ))
    (hl : IsLift H Q dom depth Q' dom' depth' U R) (hδ : IsFlatAlong I δ Q dom depth)
    (hnonneg : ∀ y ∈ dom, ∀ j, 0 ≤ depth j y)
    (hQ : ∀ y ∈ dom, (∀ j, 0 < depth j y) → MDifferentiableAt 𝓘(ℝ, P) I Q y)
    (hH : ∀ x ∈ V, ∀ t : ℝ, MDifferentiableAt (I.prod 𝓘(ℝ)) I H (x, t))
    (hQ' : ∀ x ∈ U, (∀ i, 0 < depth' i x) → Q' x ∈ V ∧ MDifferentiableAt 𝓘(ℝ, P') I Q' x)
    {q : P'} (hq : q ∈ U) (hpos : ∃ x ∈ U, ∀ i, 0 < depth' i x) :
    IsFlatAt I (contractionPrimitive I H δ) Q' dom' depth' q := by
  obtain ⟨G, hG, hGp, hGf⟩ := hl.exists_pullback hδ hnonneg hQ hH hQ'
  set K : Set P' := dom' ∩ U
  have hK : K = U ∩ {x | ∀ i, 0 ≤ depth' i x} := by
    ext x
    exact ⟨fun hx => ⟨hx.2, (hl.mem_dom_iff x hx.2).1 hx.1⟩,
      fun hx => ⟨(hl.mem_dom_iff x hx.1).2 hx.2, hx.1⟩⟩
  have hKc : Convex ℝ K := by
    rw [hK, Set.ofPred_forall]
    exact hl.convex.inter (convex_iInter fun i => convex_halfSpace_ge (depth' i).isLinear 0)
  have hKu : UniqueDiffOn ℝ K := by
    obtain ⟨x₀, hx₀, hx₀p⟩ := hpos
    refine uniqueDiffOn_convex hKc ⟨x₀, mem_interior_iff_mem_nhds.2 ?_⟩
    rw [hK]
    exact inter_mem (hl.isOpen.mem_nhds hx₀) ((eventually_all.2 fun i =>
      (depth' i).continuous.continuousAt.eventually (lt_mem_nhds (hx₀p i))).mono
        fun y hy i => (hy i).le)
  have hψ : ContDiffOn ℝ ∞ (Function.uncurry fun (x : P') (t : ℝ) => timeInsertion P' k (G (x, t)))
      (K ×ˢ Icc (0 : ℝ) 1) :=
    (timeInsertion P' k).contDiff.comp_contDiffOn
      (hG.mono (prod_mono Subset.rfl (subset_univ _)))
  set Φ : P' → P' [⋀^Fin k]→L[ℝ] ℝ := fun x => ∫ t in (0 : ℝ)..1, timeInsertion P' k (G (x, t))
  have happ : ∀ x ∈ K, ∀ v : Fin k → P', Φ x v =
      ∫ t in (0 : ℝ)..1, G (x, t) (Fin.cons (0, 1) fun i => (v i, 0)) := fun x hx v =>
    ((ContinuousAlternatingMap.apply ℝ P' ℝ v).intervalIntegral_comp_comm
      (((timeInsertion P' k).continuous.comp (hG.continuousOn.comp_continuous
        (f := fun t : ℝ => ((x, t) : P' × ℝ)) (by fun_prop)
        fun t => ⟨hx, mem_univ t⟩)).intervalIntegrable 0 1)).symm
  refine ⟨U, hl.isOpen, hq, Φ, contDiffOn_intervalIntegral_of_convex hKc hKu hψ,
    fun x hx hp => ?_, fun i x hx h0 v hv => ?_⟩
  · obtain ⟨hxV, hQd⟩ := hQ' x hx.2 hp
    refine ContinuousAlternatingMap.ext fun (v : Fin k → P') => ?_
    rw [happ x hx v]
    refine Eq.trans ?_ (timeIntegral_apply hσ hxV
      (fun i => (show E from mfderiv 𝓘(ℝ, P') I Q' x (v i)))).symm
    refine intervalIntegral.integral_congr fun t _ => ?_
    show G (x, t) _ = _
    rw [hGp x hx.2 hp t]
    show contractedForm I H δ (Q' x, t) _ = _
    refine congrArg _ (funext fun l => (mfderiv_prodMap_time hQd _).trans ?_)
    refine Fin.cases ?_ (fun l => ?_) l
    · show ((show E from mfderiv 𝓘(ℝ, P') I Q' x (0 : P')), (1 : ℝ)) = ((0 : E), (1 : ℝ))
      exact congrArg (fun a : E => (a, (1 : ℝ))) (map_zero _)
    · rfl
  · rw [happ x hx v]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans (by simp)
    exact hGf i x hx.2 hx.1 h0 t _ fun l => Fin.cases (map_zero _) (fun l => hv l) l

/-- The integral of the contracted form is smooth. -/
theorem isSmoothFormOn_contractionPrimitive (hV : IsOpen V)
    (hσ : IsSmoothFormOn (I.prod 𝓘(ℝ)) (V ×ˢ (univ : Set ℝ)) (contractedForm I H δ)) :
    IsSmoothFormOn I V (contractionPrimitive I H δ) :=
  hσ.timeIntegral hV 0 1

end Primitive

end Manifold3.KKT

end
