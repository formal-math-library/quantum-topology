import Canon.Other.Proofs.HigherCategory.Surface.IntervalTuple
import Canon.Other.Proofs.Lemmas.HigherCategory.Surface.Excision.Isotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isotopies of a surface along the heights over an interval

Over the open interval a height of a surface is the projection of a product. Increasing functions
of the heights over disjoint intervals, the identity near the end points of `[-1, 1]` in them, give
an isotopy of the part of the surface over these intervals by moving the heights linearly.

## Main results

* `Canon.exists_opensIsotopy_height`
-/

open Filter Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M]

/-- A retraction onto an open subset, smooth on it. -/
theorem exists_retraction_opens (W : Opens M) (w : W) :
    ∃ ι : M → W, (∀ v : W, ι v.1 = v) ∧ ContMDiffOn surfaceModel surfaceModel ∞ ι W ∧
      ∀ v : W, map ι (𝓝 v.1) = 𝓝 v ∧
        Function.Bijective (differential surfaceModel surfaceModel ι v.1) := by
  classical
  let ι : M → W := fun x ↦ if hx : x ∈ W then ⟨x, hx⟩ else w
  have hι : ∀ v : W, ι v.1 = v := fun v ↦ dif_pos v.2
  have hval : ∀ x ∈ (W : Set M), (ι x).1 = x := fun x hx ↦ congrArg Subtype.val (hι ⟨x, hx⟩)
  have hsm : ContMDiffOn surfaceModel surfaceModel ∞ ι W := fun x hx ↦
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      (contMDiffWithinAt_id.congr hval (hval x hx))
  refine ⟨ι, hι, hsm, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [← W.isOpenEmbedding'.map_nhds_eq v, Filter.map_map,
      show ι ∘ (Subtype.val : W → M) = id from funext hι]
    exact Filter.map_id
  · have hW := W.isOpen.mem_nhds v.2
    have hd : MDifferentiableAt surfaceModel surfaceModel ι v.1 :=
      (hsm.contMDiffAt hW).mdifferentiableAt (by simp)
    have h₁ := mfderiv_comp (I := surfaceModel) (I' := surfaceModel) (I'' := surfaceModel) v.1
      (g := (Subtype.val : W → M))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _) hd
    rw [(eventuallyEq_of_mem hW hval :
        Subtype.val ∘ ι =ᶠ[𝓝 v.1] id).mfderiv_eq, mfderiv_id, mfderiv_subtypeVal_opens] at h₁
    have h₂ := h₁.trans (ContinuousLinearMap.id_comp _)
    show Function.Bijective (mfderiv surfaceModel surfaceModel ι v.1)
    rw [← h₂]
    exact Function.bijective_id

/-- An increasing function of an interval, where it stays in the interval, is a local
diffeomorphism of it. -/
theorem exists_openInterval_map {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ y, 0 < deriv r y)
    {u : openIntervalOpens} (hu : r u.1 ∈ openInterval) :
    ∃ g : openIntervalOpens → openIntervalOpens,
      (∀ᶠ v in 𝓝 u, (g v).1 = r v.1) ∧ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g u ∧
      map g (𝓝 u) = 𝓝 (g u) ∧ Function.Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) g u) := by
  classical
  let g : openIntervalOpens → openIntervalOpens := fun v ↦
    if hv : r v.1 ∈ openInterval then ⟨r v.1, hv⟩ else v
  have hg : ∀ᶠ v in 𝓝 u, (g v).1 = r v.1 := by
    filter_upwards [(isOpen_Ioo.preimage (hr.continuous.comp continuous_subtype_val)).mem_nhds hu]
      with v hv
    exact congrArg Subtype.val (dif_pos hv)
  have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openIntervalOpens → ℝ) u :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _
  have hgd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g u := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    exact (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
      (((hr.contMDiff.comp contMDiff_subtype_val) u).congr_of_eventuallyEq hg)
  refine ⟨g, hg, hgd, ?_, ?_⟩
  · refine map_injective Subtype.val_injective ?_
    rw [openIntervalOpens.isOpenEmbedding'.map_nhds_eq (g u), Filter.map_map,
      Filter.map_congr (m₁ := Subtype.val ∘ g) (m₂ := r ∘ Subtype.val) hg,
      ← Filter.map_map, openIntervalOpens.isOpenEmbedding'.map_nhds_eq u,
      hg.self_of_nhds]
    exact HasStrictDerivAt.map_nhds_eq (f' := deriv r u.1)
      ((hr.contDiffAt).hasStrictDerivAt (by simp)) (hr' _).ne'
  · have h₁ := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) u
      (g := (Subtype.val : openIntervalOpens → ℝ))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _) hgd
    have h₂ := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) u (g := r)
      (f := (Subtype.val : openIntervalOpens → ℝ))
      (mdifferentiableAt_iff_differentiableAt.2 (hr.differentiable (by simp) _)) hval
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := Subtype.val ∘ g) (f := r ∘ Subtype.val) hg,
      h₂, mfderiv_subtypeVal_opens,
      mfderiv_subtypeVal_opens] at h₁
    have h₃ := ((ContinuousLinearMap.comp_id _).symm.trans h₁).trans (ContinuousLinearMap.id_comp _)
    rw [← h₃, mfderiv_eq_fderiv]
    have h₄ : ⇑(fderiv ℝ r u.1) = fun c ↦ c * deriv r u.1 :=
      funext fun c ↦ by rw [fderiv_eq_smul_deriv, smul_eq_mul]
    show Function.Bijective ⇑(fderiv ℝ r u.1)
    rw [h₄]
    exact mulRight_bijective₀ _ (hr' _).ne'

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant 1) Y]
  (f : C(M, ℝ))
  (e : Diffeomorph surfaceModel cylinderModel
    (⟨{x | f x ∈ openInterval}, isOpen_Ioo.preimage f.continuous⟩ : Opens M)
    (Y × openIntervalOpens) ∞)

open Classical in
/-- The map moving the heights of the points over the open interval. -/
def heightMove (g : ℝ → ℝ) (x : M) : M :=
  if hx : f x ∈ openInterval then
    if hg : g (f x) ∈ openInterval then (e.symm ((e ⟨x, hx⟩).1, ⟨g (f x), hg⟩)).1 else x
  else x

theorem heightMove_of_mem {g : ℝ → ℝ} {x : M} (hx : f x ∈ openInterval)
    (hg : g (f x) ∈ openInterval) :
    heightMove f e g x = (e.symm ((e ⟨x, hx⟩).1, ⟨g (f x), hg⟩)).1 := by
  rw [heightMove, dif_pos hx, dif_pos hg]

variable (he : ∀ x, ((e x).2 : ℝ) = f x.1)
include he

theorem height_heightMove {g : ℝ → ℝ} {x : M} (hx : f x ∈ openInterval)
    (hg : g (f x) ∈ openInterval) : f (heightMove f e g x) = g (f x) := by
  rw [heightMove_of_mem f e hx hg, ← he, e.apply_symm_apply]

theorem heightMove_eq_self {g : ℝ → ℝ} {x : M} (h : g (f x) = f x) : heightMove f e g x = x := by
  by_cases hx : f x ∈ openInterval
  · have hg : g (f x) ∈ openInterval := by rw [h]; exact hx
    rw [heightMove_of_mem f e hx hg]
    have : (⟨g (f x), hg⟩ : openIntervalOpens) = (e ⟨x, hx⟩).2 :=
      Subtype.ext (h.trans (he ⟨x, hx⟩).symm)
    rw [this]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · rw [heightMove, dif_neg hx]

/-- Increasing functions of the heights over disjoint intervals, the identity near the end points
in them, give an isotopy of the part over the intervals moving each height linearly. -/
theorem exists_opensIsotopy_height {n : Type} {B : n → Set ℝ}
    (hB : ∀ x j, f x ∈ B j → ∀ᶠ x' in 𝓝 x, f x' ∈ B j)
    (hdisj : ∀ y i j, y ∈ B i → y ∈ B j → i = j) (hBI : ∀ j, B j ⊆ Icc (-1) 1)
    (hBc : ∀ j, (B j).OrdConnected) (R : n → ℝ → ℝ) (hR : ∀ j, ContDiff ℝ ∞ (R j))
    (hR' : ∀ j y, 0 < deriv (R j) y) (hRB : ∀ j, MapsTo (R j) (B j) (B j))
    (hend : ∀ j (t : ℝ), (t = -1 ∨ t = 1) → t ∈ B j → R j =ᶠ[𝓝 t] id)
    {S : Opens M} (hS : ∀ x, x ∈ S ↔ ∃ j, f x ∈ B j) :
    ∃ G : OpensIsotopy M S, ∀ t x j, f x ∈ B j →
      f (G.toFun (t, x)) = f x + Real.smoothTransition t * (R j (f x) - f x) := by
  classical
  let r : n → ℝ → ℝ → ℝ := fun j t y ↦ y + Real.smoothTransition t * (R j y - y)
  let rb : ℝ → ℝ → ℝ := fun t y ↦ if h : ∃ j, y ∈ B j then r h.choose t y else y
  have hrb : ∀ t y j, y ∈ B j → rb t y = r j t y := fun t y j hy ↦ by
    have h : ∃ j, y ∈ B j := ⟨j, hy⟩
    show (if h : ∃ j, y ∈ B j then r h.choose t y else y) = _
    rw [dif_pos h, hdisj y _ _ h.choose_spec hy]
  have hrs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ r j p.1 p.2 := fun j ↦
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (((hR j).comp contDiff_snd).sub contDiff_snd))
  have hr : ∀ j t, ContDiff ℝ ∞ (r j t) := fun j t ↦
    (hrs j).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ j t y, 0 < deriv (r j t) y := fun j t y ↦ by
    have h : HasDerivAt (r j t) (1 + Real.smoothTransition t * (deriv (R j) y - 1)) y :=
      (hasDerivAt_id y).add
        (((((hR j).differentiable (by simp)) y).hasDerivAt.sub (hasDerivAt_id y)).const_mul _)
    rw [h.deriv]
    rcases (Real.smoothTransition.nonneg t).eq_or_lt with h₀ | h₀
    · rw [← h₀]; simp
    · nlinarith [Real.smoothTransition.le_one t, mul_pos h₀ (hR' j y)]
  have hrB : ∀ j t y, y ∈ B j → r j t y ∈ B j := fun j t y hy ↦ by
    refine (hBc j).uIcc_subset hy (hRB j hy) ?_
    rw [← segment_eq_uIcc]
    exact ⟨1 - Real.smoothTransition t, Real.smoothTransition t,
      sub_nonneg.2 (Real.smoothTransition.le_one t), Real.smoothTransition.nonneg t,
      sub_add_cancel _ _, by show _ * y + _ * R j y = y + _ * (R j y - y); ring⟩
  have hfix : ∀ j t y, (y = -1 ∨ y = 1) → y ∈ B j → r j t =ᶠ[𝓝 y] id := fun j t y hy hyB ↦ by
    filter_upwards [hend j y hy hyB] with z hz
    simp [r, hz]
  have hrI : ∀ j t y, y ∈ B j → y ∈ openInterval → r j t y ∈ openInterval := fun j t y hy hy' ↦ by
    have h₁ := hBI j (hrB j t y hy)
    have hne : ∀ v, (v = -1 ∨ v = 1) → r j t y ≠ v := fun v hv e' ↦ by
      have hyv : y = v := (strictMono_of_deriv_pos (hd j t)).injective
        (e'.trans (hfix j t v hv (e' ▸ hrB j t y hy)).self_of_nhds.symm)
      rcases hv with rfl | rfl <;> simp [hyv] at hy'
    exact ⟨lt_of_le_of_ne h₁.1 (hne _ (Or.inl rfl)).symm,
      lt_of_le_of_ne h₁.2 (hne _ (Or.inr rfl))⟩
  let G : ℝ × M → M := fun p ↦ heightMove f e (rb p.1) p.2
  have hGf : ∀ t x j, f x ∈ B j → f (G (t, x)) = r j t (f x) := fun t x j hx ↦ by
    show f (heightMove f e (rb t) x) = _
    by_cases hI : f x ∈ openInterval
    · rw [height_heightMove f e he hI (by rw [hrb t _ j hx]; exact hrI j t _ hx hI), hrb t _ j hx]
    · have hv : f x = -1 ∨ f x = 1 := by
        rcases (hBI j hx).1.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ((hBI j hx).2.eq_or_lt.resolve_right fun h' ↦ hI ⟨h, h'⟩)
      have h := (hrb t _ j hx).trans (hfix j t _ hv hx).self_of_nhds
      rw [heightMove_eq_self f e he h]
      exact ((hfix j t _ hv hx).self_of_nhds).symm
  have hout : ∀ x j, f x ∈ B j → f x ∉ openInterval →
      ∀ᶠ p in 𝓝 x, ∀ t, G (t, p) = p := fun x j hx hI ↦ by
    have hv : f x = -1 ∨ f x = 1 := by
      rcases (hBI j hx).1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((hBI j hx).2.eq_or_lt.resolve_right fun h' ↦ hI ⟨h, h'⟩)
    filter_upwards [hB x j hx, (f.continuous.tendsto x).eventually (hend j _ hv hx)]
      with p hp hp' t
    refine heightMove_eq_self f e he ?_
    rw [hrb t _ j hp]
    simp [r, hp']
  have hsmooth : ContMDiffOn (𝓘(ℝ).prod surfaceModel) surfaceModel ∞ G
      (univ ×ˢ (S : Set M)) := by
    intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨j, hj⟩ := (hS _).1 hp.2
    by_cases hI : f p.2 ∈ openInterval
    · let W : Opens M := ⟨interior {x | f x ∈ B j} ∩ {x | f x ∈ openInterval},
        isOpen_interior.inter (isOpen_Ioo.preimage f.continuous)⟩
      have hW : p.2 ∈ W := ⟨mem_interior_iff_mem_nhds.2 (hB p.2 j hj), hI⟩
      have hWB : ∀ w : W, f w.1 ∈ B j := fun w ↦ interior_subset (s := {x | f x ∈ B j}) w.2.1
      obtain ⟨ι, hι, hιs, -⟩ := exists_retraction_opens W ⟨p.2, hW⟩
      let inc : W → (⟨{x | f x ∈ openInterval}, isOpen_Ioo.preimage f.continuous⟩ : Opens M) :=
        fun w ↦ ⟨w.1, w.2.2⟩
      have hinc : ContMDiff surfaceModel surfaceModel ∞ inc :=
        (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val
      let Φ : ℝ × W → Y × openIntervalOpens := fun q ↦
        ((e (inc q.2)).1, ⟨r j q.1 (f q.2.1), hrI j _ _ (hWB q.2) q.2.2.2⟩)
      have hfW : ContMDiff surfaceModel 𝓘(ℝ) ∞ fun w : W ↦ f w.1 := by
        refine ((contMDiff_subtype_val.comp
          (contMDiff_snd.comp (e.contMDiff.comp hinc))).congr fun w ↦ ?_)
        exact (he (inc w)).symm
      have hΦ : ContMDiff (𝓘(ℝ).prod surfaceModel) cylinderModel ∞ Φ := by
        refine ContMDiff.prodMk
          ((contMDiff_fst.comp (e.contMDiff.comp hinc)).comp contMDiff_snd) ?_
        refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
        exact (hrs j).contMDiff.comp (contMDiff_fst.prodMk_space (hfW.comp contMDiff_snd))
      have hloc : G =ᶠ[𝓝 p] fun q : ℝ × M ↦ (e.symm (Φ (q.1, ι q.2))).1 := by
        filter_upwards [(continuous_snd.tendsto p).eventually (W.isOpen.mem_nhds hW)] with q hq
        have hqB := hWB ⟨q.2, hq⟩
        rw [show ι q.2 = ⟨q.2, hq⟩ from hι ⟨q.2, hq⟩]
        show heightMove f e (rb q.1) q.2 = _
        have hg : rb q.1 (f q.2) ∈ openInterval := by
          rw [hrb _ _ j hqB]; exact hrI j _ _ hqB hq.2
        rw [heightMove_of_mem f e hq.2 hg]
        exact congrArg (fun v ↦ (e.symm ((e (inc ⟨q.2, hq⟩)).1, v)).1)
          (Subtype.ext (hrb _ _ j hqB))
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
      exact ((contMDiff_subtype_val.comp (e.symm.contMDiff.comp hΦ)).contMDiffAt).comp p
        (contMDiffAt_fst.prodMk ((hιs.contMDiffAt (W.isOpen.mem_nhds hW)).comp p contMDiffAt_snd))
    · refine ContMDiffAt.congr_of_eventuallyEq (f := Prod.snd) contMDiffAt_snd ?_
      filter_upwards [(continuous_snd.tendsto p).eventually (hout _ j hj hI)] with q hq
      exact hq q.1
  have hlocal : ∀ t, ∀ x ∈ S, map (fun y ↦ G (t, y)) (𝓝 x) = 𝓝 (G (t, x)) ∧
      Function.Bijective (differential surfaceModel surfaceModel (fun y ↦ G (t, y)) x) := by
    intro t x hx
    obtain ⟨j, hj⟩ := (hS _).1 hx
    by_cases hI : f x ∈ openInterval
    · let c : (⟨{x | f x ∈ openInterval}, isOpen_Ioo.preimage f.continuous⟩ : Opens M) := ⟨x, hI⟩
      obtain ⟨ι, hι, hιs, hι'⟩ := exists_retraction_opens _ c
      have hrI' : r j t (e c).2.1 ∈ openInterval := by rw [he]; exact hrI j t _ hj hI
      obtain ⟨g, hg, hgd, hgn, hgb⟩ := exists_openInterval_map (hr j t) (hd j t) hrI'
      have hex : ι x = c := hι c
      have hloc : (fun y ↦ G (t, y)) =ᶠ[𝓝 x]
          fun y ↦ (e.symm (Prod.map id g (e (ι y)))).1 := by
        have hyI : ∀ᶠ y in 𝓝 x, f y ∈ openInterval :=
          (isOpen_Ioo.preimage f.continuous).mem_nhds hI
        have hg' : ∀ᶠ y in 𝓝 x, (g (e (ι y)).2).1 = r j t (e (ι y)).2.1 := by
          have hc : ContinuousAt (fun y ↦ (e (ι y)).2) x := (continuous_snd.comp
            e.continuous).continuousAt.comp (hιs.continuousOn.continuousAt
              ((isOpen_Ioo.preimage f.continuous).mem_nhds hI))
          rw [← hex] at hg
          exact hc.eventually hg
        filter_upwards [hB x j hj, hyI, hg'] with y hy hyI hgy
        rw [show ι y = ⟨y, hyI⟩ from hι ⟨y, hyI⟩] at hgy ⊢
        rw [he ⟨y, hyI⟩, ← hrb t _ j hy] at hgy
        have hgI : rb t (f y) ∈ openInterval := hgy ▸ (g (e ⟨y, hyI⟩).2).2
        show heightMove f e (rb t) y = _
        rw [heightMove_of_mem f e hyI hgI]
        exact congrArg (fun v ↦ (e.symm ((e ⟨y, hyI⟩).1, v)).1) (Subtype.ext hgy.symm)
      constructor
      · rw [Filter.map_congr hloc, show G (t, x) = (e.symm (Prod.map id g (e (ι x)))).1 from
            hloc.self_of_nhds, hex,
          show (fun y ↦ (e.symm (Prod.map id g (e (ι y)))).1) =
            Subtype.val ∘ e.symm ∘ Prod.map id g ∘ e ∘ ι from rfl,
          ← Filter.map_map, ← Filter.map_map, ← Filter.map_map, ← Filter.map_map,
          show x = c.1 from rfl, (hι' c).1]
        simp only [← Diffeomorph.coe_toHomeomorph, Homeomorph.map_nhds_eq]
        rw [show 𝓝 (e.toHomeomorph c) = 𝓝 (e c).1 ×ˢ 𝓝 (e c).2 from nhds_prod_eq,
          ← Filter.prod_map_map_eq', Filter.map_id, hgn, ← nhds_prod_eq,
          Homeomorph.map_nhds_eq, (Opens.isOpenEmbedding' _).map_nhds_eq]
        rfl
      · show Function.Bijective (mfderiv surfaceModel surfaceModel (fun y ↦ G (t, y)) x)
        rw [hloc.mfderiv_eq]
        have hd₁ : MDifferentiableAt surfaceModel surfaceModel ι x :=
          (hιs.contMDiffAt ((isOpen_Ioo.preimage f.continuous).mem_nhds hI)).mdifferentiableAt
            (by simp)
        have hd₂ : MDifferentiableAt surfaceModel cylinderModel e (ι x) :=
          e.mdifferentiable (by simp) _
        have hgd' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g (e (ι x)).2 := by rw [hex]; exact hgd
        have hd₃ : MDifferentiableAt cylinderModel cylinderModel (Prod.map id g) (e (ι x)) :=
          mdifferentiableAt_id.prodMap' hgd'
        have hd₄ : MDifferentiableAt cylinderModel surfaceModel
            (Subtype.val ∘ e.symm) (Prod.map id g (e (ι x))) :=
          ((contMDiff_subtype_val (n := ∞)).comp e.symm.contMDiff).mdifferentiable (by simp) _
        have hv : MDifferentiableAt surfaceModel surfaceModel (Subtype.val :
            (⟨{x | f x ∈ openInterval}, isOpen_Ioo.preimage f.continuous⟩ : Opens M) → M)
            (e.symm (Prod.map id g (e (ι x)))) :=
          (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _
        rw [show (fun y ↦ (e.symm (Prod.map id g (e (ι y)))).1) =
          (Subtype.val ∘ e.symm) ∘ (Prod.map id g ∘ (e ∘ ι)) from rfl,
          mfderiv_comp x hd₄ (hd₃.comp x (hd₂.comp x hd₁)), mfderiv_comp x hd₃ (hd₂.comp x hd₁),
          mfderiv_comp x hd₂ hd₁]
        have hb₁ : Function.Bijective (mfderiv surfaceModel surfaceModel ι x) := (hι' c).2
        have hb₂ : Function.Bijective (mfderiv surfaceModel cylinderModel e (ι x)) :=
          (e.mfderivToContinuousLinearEquiv (by simp) (ι x)).bijective
        have hb₃ : Function.Bijective
            (mfderiv cylinderModel cylinderModel (Prod.map id g) (e (ι x))) := by
          rw [mfderiv_prodMap mdifferentiableAt_id hgd', mfderiv_id, hex]
          exact Function.bijective_id.prodMap hgb
        have hb₄ : Function.Bijective
            (mfderiv cylinderModel surfaceModel (Subtype.val ∘ e.symm)
              (Prod.map id g (e (ι x)))) := by
          have h := mfderiv_comp (I := cylinderModel) (I' := surfaceModel) (I'' := surfaceModel)
            (Prod.map id g (e (ι x))) (f := e.symm) hv (e.symm.mdifferentiable (by simp) _)
          rw [mfderiv_subtypeVal_opens] at h
          rw [h]
          exact (e.symm.mfderivToContinuousLinearEquiv (by simp) _).bijective
        exact hb₄.comp (hb₃.comp (hb₂.comp hb₁))
    · have h : (fun y ↦ G (t, y)) =ᶠ[𝓝 x] id := (hout x j hj hI).mono fun y hy ↦ hy t
      constructor
      · rw [Filter.map_congr h, show G (t, x) = x from h.self_of_nhds]
        exact Filter.map_id
      · show Function.Bijective (mfderiv surfaceModel surfaceModel (fun y ↦ G (t, y)) x)
        rw [h.mfderiv_eq, mfderiv_id]
        exact Function.bijective_id
  refine ⟨⟨G, hsmooth, fun x hx ↦ ?_, fun t ↦ ?_, fun t x hx ↦ (hlocal t x hx).2⟩,
    fun t x j hx ↦ hGf t x j hx⟩
  · obtain ⟨j, hj⟩ := (hS _).1 hx
    refine heightMove_eq_self f e he ?_
    rw [hrb 0 _ j hj]
    simp [r, Real.smoothTransition.zero_of_nonpos le_rfl]
  · have hcont : Continuous fun x : S ↦ G (t, x.1) :=
      hsmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x ↦ ⟨mem_univ _, x.2⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ ?_
    · intro x x' hxx
      obtain ⟨j, hj⟩ := (hS _).1 x.2
      obtain ⟨i, hi⟩ := (hS _).1 x'.2
      have h₁ : r j t (f x) = r i t (f x') := by
        rw [← hGf t _ j hj, ← hGf t _ i hi]; exact congrArg f hxx
      obtain rfl : j = i := hdisj _ _ _ (hrB j t _ hj) (h₁ ▸ hrB i t _ hi)
      have h₂ : f x = f x' := (strictMono_of_deriv_pos (hd j t)).injective h₁
      by_cases hI : f x ∈ openInterval
      · have hI' : f x' ∈ openInterval := h₂ ▸ hI
        have hg : ∀ z : S, f z ∈ B j → f z ∈ openInterval → rb t (f z) ∈ openInterval :=
          fun z hz hzI ↦ hrb t _ j hz ▸ hrI j t _ hz hzI
        change heightMove f e (rb t) x = heightMove f e (rb t) x' at hxx
        rw [heightMove_of_mem f e hI (hg x hj hI), heightMove_of_mem f e hI' (hg x' hi hI')] at hxx
        have h₃ := congrArg Prod.fst (e.symm.injective (Subtype.ext hxx))
        have h₄ : (⟨x.1, hI⟩ : (⟨{x | f x ∈ openInterval},
            isOpen_Ioo.preimage f.continuous⟩ : Opens M)) = ⟨x'.1, hI'⟩ :=
          e.injective (Prod.ext h₃ (Subtype.ext
            ((he ⟨x.1, hI⟩).trans (h₂.trans (he ⟨x'.1, hI'⟩).symm))))
        exact Subtype.ext (congrArg (fun z ↦ z.1) h₄ :)
      · change heightMove f e (rb t) x = heightMove f e (rb t) x' at hxx
        rw [heightMove, dif_neg hI, heightMove, dif_neg (h₂ ▸ hI)] at hxx
        exact Subtype.ext hxx
    · refine isOpenMap_iff_nhds_le.2 fun x ↦ ?_
      rw [show (fun y : S ↦ G (t, y.1)) = (fun y ↦ G (t, y)) ∘ Subtype.val from rfl,
        ← Filter.map_map, S.isOpenEmbedding'.map_nhds_eq, (hlocal t x x.2).1]

end Canon
