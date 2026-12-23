/-
The exact fields between a moving field and its late end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRules

/-!
# The fields between a moving field and its late end

A moving field has a field at late times. The fields between these two, with a fixed ratio, are a
moving field, too: its motion is smaller.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_lineMap`: the fields between two exact fields.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_lineMap`: the smaller motion.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Sections between the end and a section that tends to it. -/
theorem HasEnd.lineMap {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x w : Y → ℍ[ℝ]}
    {σ : ℝ → Y → ℍ[ℝ]} (h : HasEnd e x σ) (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) (u : ℝ) :
    HasEnd e (AffineMap.lineMap w x u) fun t => AffineMap.lineMap w (σ t) u := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun l => ?_⟩
  obtain ⟨C, hC⟩ := h l
  have h1 : (fun t y => AffineMap.lineMap w (σ t) u y - AffineMap.lineMap w x u y) =
      fun t y => (u • ContinuousLinearMap.id ℝ ℍ[ℝ]) (σ t y - x y) := by
    funext t y
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    module
  refine ⟨|u| * C, fun t ht y => ?_⟩
  rw [h1, pathDerivs_clm he _ (hσ.sub (hx.comp contMDiff_snd))]
  change ‖u • pathDerivs e (fun t y => σ t y - x y) l t y‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t ht y) (abs_nonneg u)

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o}

/-- The exact fields between two exact fields. -/
theorem ExactField.exists_lineMap (h : G'.frame = G.frame) (u : ℝ) : ∃ H : ExactField o,
    H.frame = G.frame ∧ H.form = AffineMap.lineMap G.form G'.form u ∧
      H.field = AffineMap.lineMap G.field G'.field u := by
  simp only [AffineMap.lineMap_apply_module]
  have h1 := G.isSmoothForm.const_smul (1 - u)
  have h2 := G'.isSmoothForm.const_smul u
  obtain ⟨H, hH, hH'⟩ := exists_exactField G.isPositiveFrame (h1.add h2)
  refine ⟨H, hH, hH', funext₂ fun x k => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    H.field_apply, G.field_apply, G'.field_apply, h, hH, hH', extDeriv_add h1 h2,
    Manifold.extDeriv_smul, Manifold.extDeriv_smul]
  rfl

/-- **The motion of a field can be made smaller**: the fields between the late end and the moving
field are a moving field, too. -/
theorem IsMovingField.exists_lineMap (hF : IsMovingField F A G G') (u : ℝ) :
    ∃ (F' : ℝ → ExactField o) (H : ExactField o), IsMovingField F' A H G' ∧
      (H.frame = G.frame ∧ H.form = AffineMap.lineMap G'.form G.form u ∧
        H.field = AffineMap.lineMap G'.field G.field u) ∧
      (∀ t, (F' t).form = AffineMap.lineMap G'.form (F t).form u) ∧
      ∀ R t, stoppedField F' H G' R t = AffineMap.lineMap G'.field (stoppedField F G G' R t) u ∧
        ∀ e, stoppedForm e F' H G' R t =
          AffineMap.lineMap (formField e G'.form) (stoppedForm e F G G' R t) u := by
  obtain ⟨H, hH, hH1, hH2⟩ := ExactField.exists_lineMap (G := G') (G' := G) hF.frame_end_eq.symm u
  choose F' hF' hF1 hF2 using fun t => ExactField.exists_lineMap (G := G') (G' := F t)
    ((hF.frame_eq t).trans hF.frame_end_eq.symm) u
  have hform {E K : ExactField o} (h : K.form = AffineMap.lineMap G'.form E.form u)
      (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) :
      formField e K.form = AffineMap.lineMap (formField e G'.form) (formField e E.form) u := by
    rw [h, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    rfl
  have hHG := hH.trans hF.frame_end_eq
  have he := G.isFrame
  have hq {E K : ExactField o} (h : K.form = AffineMap.lineMap G'.form E.form u) :
      (fun x => imQ (formField G.frame K.form x)) =
        AffineMap.lineMap (fun x => imQ (formField G.frame G'.form x))
          (fun x => imQ (formField G.frame E.form x)) u := by
    rw [hform h]
    funext x
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, imQ_add, imQ_smul]
  have hG (E : ExactField o) := contMDiff_imQ (contMDiff_formField he E.isSmoothForm)
  have hFs := contMDiff_imQ hF.contMDiff_form
  refine ⟨F', H, ⟨fun t => ?_, ?_, ?_, fun t x hx => ?_, ?_, ?_⟩, ⟨hHG, hH1, hH2⟩,
    hF1, fun R t => ⟨?_, fun e => ?_⟩⟩
  · rw [hF', hH]
  · rw [hH]
  · rw [hHG]
    have h1 : (fun p : ℝ × M => formField G.frame (F' p.1).form p.2) = fun p =>
        (1 - u) • formField G.frame G'.form p.2 + u • formField G.frame (F p.1).form p.2 :=
      funext fun p => (congrFun (hform (hF1 p.1) _) p.2).trans
        (congrFun (AffineMap.lineMap_apply_module _ _ u) p.2)
    rw [h1]
    let L (c : ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := c • .id ℝ _
    exact ((L (1 - u)).contMDiff.comp ((contMDiff_formField he G'.isSmoothForm).comp
      contMDiff_snd)).add ((L u).contMDiff.comp hF.contMDiff_form)
  · rw [hF1, hH1, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    simp [hF.form_eq t x hx]
  · rw [hHG, hq hH1, show (fun t x => imQ (formField G.frame (F' (-t)).form x)) = _ from
      funext fun t => hq (hF1 (-t))]
    exact hF.hasEnd_neg.lineMap he (hG G) (hFs.comp ((contDiff_neg.contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)) u
  · rw [hHG, show (fun t x => imQ (formField G.frame (F' t).form x)) = _ from
      funext fun t => hq (hF1 t)]
    have h1 := hF.hasEnd.lineMap he (w := fun x => imQ (formField G.frame G'.form x)) (hG G') hFs u
    rwa [AffineMap.lineMap_same_apply] at h1
  · funext x
    simp only [stoppedField, hF2, hH2, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply]
    module
  · funext x
    simp only [stoppedForm, hform (hF1 _), hform hH1, AffineMap.lineMap_apply_module, Pi.add_apply,
      Pi.smul_apply]
    module

end SeibergWitten.HeegaardPlug
