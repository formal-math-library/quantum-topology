/-
A small neighbourhood of the handle of the dented thickened surface.
-/
import Canon.Lemmas.Skein.Relative.CocorePush.Map
import Canon.Lemmas.Skein.HandleSquash
import Canon.Lemmas.Manifold.IccCurve

/-!
# A small neighbourhood of the handle of the dent

For a smooth embedding `D` of the plane in a surface `F` the points of `F × [0, 1]` over
`D (open disc of radius 4)` at the heights above `5/8` form a small neighbourhood of the handle
`D (closed unit disc) × [3/4, 1]` in the sense of `Skein.IsHandleNhd`.

## Main results

* `Skein.Dent.collar`, `Skein.Dent.isHandleNhd_collar`: the neighbourhood.
* `Skein.Dent.snd_of_mem_closure_collar`: its closure stays at the heights from `5/8` on.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Dent

open DiscHandle HandleSquash

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {D : EuclideanSpace ℝ (Fin 2) → F}

/-- The points over the disc of radius `4` at the heights above `5/8`. -/
def collar (D : EuclideanSpace ℝ (Fin 2) → F) : Set (F × unitInterval) :=
  (D '' Metric.ball 0 4) ×ˢ {t : unitInterval | 5 / 8 < (t : ℝ)}

omit [ChartedSpace H' F] in
/-- The closure of the collar stays at the heights from `5/8` on. -/
theorem snd_of_mem_closure_collar {x : F × unitInterval} (hx : x ∈ closure (collar D)) :
    5 / 8 ≤ (x.2 : ℝ) :=
  closure_minimal (t := {x : F × unitInterval | 5 / 8 ≤ (x.2 : ℝ)})
    (fun _ hy => le_of_lt (α := ℝ) hy.2)
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)) hx

/-- The collar is a small neighbourhood of the handle of the dent. -/
theorem isHandleNhd_collar [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsHandleNhd (J.prod (𝓡∂ 1)) (discHandleMap D) (collar D) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDo := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have hτ : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  set σ : F × unitInterval → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Prod.map (invFun D) (fun t : unitInterval => 8 * (t : ℝ) - 7)
  have haff : ContDiff ℝ ∞ fun t : ℝ => 8 * t - 7 := by fun_prop
  have hsnd : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : unitInterval => 8 * (t : ℝ) - 7 :=
    Manifold.contMDiff_comp_subtypeVal_Icc haff
  have hσ : ∀ x ∈ range D ×ˢ (univ : Set unitInterval),
      ContMDiffAt (J.prod (𝓡∂ 1)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) ∞ σ x :=
    fun x hx => (CocorePush.contMDiffAt_invFun_of_isSmoothEmbedding hJ hD x.1 hx.1).prodMap'
      hsnd.contMDiffAt
  have hcl : closure (collar D) ⊆ (D '' Metric.closedBall 0 4) ×ˢ univ :=
    closure_minimal (prod_mono (image_mono Metric.ball_subset_closedBall) (subset_univ _))
      (((isCompact_closedBall 0 4).image hDo.continuous).isClosed.prod isClosed_univ)
  refine ⟨(hDo.isOpenMap _ Metric.isOpen_ball).prod
      (isOpen_lt continuous_const continuous_subtype_val), ?_,
    (((isCompact_closedBall 0 4).image hDo.continuous).prod isCompact_univ).of_isClosed_subset
      isClosed_closure hcl,
    range D ×ˢ univ, squashCoord (1 / 2) ∘ σ, hDo.isOpen_range.prod isOpen_univ,
    hcl.trans (prod_mono (image_subset_range _ _) subset_rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨planeProj p, mem_ball_zero_iff.2 ?_, rfl⟩, ?_⟩
    · linarith [(norm_planeProj_le_one_iff p).2 hp.1]
    · show 5 / 8 < ((discHandleMap D p).2 : ℝ)
      rw [discHandleMap_snd hp.2]
      linarith [(abs_le.1 hp.2).1]
  · rintro ⟨_, t⟩ ⟨⟨v, rfl⟩, -⟩ ⟨_, t'⟩ ⟨⟨v', rfl⟩, -⟩ h
    have h' := LeftInverse.injective (g := fun p => (stretch (1 / 2) (planeProj p), p 2))
      (stretch_squashCoord hτ) h
    simp only [σ, Prod.map, leftInverse_invFun hinj _, Prod.mk.injEq] at h'
    exact Prod.ext (congrArg D h'.1) (Subtype.ext (by linarith [h'.2]))
  · intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hd := (contDiff_squashCoord hτ).contMDiff.contMDiffAt (x := σ x)
    have h := hσ x hx
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact hd.comp x h
  · rintro ⟨_, t⟩ ⟨⟨v, rfl⟩, -⟩
    have hi1 : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (invFun D) (D v) :=
      (CocorePush.contMDiffAt_invFun_of_isSmoothEmbedding hJ hD _
        (mem_range_self v)).mdifferentiableAt (by simp)
    have hi2 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : unitInterval => 8 * (t : ℝ) - 7) t :=
      hsnd.mdifferentiableAt (by simp)
    have hinj1 : Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (invFun D) (D v)) := by
      have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
      have hc := mfderiv_comp v hi1 (hD.contMDiff.mdifferentiableAt (by simp))
      rw [show invFun D ∘ D = id from funext (leftInverse_invFun hinj), mfderiv_id] at hc
      let L : E' →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (invFun D) (D v)
      have hsurj : Surjective L := fun w => ⟨_, (DFunLike.congr_fun hc w).symm⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := E')
        (V₂ := EuclideanSpace ℝ (Fin 2)) (by rw [hJ, finrank_euclideanSpace_fin])
        (f := L.toLinearMap)).2 hsurj
    have hinj2 : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : unitInterval => 8 * (t : ℝ) - 7) t) :=
      Manifold.injective_mfderiv_comp_subtypeVal_Icc t
        (haff.differentiable (by simp) _) (by simp)
    have hd := (contDiff_squashCoord hτ).contMDiff.mdifferentiableAt (x := σ (D v, t)) (by simp)
    have hσd := hi1.prodMap (x := D v) (y := t) hi2
    have hσi : Injective (mfderiv (J.prod (𝓡∂ 1))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) σ (D v, t)) := by
      rw [mfderiv_prodMap hi1 hi2]
      exact Prod.map_injective.2 ⟨hinj1, hinj2⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hσd hσi
    rw [mfderiv_comp _ hd hσd]
    exact (injective_mfderiv_squashCoord hτ (σ (D v, t))).comp hσi
  · intro p hp
    simp only [σ, comp_apply, Prod.map, discHandleMap_snd hp.2, id]
    rw [show invFun D (discHandleMap D p).1 = planeProj p from leftInverse_invFun hinj _,
      show 8 * (7 / 8 + p 2 / 8) - 7 = p 2 by ring]
    exact squashCoord_of_norm_le hτ ((norm_planeProj_le_one_iff p).2 hp.1)
  all_goals
    have himg : (squashCoord (1 / 2) ∘ σ) '' collar D =
        {p | ‖planeProj p‖ < 2 ∧ p 2 ∈ Ioc (-2 : ℝ) 1} := by
      rw [image_comp, ← image_squashCoord hτ]
      congr 1
      ext x
      constructor
      · rintro ⟨⟨_, t⟩, ⟨⟨v, hv, rfl⟩, ht : 5 / 8 < (t : ℝ)⟩, rfl⟩
        rw [mem_ball_zero_iff] at hv
        simp only [σ, Prod.map, leftInverse_invFun hinj _, mem_ofPred_eq, mem_Ioc]
        exact ⟨by linarith, by linarith, by linarith [t.2.2]⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨(D x.1, ⟨(x.2 + 7) / 8, by linarith, by linarith⟩),
          ⟨⟨x.1, mem_ball_zero_iff.2 (by linarith), rfl⟩,
            (show (5 : ℝ) / 8 < (x.2 + 7) / 8 by linarith)⟩, ?_⟩
        simp only [σ, Prod.map, leftInverse_invFun hinj _]
        exact Prod.ext rfl (by ring)
    rw [himg]
  · exact convex_wideCylinder (convex_Ioc _ _)
  · intro p hp
    exact ⟨((norm_planeProj_lt_iff two_pos p).1 hp.1).trans_eq (by norm_num),
      abs_lt.2 ⟨hp.2.1, hp.2.2.trans_lt (by norm_num)⟩⟩

end Skein.Dent
