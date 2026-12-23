/-
Diagrams moved level by level by two paths of affine frames with the same ends.
-/
import Canon.Lemmas.RibbonGraph.Surface.CouponFunctor
import Canon.Lemmas.RibbonGraph.Surface.LevelMotion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Frame

/-!
# Paths of affine frames

Two smooth paths of affine frames of the plane with the same ends, whose interpolations keep the
vectors non-zero, move a diagram level by level to diagrams with the same morphism: the
interpolations give an isotopy, as one affine map after the inverse of another is affine again.

## Main definitions

* `RibbonGraphB.planeFrameRatio`: the frame that carries one frame to another.

## Main statements

* `RibbonGraphB.SkeinCat.arrow_mk_mapLevel_planeFrame_eq`: the morphisms are equal.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The frame of the affine map that carries the frame of `b` to the frame of `a`. -/
def planeFrameRatio (a b : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let q : ℝ × ℝ := ((a.2.1 * b.2.1 + a.2.2 * b.2.2) / (b.2.1 * b.2.1 + b.2.2 * b.2.2),
    (a.2.2 * b.2.1 - a.2.1 * b.2.2) / (b.2.1 * b.2.1 + b.2.2 * b.2.2))
  ((a.1.1 + ((1 / 2 - b.1.1) * q.1 - (1 / 2 - b.1.2) * q.2),
    a.1.2 + ((1 / 2 - b.1.1) * q.2 + (1 / 2 - b.1.2) * q.1)), q)

theorem planeFrameRatio_snd_mul {a b : (ℝ × ℝ) × (ℝ × ℝ)} (hb : b.2 ≠ 0) :
    (planeFrameRatio a b).2.1 * b.2.1 - (planeFrameRatio a b).2.2 * b.2.2 = a.2.1 ∧
      (planeFrameRatio a b).2.2 * b.2.1 + (planeFrameRatio a b).2.1 * b.2.2 = a.2.2 := by
  have hn := (normSq_pos_of_ne_zero hb).ne'
  constructor <;>
  · simp only [planeFrameRatio]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    first
      | rw [← sub_div, div_eq_iff hn]
      | rw [← add_div, div_eq_iff hn]
    ring

theorem planeFrame_ratio {a b : (ℝ × ℝ) × (ℝ × ℝ)} (hb : b.2 ≠ 0) (p : ℝ × ℝ) :
    planeFrame (planeFrameRatio a b) (planeFrame b p) = planeFrame a p := by
  obtain ⟨h1, h2⟩ := planeFrameRatio_snd_mul (a := a) hb
  simp only [planeFrameRatio] at h1 h2
  refine Prod.ext ?_ ?_ <;> simp only [planeFrame, planeFrameRatio]
  · linear_combination (p.1 - 1 / 2) * h1 - (p.2 - 1 / 2) * h2
  · linear_combination (p.1 - 1 / 2) * h2 + (p.2 - 1 / 2) * h1

theorem planeFrameRatio_self {a : (ℝ × ℝ) × (ℝ × ℝ)} (ha : a.2 ≠ 0) :
    planeFrameRatio a a = ((1 / 2, 1 / 2), (1, 0)) := by
  have hn := (normSq_pos_of_ne_zero ha).ne'
  have h0 : a.2.2 * a.2.1 - a.2.1 * a.2.2 = 0 := by ring
  simp [planeFrameRatio, div_self hn, h0]

theorem planeFrame_ratio_self {a : (ℝ × ℝ) × (ℝ × ℝ)} (ha : a.2 ≠ 0) :
    planeFrame (planeFrameRatio a a) = id := by
  rw [planeFrameRatio_self ha, planeFrame_standard]

theorem planeFrameRatio_snd_ne_zero {a b : (ℝ × ℝ) × (ℝ × ℝ)} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (planeFrameRatio a b).2 ≠ 0 := by
  intro h
  simp only [planeFrameRatio, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    div_eq_zero_iff, (normSq_pos_of_ne_zero hb).ne', or_false] at h
  have := mul_pos (normSq_pos_of_ne_zero ha) (normSq_pos_of_ne_zero hb)
  nlinarith [h.1, h.2, mul_self_nonneg (a.2.1 * b.2.1 + a.2.2 * b.2.2)]

theorem contDiff_planeFrameRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : E → (ℝ × ℝ) × (ℝ × ℝ)} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hne : ∀ x, (β x).2 ≠ 0) : ContDiff ℝ ∞ fun x => planeFrameRatio (α x) (β x) := by
  have hn : ∀ x, (β x).2.1 * (β x).2.1 + (β x).2.2 * (β x).2.2 ≠ 0 := fun x =>
    (normSq_pos_of_ne_zero (hne x)).ne'
  have h1 : ContDiff ℝ ∞ fun x => ((α x).2.1 * (β x).2.1 + (α x).2.2 * (β x).2.2) /
      ((β x).2.1 * (β x).2.1 + (β x).2.2 * (β x).2.2) := by
    refine ContDiff.div ?_ ?_ hn <;> fun_prop
  have h2 : ContDiff ℝ ∞ fun x => ((α x).2.2 * (β x).2.1 - (α x).2.1 * (β x).2.2) /
      ((β x).2.1 * (β x).2.1 + (β x).2.2 * (β x).2.2) := by
    refine ContDiff.div ?_ ?_ hn <;> fun_prop
  unfold planeFrameRatio
  fun_prop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **Paths of frames with the same ends.** If the vectors of the interpolations do not vanish,
the images of a diagram under the two paths give the same arrow of the skein category. -/
theorem arrow_mk_mapLevel_planeFrame_eq (S : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) A B)
    {u₀ u₁ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hne₀ : ∀ t ∈ Icc (0 : ℝ) 1, (u₀ t).2 ≠ 0) (hne₁ : ∀ t ∈ Icc (0 : ℝ) 1, (u₁ t).2 ≠ 0)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, ((1 - σ) • u₀ t + σ • u₁ t).2 ≠ 0)
    {c : ℝ → ℝ} {t₀ t₁ : ℝ} (hL : IsLevelChange c id t₀ t₁) (h₀ : u₀ t₀ = u₁ t₀)
    (h₁ : u₀ t₁ = u₁ t₁) :
    Arrow.mk (homMk k θ (S.mapLevel (isEmbeddingIsotopy_planeFrame hu₀ hne₀) hL)) =
      Arrow.mk (homMk k θ (S.mapLevel (isEmbeddingIsotopy_planeFrame hu₁ hne₁) hL)) := by
  set hf₀ := isEmbeddingIsotopy_planeFrame hu₀ hne₀
  set g : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun σ h => planeFrame
    (planeFrameRatio ((1 - σ) • u₀ (c h) + σ • u₁ (c h)) (u₀ (c h))) with hg
  set F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun σ => levelMap (g σ) id id with hF
  have hne : ∀ h, (u₀ (c h)).2 ≠ 0 := fun h => hne₀ _ (hL.time_mem h)
  have hc := hL.contDiff_time
  have hr : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      planeFrameRatio ((1 - z.1) • u₀ (c z.2) + z.1 • u₁ (c z.2)) (u₀ (c z.2)) :=
    contDiff_planeFrameRatio (by fun_prop) (by fun_prop) fun z => hne _
  have hgσ : ∀ σ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × ℝ) => g σ z.1 z.2) := fun σ =>
    contDiff_uncurry_planeFrame.contMDiff.comp
      (((hr.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp
        contMDiff_fst).prodMk_space contMDiff_snd)
  have hFsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × (ℝ × ℝ) × ℝ => F z.1 z.2) :=
    (contDiff_uncurry_planeFrame.contMDiff.comp
      ((hr.contMDiff.comp
        (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))).prodMk_space
          (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hsegc : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ h,
      (planeFrameRatio ((1 - σ) • u₀ (c h) + σ • u₁ (c h)) (u₀ (c h))).2 ≠ 0 := fun σ hσ h =>
    planeFrameRatio_snd_ne_zero (hseg _ (hL.time_mem h) σ hσ) (hne h)
  have hsupp : ∀ x ∈ (S.mapLevel hf₀ hL).support, x ∈ (univ : Set ((ℝ × ℝ) × ℝ)) :=
    fun _ _ => mem_univ _
  obtain ⟨E, hE, hEfig⟩ := (S.mapLevel hf₀ hL).exists_isomorphic_of_motion (F := F)
    isOpen_univ hsupp hFsm.contMDiffOn
    (fun x _ => by
      refine Prod.ext ?_ rfl
      show g 0 x.2 x.1 = x.1
      simp only [hg, sub_zero, one_smul, zero_smul, add_zero]
      exact congrFun (planeFrame_ratio_self (hne _)) _)
    (fun σ hσ x _ y _ hxy => by
      have h2 : x.2 = y.2 := (congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hxy :)
      refine Prod.ext (injective_planeFrame (hsegc σ hσ x.2) ?_) h2
      have h1 : g σ x.2 x.1 = g σ y.2 y.1 := (congrArg (fun z : (ℝ × ℝ) × ℝ => z.1) hxy :)
      rw [← h2] at h1
      exact h1)
    (fun σ hσ x _ => by
      show 0 < det3 (spaceMapCLM (F σ) x (1, 0, 0)) (spaceMapCLM (F σ) x (0, 1, 0))
        (spaceMapCLM (F σ) x (0, 0, 1))
      rw [det3_spaceMapCLM_levelMap (hgσ σ) contDiff_id contDiff_id, deriv_id, mul_one]
      exact det_mfderiv_planeFrame_pos (hsegc σ hσ _) _)
    (fun σ _ c₀ q hq => by
      show 0 < (spaceMapCLM (F σ) ((S.mapLevel hf₀ hL).plaque c₀ q) _).2.2
      rw [spaceMapCLM_levelMap_height differentiableAt_id, deriv_id, one_mul]
      exact (S.mapLevel hf₀ hL).plaque_upward c₀ q hq)
    (fun σ _ x _ _ h2 => ⟨trivial, h2⟩)
    (fun top a _ => by
      have hev : ∀ᶠ h in 𝓝 (level top), u₀ (c h) = u₁ (c h) := by
        cases top
        · exact hL.time_bottom.mono fun h hh => by rw [hh, h₀]
        · exact hL.time_top.mono fun h hh => by rw [hh, h₁]
      refine ((continuousAt_snd.tendsto (x := ((a.1.proj, level top) : (ℝ × ℝ) × ℝ))).eventually
        hev).mono fun x hx σ => Prod.ext ?_ rfl
      show g σ x.2 x.1 = x.1
      simp only [hg, ← hx, ← add_smul, sub_add_cancel, one_smul]
      exact congrFun (planeFrame_ratio_self (hne _)) _)
  rw [homMk_eq_of_isomorphic k θ hE.isomorphic]
  refine arrow_mk_homMk_eq_of_figure_eq k θ ?_ ?_ ?_
  · exact SurfaceBoundary.ext_pts
      (by rw [IsEmbeddingIsotopy.image, IsEmbeddingIsotopy.image]; simp [SurfaceBoundary.map, h₀])
  · exact SurfaceBoundary.ext_pts
      (by rw [IsEmbeddingIsotopy.image, IsEmbeddingIsotopy.image]; simp [SurfaceBoundary.map, h₁])
  · rw [hEfig, ← SurfaceFigure.across_eq_mapSpace, SurfaceDiagram.figure_mapLevel,
      SurfaceDiagram.figure_mapLevel,
      SurfaceFigure.across_comp (Θ := levelMap (fun t => planeFrame (u₀ t)) c id) (Ψ := F 1) _
        (fun z _ => ((hFsm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp)))
        (fun z _ => (contMDiff_levelMap hf₀.contMDiff hL.contDiff_time
          contDiff_id).mdifferentiableAt (by simp))]
    refine congrArg (S.figure.across ·) (funext fun x => Prod.ext ?_ rfl)
    show planeFrame (u₁ (c x.2)) x.1 = g 1 x.2 (planeFrame (u₀ (c x.2)) x.1)
    simp only [hg, sub_self, zero_smul, one_smul, zero_add]
    exact (planeFrame_ratio (hne _) _).symm

end SkeinCat

end RibbonGraphB

end
