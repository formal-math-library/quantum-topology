/-
The strands of moving framed points of the plane.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Frame

/-!
# Strands of moving framed points

A point of the plane with a vector that moves with the height traces a coloured strand, directed
upwards. It is the image of the vertical ribbon at the centre of the unit square under the affine
frames of the moving point, and every family of maps that moves some framed point in the same way
gives the same strand.

## Main definitions

* `RibbonGraphB.frameStrand`: the strand.

## Main statements

* `RibbonGraphB.SurfaceBoundary.cylinder_single_across_congr`: it depends only on the moving
  framed point.
* `RibbonGraphB.frameStrand_eq_sup_halves`: the strand of a path is that of its first half below
  that of its second half.
-/

open CategoryTheory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (ℝ × ℝ) M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The differential of a level-preserving map at a point, by the velocity of its image and the
differential of the embedding of the level. -/
theorem spaceMapCLM_levelMap_apply {f : ℝ → M → N} {c : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hc : ContDiff ℝ ∞ c) (p : M) (t y w : ℝ) (v : ℝ × ℝ) :
    spaceMapCLM (levelMap f c id) (p, t) (y * v.1, y * v.2, w) =
      y • mapDeriv (f (c t)) p (v.1, v.2, 0) +
        w • spaceDeriv (fun h => levelMap f c id (p, h)) t 1 := by
  have e : spaceDeriv (fun h : ℝ => ((p, h) : M × ℝ)) t 1 = (0, 0, 1) := by
    unfold spaceDeriv
    rw [mfderiv_const]
    exact Prod.ext rfl (Prod.ext rfl (by simp))
  have hd := (contMDiff_levelMap hf hc (contDiff_id (𝕜 := ℝ) (n := ∞))).mdifferentiableAt
    (x := (p, t)) (by simp)
  rw [spaceDeriv_comp_space (g := fun h : ℝ => ((p, h) : M × ℝ)) hd
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)) 1, e,
    ← spaceMapCLM_levelMap_horizontal hf hc contDiff_id (p, t) v.1 v.2, ← map_smul, ← map_smul,
    ← map_add]
  congr 1
  simp

variable {C : Type u} [Category.{v} C]

/-- The image of a vertical ribbon under a level-preserving map depends only on the framed point
at each height. -/
theorem SurfaceBoundary.cylinder_single_across_congr {f : ℝ → M → N} {f' : ℝ → M' → N}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hf' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M' => f' z.1 z.2))
    {c c' : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc' : ContDiff ℝ ∞ c')
    {U : Opens M} {U' : Opens M'} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M}
    {ξ' : TangentBundle 𝓘(ℝ, ℝ × ℝ) M'} (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0)
    (hξ' : ξ'.proj ∈ U') (hv' : ξ'.snd ≠ 0) (a : C) (ε : Bool)
    (hpt : ∀ s, f (c s) ξ.proj = f' (c' s) ξ'.proj)
    (hvec : ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f (c s)) ξ.proj ξ.snd : ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f' (c' s)) ξ'.proj ξ'.snd : ℝ × ℝ)) :
    (SurfaceBoundary.single U ξ hξ hv a ε).cylinder.across (levelMap f c id) =
      (SurfaceBoundary.single U' ξ' hξ' hv' a ε).cylinder.across (levelMap f' c' id) := by
  have hγ : (fun h => levelMap f c id (ξ.proj, h)) = fun h => levelMap f' c' id (ξ'.proj, h) :=
    funext fun h => Prod.ext (hpt h) rfl
  have hm : ∀ t, mapDeriv (f (c t)) ξ.proj ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) =
      mapDeriv (f' (c' t)) ξ'.proj ((ξ'.snd : ℝ × ℝ).1, (ξ'.snd : ℝ × ℝ).2, 0) := fun t =>
    Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) (hvec t) :)
      (Prod.ext (congrArg (fun z : ℝ × ℝ => z.2) (hvec t) :) rfl)
  have hz : ∀ (t y w : ℝ),
      spaceMapCLM (levelMap f c id) (ξ.proj, t)
          (y * (ξ.snd : ℝ × ℝ).1, y * (ξ.snd : ℝ × ℝ).2, w) =
        spaceMapCLM (levelMap f' c' id) (ξ'.proj, t)
          (y * (ξ'.snd : ℝ × ℝ).1, y * (ξ'.snd : ℝ × ℝ).2, w) := fun t y w =>
    (spaceMapCLM_levelMap_apply hf hc ξ.proj t y w ξ.snd).trans
      ((congrArg₂ (fun p q => y • p + w • q) (hm t) (congrArg (spaceDeriv · t 1) hγ)).trans
        (spaceMapCLM_levelMap_apply hf' hc' ξ'.proj t y w ξ'.snd).symm)
  have hvert : ∀ (t w : ℝ), spaceMapCLM (levelMap f c id) (ξ.proj, t) (0, 0, w) =
      spaceMapCLM (levelMap f' c' id) (ξ'.proj, t) (0, 0, w) := fun t w => by
    simpa using hz t 0 w
  refine Prod.ext ?_ ((image_empty _).trans (image_empty _).symm)
  ext z
  simp only [SurfaceFigure.across, SurfaceBoundary.cylinder, SurfaceBoundary.single, mem_image,
    mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain rfl : b = (ξ, a, ε) := mem_singleton_iff.1 hb
    exact ⟨_, ⟨(ξ', a, ε), mem_singleton _, t, ht, x, hx, y, hy, w, rfl⟩,
      Prod.ext (congrFun hγ t).symm (Prod.ext (hvert t _).symm (Prod.ext (hz t y w).symm rfl))⟩
  · rintro ⟨_, ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain rfl : b = (ξ', a, ε) := mem_singleton_iff.1 hb
    exact ⟨_, ⟨(ξ, a, ε), mem_singleton _, t, ht, x, hx, y, hy, w, rfl⟩,
      Prod.ext (congrFun hγ t) (Prod.ext (hvert t _) (Prod.ext (hz t y w) rfl))⟩

/-- The strand traced by the moving framed point `u`, of colour `a`, directed upwards. -/
def frameStrand (u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (a : C) : SurfaceFigure (ℝ × ℝ) C :=
  (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
      (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) a true).cylinder.across
    (levelMap (fun t => planeFrame (u t)) id id)

/-- A family of maps that moves a framed point along `u` traces the strand of `u`. -/
theorem cylinder_single_across_eq_frameStrand {f : ℝ → M → ℝ × ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu : ContDiff ℝ ∞ u)
    {U : Opens M} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0) (a : C)
    (hpt : ∀ s, f (c s) ξ.proj = (u s).1)
    (hvec : ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f (c s)) ξ.proj ξ.snd : ℝ × ℝ) = (u s).2) :
    (SurfaceBoundary.single U ξ hξ hv a true).cylinder.across (levelMap f c id) =
      frameStrand u a :=
  SurfaceBoundary.cylinder_single_across_congr hf
    (contDiff_uncurry_planeFrame.contMDiff.comp
      ((hu.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd))
    hc contDiff_id hξ hv _ _ a true (fun s => (hpt s).trans (planeFrame_centre _).symm) fun s => by
      rw [hvec s]
      exact ((congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0))
        (mfderiv_planeFrame (u s) (1 / 2, 1 / 2))).trans (by simp)).symm

/-- The strand of a path is the strand of its first half, retracted to the lower half, with that
of its second half, retracted to the upper half. -/
theorem frameStrand_eq_sup_halves {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu : ContDiff ℝ ∞ u) (a : C) :
    frameStrand u a =
      (frameStrand (fun h => u (h / 2)) a).mapSpace (surfaceSqueeze false) ⊔
        (frameStrand (fun h => u ((1 + h) / 2)) a).mapSpace (surfaceSqueeze true) := by
  set X := SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
    (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) a true
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × ℝ) => planeFrame (u z.1) z.2) :=
    contDiff_uncurry_planeFrame.contMDiff.comp
      ((hu.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)
  have half : ∀ top : Bool,
      (frameStrand (fun h => u ((level top + h) / 2)) a).mapSpace (surfaceSqueeze top) =
        (X.segments (Icc (level top / 2) ((level top + 1) / 2))).across
          (levelMap (fun t => planeFrame (u t)) id id) := fun top => by
    have hc : ContDiff ℝ ∞ fun h : ℝ => (level top + h) / 2 :=
      (contDiff_const.add contDiff_id).div_const 2
    have hsq : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (surfaceSqueeze top : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) :=
      contMDiff_fst.prodMk ((contMDiff_const.add contMDiff_snd).div_const 2)
    rw [frameStrand, ← SurfaceFigure.across_eq_mapSpace,
      SurfaceFigure.across_comp _ (fun z _ => hsq.mdifferentiableAt (by simp))
        fun z _ => (contMDiff_levelMap (f := fun t => planeFrame (u ((level top + t) / 2)))
          (contDiff_uncurry_planeFrame.contMDiff.comp
            (((hu.comp hc).contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd))
          contDiff_id contDiff_id).mdifferentiableAt (by simp)]
    show X.cylinder.across (levelMap (fun t => planeFrame (u t))
      (fun h : ℝ => (level top + h) / 2) fun h : ℝ => (level top + h) / 2) = _
    rw [X.cylinder_eq_segments, X.segments_across_levelMap (γ := id)
      (c := fun h : ℝ => (level top + h) / 2) hf hc
      contDiff_id
      (fun t _ => by simp) fun t _ => Filter.Eventually.of_forall fun _ => rfl]
    congr 2
    rw [ContinuousOn.image_Icc_of_monotoneOn zero_le_one (by fun_prop)
      (Monotone.monotoneOn (fun x y hxy => by linarith) _)]
    simp
  have h0 := half false
  have h1 := half true
  simp only [level, Bool.false_eq_true, if_false, if_true, zero_add, zero_div] at h0 h1
  rw [h0, h1, ← SurfaceFigure.across_sup, ← X.segments_union,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rfl

end RibbonGraphB

end
