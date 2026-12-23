import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LevelCore
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Curves of a surface pushed to a side

The cores of disjoint bands of a surface in space, pushed along a collar to level one and framed
along the surface, form a framed link. The thickened bands are tubes with these framings.

## Main definitions

* `Canon.SurgeryDiagram.surfaceLink`: the framed link;
* `Canon.SurgeryDiagram.surfaceTube`: its tubes;
* `Canon.SurgeryDiagram.middle`: the surface in the three-sphere.

## Main results

* `Canon.SurgeryDiagram.hasTubeFramings_surfaceTube`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurgeryDiagram

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F) {m : ℕ} (b : Fin m → SignedBand F)

/-- The surface at level zero of a collar, in the three-sphere. -/
def middle : Set SphereThree := range fun p => toSphereThree (c.toFun (p, 0))

/-- The direction across a band frames its core at a level. -/
theorem isFraming_across (b : SignedBand F) (z : ℝ) :
    IsFraming (c.levelCore b z) (c.across b z) := by
  refine ⟨c.contDiff_fderiv_thickBand_apply b z _, fun t => ?_, fun t r h => ?_⟩
  · simp only [LayerCollar.across, c.fderiv_thickBand_add_one]
  · rw [show deriv (c.levelCore b z) t = _ from (c.hasDerivAt_thickBand b z t).deriv,
      LayerCollar.across, ← map_smul] at h
    have := c.injective_fderiv_thickBand _ _ _ h
    simp at this

variable (hb : Pairwise (Disjoint on fun i => range (b i).band))

/-- The cores of disjoint bands pushed to level one, framed along the surface. -/
def surfaceLink : SpatialFramedLink where
  numComponents := m
  curve i := c.levelCore (b i) 1
  smooth i := (c.contDiff_levelCore (b i)).comp (contDiff_const.prodMk contDiff_id)
  periodic i := c.periodic_levelCore (b i) 1
  deriv_ne_zero i := c.deriv_thickBand_ne_zero (b i) 1
  eq_imp i j s t h := by
    obtain rfl : i = j := by
      by_contra hne
      exact c.levelCore_ne (b i) 1 (Or.inr ((hb hne).mono (range_subset_iff.2 fun u =>
        mem_range_self (u, (0 : ℝ))) (range_subset_iff.2 fun u => mem_range_self (u, (0 : ℝ)))))
        s t h
    exact ⟨rfl, c.exists_int_of_levelCore_eq (b i) 1 h⟩
  framing i := c.across (b i) 1
  isFraming i := isFraming_across c (b i) 1

/-- The tube about a core: the band thickened about level one. -/
def surfaceTube (i : Fin m) (p : ℝ × ℂ) : E3 :=
  c.thickBand (b i) 1 (tubeBandCoord p)

/-- The differential of a tube. -/
theorem fderiv_surfaceTube_apply (i : Fin m) (p v : ℝ × ℂ) :
    fderiv ℝ (surfaceTube c b i) p v =
      fderiv ℝ (c.thickBand (b i) 1) (tubeBandCoord p) ((v.1, v.2.re), v.2.im) := by
  have hJ : HasFDerivAt (fun p : ℝ × ℂ => ((p.1, p.2.re), p.2.im))
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    (hasFDerivAt_fst.prodMk (Complex.reCLM.hasFDerivAt.comp _ hasFDerivAt_snd)).prodMk
      (Complex.imCLM.hasFDerivAt.comp _ hasFDerivAt_snd)
  have h : HasFDerivAt (surfaceTube c b i) _ p :=
    ((c.contDiff_thickBand (b i) 1).differentiable (by simp) _).hasFDerivAt.comp p hJ
  rw [h.fderiv]
  rfl

/-- The differential of a tube is bijective. -/
theorem bijective_fderiv_surfaceTube (i : Fin m) (p : ℝ × ℂ) :
    Bijective (fderiv ℝ (surfaceTube c b i) p) := by
  have hinj : Injective (fderiv ℝ (surfaceTube c b i) p) := fun u v e => by
    rw [fderiv_surfaceTube_apply, fderiv_surfaceTube_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (c.injective_fderiv_thickBand (b i) 1 _ e)
    exact Prod.ext (congrArg (fun x : ℝ × ℝ => x.1) e₁)
      (Complex.ext (congrArg (fun x : ℝ × ℝ => x.2) e₁) e₂)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (surfaceTube c b i) p).toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- The tubes are open tubes about the link. -/
theorem isOpenTubeFamily_surfaceTube :
    (surfaceLink c b hb).toLink.IsOpenTubeFamily (surfaceTube c b) where
  smooth i := (c.contDiff_thickBand (b i) 1).comp
    (show ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1, p.2.re), p.2.im) from
      (contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)).prodMk
        (Complex.imCLM.contDiff.comp contDiff_snd))
  periodic i t x := congrArg c.toFun (Prod.ext ((b i).isAnnularBand.periodic t _) rfl)
  deriv_bijective i p := bijective_fderiv_surfaceTube c b i p
  eq_imp i j p q h := by
    obtain ⟨e, hl⟩ := Prod.ext_iff.1 (c.injective h)
    obtain rfl : i = j := by_contra fun hne =>
      disjoint_left.1 (hb hne) (mem_range_self _) ⟨_, e.symm⟩
    obtain ⟨hre, k, hk⟩ := (b i).isAnnularBand.injective_mod _ _ e
    exact ⟨rfl, Complex.ext hre (add_left_cancel hl), k, hk⟩
  core i t := rfl

/-- The tubes realise the framings along the surface. -/
theorem hasTubeFramings_surfaceTube :
    (surfaceLink c b hb).toLink.HasTubeFramings (surfaceTube c b)
      (surfaceLink c b hb).framingNumber :=
  Link.hasTubeFramings_of_hasPushOffLinking (isOpenTubeFamily_surfaceTube c b hb) fun i => by
    have h : Link.tubeVector (L := (surfaceLink c b hb).toLink) (surfaceTube c b) i =
        (surfaceLink c b hb).framing i :=
      funext fun t => fderiv_surfaceTube_apply c b i (t, 0) (0, 1)
    rw [h]
    exact (surfaceLink c b hb).hasPushOffLinking_framingNumber i

/-- Points off the side lie off the link, as do points of the surface. -/
theorem disjoint_sphereImage_surfaceLink {W : Set SphereThree}
    (hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t) :
    Disjoint (Wᶜ ∪ middle c) (surfaceLink c b hb).toLink.sphereImage := by
  refine disjoint_left.2 ?_
  rintro x hx ⟨y, hy, rfl⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  rcases hx with hx | ⟨p, hp⟩
  · exact hx ((hside ((b i).band (t, 0)) (1 + 0)).2 (by norm_num))
  · have := congrArg Prod.snd (c.injective (toSphereThree_injective hp))
    norm_num at this

end Canon.SurgeryDiagram
