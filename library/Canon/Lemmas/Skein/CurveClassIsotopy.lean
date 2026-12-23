/-
Isotopic unions of curves of a surface have the same class in the skein algebra.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Skein.CurveClass
import Canon.Surface.SmoothMulticurve

/-!
# The classes of isotopic curves

A smooth isotopy of an oriented surface moves the vertical bands over a finite disjoint union of
smooth simple closed curves by an isotopy, so the class of the union does not change.

## Main results

* `Skein.curveClass_eq_of_smoothIsotopic`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- An isotopy of the surface does not change the class of a finite disjoint union of smooth
simple closed curves. -/
theorem curveClass_eq_of_smoothIsotopic (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (Function.onFun Disjoint c))
    {D : Set F} (h : SmoothIsotopic (⋃ i, c i) D) :
    curveClass o R A (⋃ i, c i) = curveClass o R A D := by
  obtain ⟨Φ, hΦ1, hΦ0, hΦD⟩ := h
  choose g hg hgp hgd hginj hgint hgr using hc
  -- the map of the surface at the time `u` is inverted by the inverse isotopy
  have hsymm : ∀ u y, (Φ.symm (u, (Φ (u, y)).2)).2 = y := by
    intro u y
    have h1 : (u, (Φ (u, y)).2) = Φ (u, y) := Prod.ext (hΦ1 (u, y)).symm rfl
    rw [h1, Φ.symm_apply_apply]
  have hBsm : ∀ u : ℝ, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : F => (Φ.symm (u, x)).2 := by
    intro u
    have h1 : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ fun x : F => ((u, x) : ℝ × F) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiff_snd.comp (Φ.symm.contMDiff.comp h1)
  have hCsm : ∀ u i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => (Φ (u, g i t)).2 := by
    intro u i
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ fun t => ((u, g i t) : ℝ × F) :=
      contMDiff_const.prodMk (hg i)
    exact contMDiff_snd.comp (Φ.contMDiff.comp h1)
  -- the family of curve systems
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun q : ℝ × ℝ => (Φ (q.1, g i q.2)).2 := by
    intro i
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        fun q : ℝ × ℝ => ((q.1, g i q.2) : ℝ × F) :=
      contDiff_fst.contMDiff.prodMk ((hg i).comp contDiff_snd.contMDiff)
    exact contMDiff_snd.comp (Φ.contMDiff.comp h1)
  have hγp : ∀ u i, Function.Periodic (fun t => (Φ (u, g i t)).2) 1 := by
    intro u i t
    show (Φ (u, g i (t + 1))).2 = (Φ (u, g i t)).2
    rw [hgp i t]
  have himm : ∀ u i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (Φ (u, g i t)).2) t ≠ 0 := by
    intro u i t h0
    have h1 : g i = (fun x => (Φ.symm (u, x)).2) ∘ fun t => (Φ (u, g i t)).2 := by
      funext t
      exact (hsymm u _).symm
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2)
        ((fun x => (Φ.symm (u, x)).2) ∘ fun t => (Φ (u, g i t)).2) t =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => (Φ.symm (u, x)).2) ((Φ (u, g i t)).2)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (Φ (u, g i t)).2) t) :=
      mfderiv_comp t ((hBsm u).mdifferentiable (by simp) _)
        ((hCsm u i).mdifferentiable (by simp) t)
    have h3 := hgd i t
    rw [h1, h2, h0] at h3
    have h4 : (1 : ℝ) = 0 := h3 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ))
      (by rw [ContinuousLinearMap.comp_zero]; rfl)
    exact one_ne_zero h4
  have hinj : ∀ u i j t t', (Φ (u, g i t)).2 = (Φ (u, g j t')).2 →
      i = j ∧ ∃ k : ℤ, t' = t + k := by
    intro u i j t t' e
    have h1 : g i t = g j t' := by
      rw [← hsymm u (g i t), ← hsymm u (g j t'), e]
    have hij : i = j := by
      by_contra hne
      have h2 : g i t ∈ c i := hgr i ▸ mem_range_self t
      have h3 : g i t ∈ c j := by
        rw [h1]
        exact hgr j ▸ mem_range_self t'
      exact Set.disjoint_left.1 (hd hne) h2 h3
    subst hij
    exact ⟨rfl, hginj i t t' h1⟩
  have hint : ∀ u i t, (𝓡∂ 2).IsInteriorPoint (Φ (u, g i t)).2 := by
    intro u i t
    have h2 : ((u, g i t) : ℝ × F) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 2)).interior (ℝ × F) := by
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hgint i t⟩
    have h3 : Φ (u, g i t) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 2)).interior (ℝ × F) := by
      rw [← Φ.preimage_interior (by simp)] at h2
      exact h2
    rw [ModelWithCorners.interior_prod] at h3
    exact h3.2
  -- the vertical framed links at the times `0` and `1`
  have hex : ∀ u : ℝ, ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = (⋃ i, range fun t => (Φ (u, g i t)).2) ×ˢ Icc (-1 : ℝ) 1 := by
    intro u
    obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc
      (γ := fun i t => (Φ (u, g i t)).2) (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ))
      (fun _ => by norm_num) (hCsm u) (hγp u) (himm u) (fun i t t' e => (hinj u i i t t' e).2)
      (fun i j hij ⟨t, t', e⟩ => (hij (hinj u i j t t' e).1).elim) (hint u)
    refine ⟨⟨bandSet β, k, β, hβ, rfl⟩, ?_⟩
    show bandSet β = _
    rw [← hset, iUnion_prod_const]
  obtain ⟨L, hL⟩ := hex 0
  obtain ⟨L', hL'⟩ := hex 1
  have hiso : L.BandIsotopic L' :=
    FramedLink.bandIsotopic_of_curve_family (γ := fun u i t => (Φ (u, g i t)).2)
      (a := -1) (b := 1) (by norm_num) hγ hγp (fun u _ => himm u)
      (fun u _ => hinj u) (fun u _ => hint u) hL hL'
  have h0 : (⋃ i, range fun t => (Φ (0, g i t)).2) = ⋃ i, c i := by
    refine iUnion_congr fun i => ?_
    rw [← hgr i]
    refine congrArg range (funext fun t => ?_)
    rw [hΦ0]
  have h1 : (⋃ i, range fun t => (Φ (1, g i t)).2) = D := by
    rw [← hΦD, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← hgr i, ← range_comp]
    rfl
  rw [h0] at hL
  rw [h1] at hL'
  have e : curveClass o R A (⋃ i, c i) = SkeinModule.mk (thickenedOrientation o) R A L :=
    curveClass_eq_mk_of_coe_eq o R A hL
  have e' : curveClass o R A D = SkeinModule.mk (thickenedOrientation o) R A L' :=
    curveClass_eq_mk_of_coe_eq o R A hL'
  rw [e, e']
  exact SkeinModule.mk_eq_of_isotopic _ R A hiso.isotopic

end Skein
