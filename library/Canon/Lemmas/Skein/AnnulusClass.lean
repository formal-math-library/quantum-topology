/-
Two curves which cobound a smooth annulus have the same class in the skein algebra.
-/
import Canon.Skein.CurveClass
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Curves cobounding a smooth annulus have the same class

A smooth annulus in a surface is a smooth family of simple closed curves joining its two boundary
circles, so the vertical framed links over the two circles are isotopic and the circles have the
same class in the skein algebra of the surface.

## Main results

* `Skein.curveClass_range_eq_of_annulus`: the two ends of a smooth annulus, given by its
  parametrisation, have the same class.
* `Skein.curveClass_eq_of_coboundSmoothAnnulus`: two curves which cobound a smooth annulus have
  the same class.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a level curve `s ↦ f (s, u)` of a differentiable map `f` of the plane is
the differential of `f` applied to the horizontal vector. -/
theorem mfderiv_level_apply {f : ℝ × ℝ → F} {s u : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, u)) (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun r : ℝ => f (r, u)) s v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, u) (v, 0) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (r, u)) s
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const u s)).hasMFDerivAt
  have h2 := (hf.hasMFDerivAt.comp s h1).mfderiv
  have h3 : (f ∘ fun r : ℝ => (r, u)) = fun r : ℝ => f (r, u) := rfl
  rw [h3] at h2
  rw [h2]
  rfl

/-- **Curves cobounding an annulus have the same class.**  Let `f` be a smooth map of the plane
into the surface `F`, of period `1` in the first variable, which on the closed strip of heights
between `0` and `1` has injective differentials and takes the same value at two points only if
they have the same height and their first coordinates differ by an integer.  Then the level of
height `0` and the level of height `1` have the same class in the skein algebra of `F`. -/
theorem curveClass_range_eq_of_annulus [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*)
    [CommRing R] (A : Rˣ) {f : ℝ × ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f)
    (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (himm : ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, t)))
    (hinj : ∀ s t s' t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → f (s, t) = f (s', t') →
      t = t' ∧ ∃ k : ℤ, s' = s + k) :
    curveClass o R A (range fun s => f (s, 0)) = curveClass o R A (range fun s => f (s, 1)) := by
  have hd : ∀ p : ℝ × ℝ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p := fun p =>
    hf.mdifferentiableAt (by simp)
  have hsm : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => f (s, u) := fun u =>
    hf.comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, u))
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun r : ℝ => f (r, u)) s ≠ 0 := by
    intro u hu s h0
    have h1 := mfderiv_level_apply (hd (s, u)) 1
    rw [h0] at h1
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, u) ((1 : ℝ), (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, u) 0 := by
      rw [map_zero]
      exact h1.symm
    have h3 := himm s u hu h2
    exact one_ne_zero (congrArg Prod.fst h3)
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, (𝓡∂ 2).IsInteriorPoint (f (s, u)) := fun u hu s =>
    Surface.isInteriorPoint_of_injective_mfderiv hf (himm s u hu)
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → F × ℝ),
      IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) β ∧
        (range fun s => f (s, u)) ×ˢ Icc (-1 : ℝ) 1 = bandSet β := by
    intro u hu
    obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc (I := 𝓡∂ 2)
      (γ := fun (_ : Fin 1) (s : ℝ) => f (s, u)) (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ))
      (fun _ => by norm_num) (fun _ => hsm u) (fun _ s => hper s u) (fun _ s => hne u hu s)
      (fun _ s s' h => (hinj s u s' u hu hu h).2)
      (fun i j hij _ => absurd (Subsingleton.elim i j) hij) (fun _ s => hint u hu s)
    refine ⟨k, β, hβ, ?_⟩
    rw [← hset]
    exact (iUnion_const _).symm
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [curveClass_of_exists_bands o R A (hex 0 h01), curveClass_of_exists_bands o R A (hex 1 h11)]
  refine SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.bandIsotopic_of_curve_family (n := 1)
    (γ := fun (u : ℝ) (_ : Fin 1) (s : ℝ) => f (s, u)) (a := -1) (b := 1) (by norm_num)
    (fun _ => ?_) (fun u _ s => hper s u) (fun u hu _ s => hne u hu s)
    (fun u hu i j s s' h => ⟨Subsingleton.elim i j, (hinj s u s' u hu hu h).2⟩)
    (fun u hu _ s => hint u hu s) ?_ ?_).isotopic
  · exact hf.comp (contMDiff_iff_contDiff.2 (contDiff_snd.prodMk contDiff_fst) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.2, q.1))
  · rw [FramedLink.coe_ofSet (hex 0 h01), iUnion_const]
  · rw [FramedLink.coe_ofSet (hex 1 h11), iUnion_const]

/-- Two curves which cobound a smooth annulus have the same class in the skein algebra. -/
theorem curveClass_eq_of_coboundSmoothAnnulus [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) {S S' : Set F} (h : Surface.CoboundSmoothAnnulus S S') :
    curveClass o R A S = curveClass o R A S' := by
  obtain ⟨f, hf, hper, himm, hinj, rfl, rfl⟩ := h
  exact curveClass_range_eq_of_annulus o R A hf hper himm
    fun s t s' t' ht ht' e => hinj s s' t ht t' ht' e

end Skein
