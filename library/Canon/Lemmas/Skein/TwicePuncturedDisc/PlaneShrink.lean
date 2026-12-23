/-
Self-maps of the thickened twice-punctured disc given by a map of the plane and a change of heights.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.Height
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Skein.TwicePuncturedDisc.Loops
import Canon.Skein.TwicePuncturedDisc.Orientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps of the thickened twice-punctured disc from maps of the plane

A smooth map `g` of the plane which maps the interior of the twice-punctured disc into itself,
together with a smooth change of heights `w`, gives the self-map `(x, t) ↦ (g x, w t)` of the
thickened disc.  This file records when such a map is smooth, injective and
orientation-preserving, in terms of `g` and `w` alone, and that a smooth family of such maps
induces one and the same homomorphism of the skein module.

## Main definitions and results

* `Skein.TwicePuncturedDisc.ofPlaneMap g w`: the map `(x, t) ↦ (g x, w t)`.
* `Skein.TwicePuncturedDisc.contMDiff_ofPlaneMap`, `injective_ofPlaneMap`, `preserves_ofPlaneMap`:
  smoothness, injectivity, and orientation from a positive Jacobian determinant of `g` and a
  positive derivative of `w`.
* `Skein.TwicePuncturedDisc.map_ofPlaneMap_eq_of_family`: isotopy invariance.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {w : ℝ → ℝ}

/-- The self-map `(x, t) ↦ (g x, w t)` of the thickened twice-punctured disc given by a map `g`
of the plane and a change of heights `w`.  It is meant for maps `g` that send the interior of
the disc into itself; a point whose image under `g` leaves the interior is sent over the centre
of the disc. -/
def ofPlaneMap (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (w : ℝ → ℝ) :
    Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Prod.map (fun x => toDisc (g (x : EuclideanSpace ℝ (Fin 2)))) w

/-- The point of the plane under the image of a point. -/
theorem coe_ofPlaneMap_fst (hmem : ∀ p ∈ Opens.interior twicePuncturedDisc,
    g p ∈ Opens.interior twicePuncturedDisc) (w : ℝ → ℝ)
    (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((ofPlaneMap g w q).1 : EuclideanSpace ℝ (Fin 2)) = g q.1 :=
  coe_toDisc (hmem _ q.1.2)

/-- The height of the image of a point. -/
theorem ofPlaneMap_snd (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (w : ℝ → ℝ)
    (q : Opens.interior twicePuncturedDisc × ℝ) : (ofPlaneMap g w q).2 = w q.2 :=
  rfl

/-- A smooth map of the plane which maps the interior of the disc into itself restricts to a
smooth self-map of the interior. -/
theorem contMDiff_toDisc_comp (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ p ∈ Opens.interior twicePuncturedDisc, g p ∈ Opens.interior twicePuncturedDisc) :
    ContMDiff (𝓡 2) (𝓡 2) ∞
      fun x : Opens.interior twicePuncturedDisc => toDisc (g (x : EuclideanSpace ℝ (Fin 2))) := by
  refine (ContMDiff.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _).1 ?_
  have e : (Subtype.val ∘ fun x : Opens.interior twicePuncturedDisc =>
      toDisc (g (x : EuclideanSpace ℝ (Fin 2)))) = g ∘ Subtype.val :=
    funext fun x => coe_toDisc (hmem _ x.2)
  rw [e]
  exact hg.contMDiff.comp contMDiff_subtype_val

/-- The map `(x, t) ↦ (g x, w t)` is smooth when `g` and `w` are. -/
theorem contMDiff_ofPlaneMap (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ p ∈ Opens.interior twicePuncturedDisc, g p ∈ Opens.interior twicePuncturedDisc)
    (hw : ContDiff ℝ ∞ w) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (ofPlaneMap g w) :=
  (contMDiff_toDisc_comp hg hmem).prodMap hw.contMDiff

/-- The map `(x, t) ↦ (g x, w t)` is injective when `g` is injective on the interior of the disc
and `w` is injective. -/
theorem injective_ofPlaneMap
    (hmem : ∀ p ∈ Opens.interior twicePuncturedDisc, g p ∈ Opens.interior twicePuncturedDisc)
    (hinj : InjOn g (Opens.interior twicePuncturedDisc : Set (EuclideanSpace ℝ (Fin 2))))
    (hw : Injective w) : Injective (ofPlaneMap g w) := by
  refine Injective.prodMap (fun x y h => ?_) hw
  have h' : g x = g y := by
    rw [← coe_toDisc (hmem _ x.2), ← coe_toDisc (hmem _ y.2)]
    exact congrArg Subtype.val h
  exact Subtype.ext (hinj x.2 y.2 h')

/-- A smooth map of the plane which maps the interior of the disc into itself and has positive
Jacobian determinant there preserves the orientation of the interior. -/
theorem preserves_toDisc_comp (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ p ∈ Opens.interior twicePuncturedDisc, g p ∈ Opens.interior twicePuncturedDisc)
    (hdet : ∀ p ∈ Opens.interior twicePuncturedDisc, 0 < (fderiv ℝ g p).det) :
    orientation.Preserves orientation
      fun x : Opens.interior twicePuncturedDisc => toDisc (g (x : EuclideanSpace ℝ (Fin 2))) := by
  intro x
  have hval : ∀ y : Opens.interior twicePuncturedDisc,
      MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : Opens.interior twicePuncturedDisc → _) y :=
    fun y => (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have h1 : orientation.PreservesAt (Manifold.Orientation.euclidean 2) (g ∘ Subtype.val) x :=
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet _ x.2))
      (Manifold.Orientation.restrictOpens_preserves _ _ x)
      (hg.contMDiff.mdifferentiableAt (by simp)) (hval x)
  have e : (Subtype.val ∘ fun x : Opens.interior twicePuncturedDisc =>
      toDisc (g (x : EuclideanSpace ℝ (Fin 2)))) = g ∘ Subtype.val :=
    funext fun x => coe_toDisc (hmem _ x.2)
  rw [← e] at h1
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.restrictOpens_preserves _ _ _) h1 (hval _)
    ((contMDiff_toDisc_comp hg hmem).mdifferentiableAt (by simp))

/-- The map `(x, t) ↦ (g x, w t)` preserves the orientation of the thickened disc when `g` has
positive Jacobian determinant on the interior of the disc and `w` has positive derivative. -/
theorem preserves_ofPlaneMap (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ p ∈ Opens.interior twicePuncturedDisc, g p ∈ Opens.interior twicePuncturedDisc)
    (hdet : ∀ p ∈ Opens.interior twicePuncturedDisc, 0 < (fderiv ℝ g p).det)
    (hw : ContDiff ℝ ∞ w) (hw' : ∀ t, 0 < deriv w t) :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      (ofPlaneMap g w) := by
  have hψ := contMDiff_toDisc_comp hg hmem
  have e : ofPlaneMap g w =
      Prod.map (fun x : Opens.interior twicePuncturedDisc =>
        toDisc (g (x : EuclideanSpace ℝ (Fin 2)))) (id : ℝ → ℝ) ∘
      Prod.map (id : Opens.interior twicePuncturedDisc → _) w := rfl
  intro p
  rw [e]
  exact Manifold.Orientation.PreservesAt.comp
    (preserves_prodMap_id_of_contMDiff hψ (preserves_toDisc_comp hg hmem hdet) _)
    (thickenedOrientation_preserves_prodMap_id orientation (hw.differentiable (by simp)) hw' p)
    ((contMDiff_prodMap_id hψ).mdifferentiableAt (by simp))
    ((Height.contMDiff_prodMap_id hw).mdifferentiableAt (by simp))

/-- **Isotopy invariance for maps given in the plane.**  Let `G (u, ·)` be maps of the plane and
`W (u, ·)` changes of heights, smooth in `u` and the point together.  Suppose that for every `u`
in `[0, 1]` the map `G (u, ·)` sends the interior of the twice-punctured disc into itself, is
injective there and has positive Jacobian determinant there, and `W (u, ·)` has positive
derivative.  Then the maps `(x, t) ↦ (G (0, x), W (0, t))` and `(x, t) ↦ (G (1, x), W (1, t))` of
the thickened disc induce the same homomorphism of the skein module.  Nothing is asked of the
family for `u` outside `[0, 1]`. -/
theorem map_ofPlaneMap_eq_of_family {R : Type*} [CommRing R] (A : Rˣ)
    {G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {W : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hW : ContDiff ℝ ∞ W)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Opens.interior twicePuncturedDisc,
      G (u, p) ∈ Opens.interior twicePuncturedDisc)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1,
      InjOn (fun p => G (u, p)) (Opens.interior twicePuncturedDisc : Set _))
    (hdet : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Opens.interior twicePuncturedDisc,
      0 < (fderiv ℝ (fun p => G (u, p)) p).det)
    (hW' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < deriv (fun t => W (u, t)) t) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (ofPlaneMap (fun p => G (0, p)) fun t => W (0, t)) =
      SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (ofPlaneMap (fun p => G (1, p)) fun t => W (1, t)) := by
  have hχ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hGu : ∀ u : ℝ, ContDiff ℝ ∞ fun p => G (u, p) := fun u =>
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hWu : ∀ u : ℝ, ContDiff ℝ ∞ fun t => W (u, t) := fun u =>
    hW.comp (contDiff_const.prodMk contDiff_id)
  have key := SkeinModule.map_eq_of_family (R := R) (A := A)
    (o := thickenedOrientation orientation) (o' := thickenedOrientation orientation)
    (G := fun u => ofPlaneMap (fun p => G (Real.smoothTransition u, p))
      fun t => W (Real.smoothTransition u, t)) ?_
    (fun u _ => injective_ofPlaneMap (hmem _ (hχ u)) (hinj _ (hχ u))
      (strictMono_of_deriv_pos (hW' _ (hχ u))).injective)
    (fun u _ => preserves_ofPlaneMap (hGu _) (hmem _ (hχ u)) (hdet _ (hχ u)) (hWu _)
      (hW' _ (hχ u)))
  · simpa only [Real.smoothTransition.zero, Real.smoothTransition.one] using key
  · refine ContMDiff.prodMk ?_ ?_
    · refine (ContMDiff.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _).1 ?_
      have e : (Subtype.val ∘ fun q : ℝ × Opens.interior twicePuncturedDisc × ℝ =>
          toDisc (G (Real.smoothTransition q.1, (q.2.1 : EuclideanSpace ℝ (Fin 2))))) =
          fun q : ℝ × Opens.interior twicePuncturedDisc × ℝ =>
            G (Real.smoothTransition q.1, (q.2.1 : EuclideanSpace ℝ (Fin 2))) :=
        funext fun q => coe_toDisc (hmem _ (hχ q.1) _ q.2.1.2)
      rw [e]
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × Opens.interior twicePuncturedDisc × ℝ => Real.smoothTransition q.1 :=
        (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 2) ∞
          fun q : ℝ × Opens.interior twicePuncturedDisc × ℝ =>
            (q.2.1 : EuclideanSpace ℝ (Fin 2)) :=
        contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_snd)
      exact hG.contMDiff.comp (h1.prodMk_space h2)
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × Opens.interior twicePuncturedDisc × ℝ => Real.smoothTransition q.1 :=
        (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × Opens.interior twicePuncturedDisc × ℝ => q.2.2 :=
        contMDiff_snd.comp contMDiff_snd
      exact hW.contMDiff.comp (h1.prodMk_space h2)

end Skein.TwicePuncturedDisc
