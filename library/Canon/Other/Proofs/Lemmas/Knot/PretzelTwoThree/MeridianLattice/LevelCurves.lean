import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.LevelLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.PolarChart
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# The curves of level loops

A level loop of the straight coordinates is a lift of a simple closed curve on the torus less the
two sides. Loops with one image and loops joined by a move of the level give one skein.

## Main definitions

* `Canon.PretzelTwoThree.IsLevelLoop.curve`

## Main results

* `Canon.PretzelTwoThree.skein_eq_of_lift`
* `Canon.PretzelTwoThree.skein_curve_eq_of_levelMove`
* `Canon.PretzelTwoThree.skein_curve_eq_of_translate`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (angleMap planeManifoldOrientation)

lemma injective_mfderiv_levelPoint (x : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) levelPoint x) := by
  set Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (2 * π) • ContinuousLinearMap.id ℝ (ℝ × ℝ) with hΛ
  have e : levelPoint = angleMap 1 ∘ Λ := funext fun y => by
    simp [levelPoint, hΛ, Prod.smul_def]
  rw [e, mfderiv_comp x ((Skein.Torus.contMDiff_angleMap 1).mdifferentiableAt (by simp))
    Λ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, Λ.fderiv]
  exact (Skein.Torus.isOrientationPreserving_angleMap.injective_mfderiv _).comp
    fun v w h => smul_right_injective (ℝ × ℝ) two_pi_pos.ne' h

variable {b : ℝ → ℝ × ℝ}

/-- The curve on the level with a given lift. -/
def IsLevelLoop.curve (hb : IsLevelLoop b) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) levelTorus where
  toFun t := ⟨levelPoint (b t), levelPoint_mem_levelTorus.2 (hb.free t)⟩
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff levelTorus _).1
    (contMDiff_levelPoint.comp hb.smooth.contMDiff)
  periodic t := by
    obtain ⟨k, l, e⟩ := hb.periodic
    exact Subtype.ext (levelPoint_eq_iff.2 ⟨k, l, e t⟩)
  injective_mod s t e := hb.injective s t (levelPoint_eq_iff.1 (congrArg Subtype.val e))
  immersion t h := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun t => (⟨levelPoint (b t),
        levelPoint_mem_levelTorus.2 (hb.free t)⟩ : levelTorus) :=
      (ContMDiff.subtypeVal_comp_iff levelTorus _).1
        (contMDiff_levelPoint.comp hb.smooth.contMDiff)
    have hd := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)
      (I := (𝓡 1).prod (𝓡 1))).mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
      (g := (Subtype.val : levelTorus → Torus))
    have h' := DFunLike.congr_fun hd (1 : ℝ)
    rw [show (Subtype.val ∘ fun t => (⟨levelPoint (b t),
        levelPoint_mem_levelTorus.2 (hb.free t)⟩ : levelTorus)) = levelPoint ∘ b from rfl,
      mfderiv_comp t (contMDiff_levelPoint.mdifferentiableAt (by simp))
        (hb.smooth.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h'
    refine hb.moving t ?_
    rw [← fderiv_apply_one_eq_deriv]
    exact injective_mfderiv_levelPoint (b t)
      ((h'.trans ((congrArg _ h).trans
        (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) Subtype.val _).map_zero)).trans
          (map_zero _).symm)

@[simp] lemma IsLevelLoop.coe_curve (hb : IsLevelLoop b) (t : ℝ) :
    (hb.curve t : Torus) = levelPoint (b t) := rfl

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A curve with the points of a level loop has its skein. -/
theorem skein_eq_of_lift (hb : IsLevelLoop b)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) levelTorus)
    (h : range (fun t => (γ t : Torus)) = range fun t => levelPoint (b t)) :
    γ.skein levelOrientation R A = hb.curve.skein levelOrientation R A := by
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_)
  refine Subtype.val_injective.image_injective ?_
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp, ← range_comp]
  exact h

variable {b' : ℝ → ℝ × ℝ}

/-- Loops joined by a move of the level have one skein. -/
theorem skein_curve_eq_of_levelMove (h : LevelMove ∅ b b') (hb : IsLevelLoop b)
    (hb' : IsLevelLoop b') :
    hb.curve.skein levelOrientation R A = hb'.curve.skein levelOrientation R A := by
  obtain ⟨f, hf, hl, -, h0, h1⟩ := h
  have hs : ∀ s, IsLevelLoop fun t => f (smoothTransition s, t) := fun s =>
    hl _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hiso : (hs 0).curve.IsIsotopic (hs 1).curve := ⟨fun s => (hs s).curve,
    (ContMDiff.subtypeVal_comp_iff levelTorus _).1
      (show ContMDiff _ _ ∞ (levelPoint ∘ fun x : ℝ × ℝ => f (smoothTransition x.1, x.2)) from
        (contMDiff_levelPoint.comp (hf.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
          contDiff_snd)).contMDiff).comp (contMDiff_fst.prodMk_space contMDiff_snd)),
    rfl, rfl⟩
  rw [skein_eq_of_lift (hs 0) hb.curve (by simp [smoothTransition.zero, h0]),
    skein_eq_of_lift (hs 1) hb'.curve (by simp [smoothTransition.one, h1])]
  exact SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso.flatLift

/-- A loop and its translates by periods have one skein. -/
theorem skein_curve_eq_of_translate (hb : IsLevelLoop b) (hb' : IsLevelLoop b') (k l : ℤ)
    (h : ∀ t, b' t = b t + ((k : ℝ), (l : ℝ))) :
    hb.curve.skein levelOrientation R A = hb'.curve.skein levelOrientation R A :=
  skein_eq_of_lift hb' hb.curve (congrArg range (funext fun t => by
    rw [IsLevelLoop.coe_curve, h, levelPoint_eq_iff]
    exact ⟨-k, -l, Prod.ext (by simp) (by simp)⟩))

end Canon.PretzelTwoThree

end
