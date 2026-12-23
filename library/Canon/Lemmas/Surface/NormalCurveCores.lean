/-
The vertical framed link over a curve system, its cores, and free homotopy of closed curves.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.LoopHomotopicCircle
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.Homotopy.Invariance

/-!
# The framed link over a curve system and its cores

A curve system of a surface (`Surface.IsCurveSystem`) is swept upwards to a framed link of the
thickened surface, whose cores are the curves themselves at the height `0`.  Free homotopies of
closed curves of period `1` (`Surface.LoopHomotopic`) descend to homotopies of loops, so the
homotopy invariance of the skein class at `A = -1` can be read for curve systems: two curve
systems which are freely homotopic curve by curve have the same class at `A = -1`.

## Main statements

* `Surface.IsCurveSystem.exists_framedLink_hasCores`: the vertical framed link over a curve
  system and its cores.
* `Surface.IsCurveSystem.curveClass_eq_of_loopHomotopic`: curve systems which are freely
  homotopic curve by curve have the same class at `A = -1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Over a curve system stands the framed link of the thickened surface swept out by the
vertical segments of heights `-1` to `1`, and the curves at the height `0`, read on the circle,
are its cores. -/
theorem IsCurveSystem.exists_framedLink_hasCores [T2Space S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) :
    ∃ (L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (c : Fin n → C(Circle, S × ℝ)),
      (L : Set (S × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 ∧ L.HasCores c ∧
      ∀ i s, c i (Circle.exp (2 * Real.pi * s)) = (γ i s, 0) := by
  have hb : Skein.IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      fun i => Skein.verticalBand (γ i) (fun _ => (0 : ℝ)) 1 :=
    Skein.isBandFamily_verticalBand_const (m := fun _ => (0 : ℝ)) (r := fun _ => (1 : ℝ))
      (fun _ => one_pos) hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero
      (fun i t t' e => (hγ.eq_imp i i t t' e).2)
      (fun i j hij ⟨t, t', e⟩ => absurd (hγ.eq_imp i j t t' e).1 hij) hγ.isInteriorPoint
  have hset : Skein.bandSet (fun i => Skein.verticalBand (γ i) (fun _ => (0 : ℝ)) 1) =
      (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [Skein.bandSet_verticalBand_const_const γ 0 one_pos]
    norm_num
  refine ⟨⟨_, n, _, hb, rfl⟩, fun i => hb.coreLoop i, hset,
    Skein.FramedLink.hasCores_coreLoop hb rfl, fun i s => ?_⟩
  rw [Skein.IsBandFamily.coreLoop_exp, Skein.verticalBand_apply]
  simp

/-- **Free homotopy and the skein class at `A = -1`.**  Two curve systems with the same number
of curves which are freely homotopic curve by curve have the same class in the skein algebra of
the surface at `A = -1`, over every ring. -/
theorem IsCurveSystem.curveClass_eq_of_loopHomotopic [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] {n : ℕ}
    {γ γ' : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (hH : ∀ i, LoopHomotopic (γ i) (γ' i)) :
    Skein.curveClass o R (-1) (⋃ i, range (γ i)) =
      Skein.curveClass o R (-1) (⋃ i, range (γ' i)) := by
  obtain ⟨L, c, hL, hLc, hc⟩ := hγ.exists_framedLink_hasCores
  obtain ⟨L', c', hL', hLc', hc'⟩ := hγ'.exists_framedLink_hasCores
  rw [Skein.curveClass_eq_mk_of_coe_eq o R (-1) hL, Skein.curveClass_eq_mk_of_coe_eq o R (-1) hL']
  refine Skein.Homotopy.mk_eq_of_hasCores_of_homotopic (Skein.thickenedOrientation o) (by simp) R
    hLc hLc' fun i => ?_
  exact ((hH i).comp (f := fun x : S => (x, (0 : ℝ))) (by fun_prop)).homotopic (hc i) (hc' i)

end Surface
