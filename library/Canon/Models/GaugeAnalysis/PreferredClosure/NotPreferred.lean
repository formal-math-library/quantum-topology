/-
A closure of the exterior of the great circle that is not the preferred one.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Models.GaugeAnalysis.PreferredClosure.TwistedClosure

/-!
# A closure that is not preferred

In the twisted closure of the exterior of the great circle the top edge of a meridional annulus
keeps the width constant in the surface, while the bottom edge winds twice along it.  So the two
edges are not homotopic in the surface, though the closure has genus one and an annulus as
auxiliary surface.

## Main results

* `GaugeAnalysis.PreferredClosure.twisted`: the data of the great circle on the twisted closure.
* `GaugeAnalysis.PreferredClosure.not_isPreferredClosure_twisted`: they are not preferred.
* `GaugeAnalysis.PreferredClosure.exists_not_isPreferredClosure`: so genus one and an annulus do not
  make a closure preferred.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

noncomputable section

namespace GaugeAnalysis.PreferredClosure

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The great circle with the reglued closure. -/
def twisted : KnotClosure Knot.SphereTube.greatCircle where
  M := Sutured.SolidTorus
  orientationM := _
  sutures := SolidTorus.sutures
  inclusion := SolidTorus.val
  isKnotExterior := KnotExteriorSanity.isKnotExterior_solidTorus
  Y := Twisted
  orientation := _
  closure := twistedClosure
  genus_pos := genus_twistedClosure.symm ▸ one_pos
  hasNonseparatingCurve := hasNonseparatingCurve_twistedClosure
  seifertSurface := KnotExteriorSanity.hemisphere
  cappedDual := twistedLongitude
  isSeifertCapping := isSeifertCapping_twistedLongitude

/-- The constant loop and a loop of non-zero degree are not homotopic in the circle. -/
theorem not_homotopic_pow (w w' : Circle) {n : ℤ} (hn : n ≠ 0)
    (F : C(unitInterval × Circle, Circle))
    (h0 : ∀ z, F (0, z) = w) : ¬ ∀ z, F (1, z) = w' * z ^ n := by
  intro h1
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective w
  obtain ⟨θ', hθ'⟩ := Circle.exp_surjective w'
  have hcov := Circle.isCoveringMap_exp
  let L := hcov.liftHomotopy F (.const Circle θ) fun z => (h0 z).trans hθ.symm
  have hL : ∀ p, Circle.exp (L p) = F p :=
    congr_fun (hcov.liftHomotopy_lifts F (.const Circle θ) _)
  let f : ℝ → ℝ := fun x => L (1, Circle.exp x) - θ' - n * x
  have hexp : ∀ x, Circle.exp (f x) = 1 := fun x => by
    simp [f, Circle.exp_sub, hL, h1, hθ', Circle.exp_intCast_mul]
  have hc := hcov.const_of_comp (show Continuous f by fun_prop)
    (fun x y => by rw [hexp, hexp]) (2 * Real.pi) 0
  simp [f, Circle.exp_two_pi, Real.pi_ne_zero, hn] at hc

/-- The twisted closure is not the preferred one. -/
theorem not_isPreferredClosure_twisted : ¬ IsPreferredClosure twisted := by
  rintro ⟨-, hall, -⟩
  obtain ⟨H, hH, h0, h1⟩ := hall (0 : Fin 2)
  let B : C(unitInterval × Circle, Circle) :=
    ⟨fun p => (co (surfaceHomeomorph.symm ⟨H p, hH ⟨p, rfl⟩⟩).1).2.1,
      (continuous_fst.comp (continuous_snd.comp (contMDiff_co.continuous.comp
        (continuous_subtype_val.comp (surfaceHomeomorph.symm.continuous.comp
          (Continuous.subtype_mk H.continuous _))))))⟩
  have val : ∀ p (x : Torus) (hx : x ∈ straight.surface), H p = surfaceMap x →
      B p = (co x).2.1 := fun p x hx e => by
    have : surfaceHomeomorph.symm ⟨H p, hH ⟨p, rfl⟩⟩ = ⟨x, hx⟩ :=
      surfaceHomeomorph.symm_apply_eq.2 (Subtype.ext e)
    exact congrArg (fun q : ↥straight.surface => (co q.1).2.1) this
  refine not_homotopic_pow (Circle.exp (Real.pi / 2 * SolidTorus.side 0))
    (Circle.exp (Real.pi / 2 * SolidTorus.side 0)) (n := -2) (by norm_num) B (fun z => ?_)
    fun z => ?_
  · have ht : (SolidTorus.sutures.collar (0 : Fin 2) (z, 1)) ∈ SolidTorus.sutures.rPlus :=
      (SolidTorus.sutures.mem_rPlus_iff _ _).2 le_rfl
    rw [val (0, z) _ (Or.inl ⟨_, ht, rfl⟩) ((h0 z).trans (inclM_of_top ht)), co_inclM]
    exact congrArg (fun w => Circle.exp (Real.pi / 2 * w))
      (SolidTorus.coords_collar 0 z (t := 1) (by norm_num)).2
  · have ht : (SolidTorus.sutures.collar (0 : Fin 2) (z, -1)) ∈ SolidTorus.sutures.rMinus :=
      (SolidTorus.sutures.mem_rMinus_iff _ _).2 le_rfl
    have hs : twist (straight.inclM (SolidTorus.sutures.collar (0 : Fin 2) (z, -1))) ∈
        straight.surface := by
      rw [← image_twist_surface]
      refine mem_image_of_mem _ ?_
      rw [SuturedManifold.Closure.surface, straight.top_eq_bottom]
      exact Or.inl ⟨_, ht, rfl⟩
    rw [val (1, z) _ hs ((h1 z).trans (inclM_of_bottom ht)), co_twist, co_inclM]
    show Circle.exp (Real.pi / 2 * SolidTorus.width (SolidTorus.collar 0 (z, -1))) *
      SolidTorus.longitude (SolidTorus.collar 0 (z, -1)) *
      SolidTorus.longitude (SolidTorus.collar 0 (z, -1)) = _
    rw [(SolidTorus.coords_collar 0 z (t := -1) (by norm_num)).2, SolidTorus.longitude_collar]
    simp [SolidTorus.turn, zpow_neg, zpow_ofNat, pow_two, mul_assoc]

/-- Some closure of genus one with an annulus as auxiliary surface is not preferred. -/
theorem exists_not_isPreferredClosure :
    ∃ G : KnotClosure Knot.SphereTube.greatCircle,
      G.closure.genusT = 0 ∧ G.closure.genus = 1 ∧ ¬ IsPreferredClosure G :=
  ⟨twisted, rfl, genus_twistedClosure, not_isPreferredClosure_twisted⟩

end GaugeAnalysis.PreferredClosure

end
