/-
The height of a band is Poincaré dual to the core.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.PlanarWinding
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Links2.AttachingCircles.DualCircles
import Canon.Lemmas.Links2.AttachingCircles.Rank
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Surface.CurveIntersection.BandSign
import Canon.Lemmas.Surface.CurveIntersection.ClosedForm
import Canon.Lemmas.Surface.CurveIntersection.CurveDegree
import Canon.Lemmas.Surface.CurveIntersection.MissingPoint
import Canon.Lemmas.Surface.CurveIntersection.Straighten

/-!
# The Poincaré dual of an embedded circle

The height across a positive band of a closed surface is a map to the circle.  Its cocycle is
Poincaré dual to the class of the core.  For the cup product of a map to the circle with the height
is the degree of that map along the core: a map of degree zero can be changed so that it is constant
on the core, and then the two maps miss a point of the torus; a map of degree one can be changed to
the angle of the band.

## Main definitions

* `Surface.CurveIntersection.coordClass`: the class of a map to `ℝ / ℤ`.

## Main results

* `Surface.CurveIntersection.exists_curveClass_eq`: classes are represented by closed curves.
* `Surface.CurveIntersection.curveClass_eq_of_degree_eq`: the classes of curves, told by degrees.
* `Surface.CurveIntersection.isCapClass_curveClass`: the dual class.
-/

open Set AlgebraicTopology BordismPresentation.SignatureLayer Manifold HeegaardFloer FloerAnalysis
  FloerTheory.AbsoluteGrading Manifold.IsHomologyIntersectionForm Published2.Links.AttachingCircles
open StandardForms.Blanchfield (curveClass)
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real

noncomputable section

namespace Surface.CurveIntersection

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- The class of a map to `ℝ / ℤ`. -/
abbrev coordClass {X : Type} [TopologicalSpace X] (a : C(X, UnitAddCircle)) : Bruschlinsky.H1 X :=
  Bruschlinsky.cls ((⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
    C(UnitAddCircle, Circle)).comp a)

/-- Every class of maps to the circle contains one that is on the middle part of a band the multiple
of the angle by its degree along the core. -/
theorem exists_coordClass_eq_of_isBand [T2Space S] [CompactSpace S] (hG : IsBand G)
    {γ : C(Circle, S)} (hG0 : ∀ θ, G (θ, 0) = γ (Circle.exp θ)) (h : Bruschlinsky.H1 S) :
    ∃ a : C(S, UnitAddCircle), coordClass a = h ∧ ∀ θ y : ℝ, |y| < 1 / 2 →
      a (G (θ, y)) = ((Bruschlinsky.degree γ h * (θ / (2 * π)) : ℝ) : UnitAddCircle) := by
  obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective h
  obtain ⟨ℓ, hℓ⟩ := exists_eq_exp_of_isBand hG hG0 u
  let w : C(S, Circle) := ⟨fun x => Circle.exp (-ℓ x), by fun_prop⟩
  have hw : Bruschlinsky.cls w = 0 := Bruschlinsky.cls_eq_zero_iff.2 ⟨-ℓ, fun x => rfl⟩
  have huw : Bruschlinsky.cls (u * w) = Bruschlinsky.cls u := by
    rw [Bruschlinsky.cls_mul, hw, add_zero]
  refine ⟨circleCoord.comp (u * w), (congrArg Bruschlinsky.cls
    (ContinuousMap.ext fun x => ?_)).trans huw, fun θ y hy => ?_⟩
  · exact (AddCircle.homeomorphCircle_apply one_ne_zero (circleCoord ((u * w) x))).symm.trans
      ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).apply_symm_apply ((u * w) x))
  · rw [← circleCoord_exp, ContinuousMap.comp_apply, Bruschlinsky.degree_cls]
    refine congrArg _ ?_
    show u (G (θ, y)) * Circle.exp (-ℓ (G (θ, y))) = _
    rw [hℓ (θ, y) hy.le, ← Circle.exp_add, add_neg_cancel_right]
    congr 1
    field_simp

/-- Every class of degree one of a path-connected space is the class of a closed curve. -/
theorem exists_curveClass_eq {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    ∃ c : C(Circle, X), curveClass c = x := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv p₀ x
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_representsLoop_self p.toMul
  exact ⟨c, (Published2.Homology.curveClass_eq_loopClass hc).trans hp⟩

/-- Closed curves along which all maps of a closed surface to the circle have the same degree have
the same class. -/
theorem curveClass_eq_of_degree_eq {X : Type} [TopologicalSpace X] {g : ℕ} (hX : IsOfType X g 0 0)
    {c c' : C(Circle, X)} (h : ∀ u, Bruschlinsky.degree c u = Bruschlinsky.degree c' u) :
    curveClass c = curveClass c' := by
  have hsub {M : Type} [AddCommGroup M] [hM : Module ℤ M] (v : Fin 2 → M)
      (h : Fintype.linearCombination ℤ v ![1, -1] = 0) : v 0 = v 1 := by
    obtain rfl := Subsingleton.elim hM (AddCommGroup.toIntModule M)
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using h
  exact hsub (fun i => curveClass (![c, c'] i))
    ((linearCombination_curveClass_eq_zero_iff hX _ _).2 fun u => by
      simpa [Fin.sum_univ_two, ← Bruschlinsky.degree_cls, ← sub_eq_add_neg, sub_eq_zero] using
        h (Bruschlinsky.cls u))

variable [RiemannSurface S] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

include ho in
/-- **The Poincaré dual of a circle.**  On a closed surface the cap class of the height of a
positive band is the class of the core. -/
theorem isCapClass_curveClass {g : ℕ} (hS : IsOfType S g 0 0) {μ : singularChain S 2}
    (hμ : IsFundamentalCycle o μ) (hμ0 : singularChainBoundary S 2 μ = 0)
    {γ : Circle → S} (hγ : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (hG : IsBand G)
    (hG0 : ∀ θ, G (θ, 0) = γ (Circle.exp θ))
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)))
    {q : C(S, UnitAddCircle)}
    (hq : ∀ θ y : ℝ, |y| < 1 / 2 → q (G (θ, y)) = ((y + 1 / 2 : ℝ) : UnitAddCircle))
    (hq' : ∀ x, q x = ((1 / 2 : ℝ) : UnitAddCircle) → ∃ θ, x = G (θ, 0)) :
    IsCapClass μ (circleCocycle q).1 (curveClass (circleMap hγ)) := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  obtain ⟨B, hB⟩ := exists_cupForm hμ0
  -- the cap class is the class of a closed curve `c`
  obtain ⟨x, hx⟩ := exists_isCapClass (I := 𝓘(ℝ, ℂ)) (p := 1) (q := 1) (μ := μ)
    (mem_relativeCocycles_boundary (circleCocycle q).2) (hμ0 ▸ Submodule.zero_mem _)
  obtain ⟨c, rfl⟩ := exists_curveClass_eq x
  have hc (a : C(S, UnitAddCircle)) :
      B (circleClass a) (circleClass q) = Bruschlinsky.degree c (coordClass a) := by
    rw [cupForm_circleClass hB, Bruschlinsky.degree_cls, ← singularCocycleEval_circleCocycle]
    exact congrArg Int.cast (hx.eq_singularCocycleEval _)
  have hzero (h) (hh : Bruschlinsky.degree (circleMap hγ) h = 0) : Bruschlinsky.degree c h = 0 := by
    obtain ⟨a, rfl, ha⟩ := exists_coordClass_eq_of_isBand (γ := circleMap hγ) hG hG0 h
    have h0 := cupValue_eq_zero hμ0 hB a q ((1 / 2 : ℝ) : UnitAddCircle)
      ((1 / 2 : ℝ) : UnitAddCircle) fun x hx => by
        obtain ⟨θ, rfl⟩ := hq' x hx
        rw [ha θ 0 (by simp), hh, Int.cast_zero, zero_mul, AddCircle.coe_zero, ne_comm, ne_eq,
          AddCircle.coe_eq_zero_iff]
        rintro ⟨m, hm⟩
        have : (2 * m : ℤ) = 1 := by
          have : (2 * m : ℝ) = 1 := by rw [zsmul_one] at hm; linarith
          exact_mod_cast this
        omega
    exact_mod_cast (hc a).symm.trans h0
  have hone (h) (hh : Bruschlinsky.degree (circleMap hγ) h = 1) : Bruschlinsky.degree c h = 1 := by
    obtain ⟨a, rfl, ha⟩ := exists_coordClass_eq_of_isBand (γ := circleMap hγ) hG hG0 h
    have h1 := cupValue_eq_one_of_isBand ho hG hpos hμ hμ0 hB one_half_pos
      (fun θ y hy => by rw [ha θ y hy, hh, Int.cast_one, one_mul]) hq hq'
    exact_mod_cast (hc a).symm.trans h1
  suffices key : ∀ h, Bruschlinsky.degree c h = Bruschlinsky.degree (circleMap hγ) h by
    rwa [← curveClass_eq_of_degree_eq hS key]
  by_cases hsep : IsConnected (⋃ _ : Fin 1, range (circleMap hγ))ᶜ
  · -- some map has degree one along the core
    obtain ⟨u, hu⟩ := exists_degree_eq_ite (γ := fun _ : Fin 1 => γ) (fun _ => hγ)
      Subsingleton.pairwise hsep.isPreconnected
    have h1 : Bruschlinsky.degree (circleMap hγ) (Bruschlinsky.cls (u 0)) = 1 :=
      (Bruschlinsky.degree_cls _ _).trans (hu 0 0)
    intro h
    have h2 := hzero (h - Bruschlinsky.degree (circleMap hγ) h • Bruschlinsky.cls (u 0)) (by
      rw [map_sub, map_zsmul, h1, smul_eq_mul, mul_one, sub_self])
    rwa [map_sub, map_zsmul, hone _ h1, smul_eq_mul, mul_one, sub_eq_zero] at h2
  · -- the core separates, and all maps have degree zero along it
    obtain ⟨m, hm, i, hi⟩ := Fintype.not_linearIndependent_iff.1
      (mt (linearIndependent_curveClass_iff hS (c := fun _ : Fin 1 => circleMap hγ) (fun _ => hγ)
        Subsingleton.pairwise).1 hsep)
    have h0 (h) : Bruschlinsky.degree (circleMap hγ) h = 0 := by
      obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective h
      have h1 := (linearCombination_curveClass_eq_zero_iff hS (fun _ : Fin 1 => circleMap hγ) m).1
        ((Fintype.linearCombination_apply ..).trans hm) u
      rw [Fin.sum_univ_one, ← Bruschlinsky.degree_cls] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Subsingleton.elim i 0 ▸ hi)
    exact fun h => (hzero h (h0 h)).trans (h0 h).symm

end Surface.CurveIntersection

end
