/-
The spin monodromy of a framed knot does not depend on the parametrisation of the knot.
-/
import Canon.Lemmas.Skein.SpinMonodromyUnbased

/-!
# The spin monodromy under reparametrisations of the knot

Let `ρ` be a smooth map of the line with positive derivative that commutes with the translation
by `1`.  The band `(t, u) ↦ b (ρ t, u)` is the band `b` with its knot reparametrised by `ρ`.  A
frame loop of the reparametrised band is homotopic to a frame loop of `b`: it is a frame loop of
`b` composed with the map of the circle induced by `ρ`, which is homotopic to the identity, with
its first vectors rescaled by the derivative of `ρ`.  So the two bands have the same monodromy
with respect to every spin structure.

## Main results

* `Skein.IsBandFrameLoop.homotopic_of_reparam`: frame loops of a band and of a reparametrised
  band are homotopic.
* `Skein.IsSpinMonodromy.reparam`: a reparametrised band with a frame loop has the monodromy of
  the band.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

open Manifold FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {σ : IsSpinMonodromy.SpinStructure (thickenedOrientation o)}
  {h : 3 = finrank ℝ (E × ℝ)} {b : ℝ × ℝ → F × ℝ}
  {φ φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o))} {s : ZMod 2}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Two tangent vectors of `F × ℝ` with equal base points and equal coordinates in the model
space are equal as points of the tangent bundle. -/
theorem tangentBundle_mk_eq {x y : F × ℝ} (hxy : x = y) {v w : E × ℝ} (hvw : v = w) :
    (⟨x, v⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) = ⟨y, w⟩ := by
  subst hxy
  subst hvw
  rfl

/-- A continuous function of period `1` on the line is a continuous function of the point
`exp (2πit)` of the circle. -/
theorem exists_circle_comp_exp_two_pi {d : ℝ → ℝ} (hd : Continuous d)
    (hper : ∀ t, d (t + 1) = d t) :
    ∃ D : C(Circle, ℝ), ∀ t : ℝ, D (Circle.exp (2 * Real.pi * t)) = d t := by
  have hpi := Real.pi_pos
  have hp : Function.Periodic (fun θ : ℝ => d (θ / (2 * Real.pi))) (2 * Real.pi) := fun θ => by
    change d ((θ + 2 * Real.pi) / (2 * Real.pi)) = d (θ / (2 * Real.pi))
    rw [add_div, div_self (by positivity), hper]
  have hc : Continuous (hp.lift : AddCircle (2 * Real.pi) → ℝ) :=
    continuous_quot_lift _ (hd.comp (continuous_id.div_const _))
  refine ⟨⟨hp.lift ∘ AddCircle.homeomorphCircle'.symm,
    hc.comp AddCircle.homeomorphCircle'.symm.continuous⟩, fun t => ?_⟩
  have e : Circle.exp (2 * Real.pi * t) =
      AddCircle.homeomorphCircle' ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) := rfl
  change hp.lift (AddCircle.homeomorphCircle'.symm (Circle.exp (2 * Real.pi * t))) = d t
  rw [e, Homeomorph.symm_apply_apply]
  change d (2 * Real.pi * t / (2 * Real.pi)) = d t
  rw [mul_div_cancel_left₀ _ (by positivity)]

/-- A frame loop of a band and a frame loop of the band reparametrised lengthwise by `ρ`, a
smooth map of the line with positive derivative that commutes with the translation by `1`, are
homotopic. -/
theorem IsBandFrameLoop.homotopic_of_reparam
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hper : ∀ x, ρ (x + 1) = ρ x + 1) (hder : ∀ x, 0 < deriv ρ x)
    (hφ : IsBandFrameLoop o h b φ)
    (hφ' : IsBandFrameLoop o h (fun p : ℝ × ℝ => b (ρ p.1, p.2)) φ') : φ.Homotopic φ' := by
  obtain ⟨D, hD⟩ := exists_circle_comp_exp_two_pi (d := fun t => ρ t - t)
    (hρ.continuous.sub continuous_id) (fun t => by rw [hper]; ring)
  let K : C(unitInterval × Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    φ.comp ⟨fun x => x.2 * Circle.exp (2 * Real.pi * (x.1 * D x.2)), by fun_prop⟩
  let ψ : C(Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    φ.comp ⟨fun z => z * Circle.exp (2 * Real.pi * D z), by fun_prop⟩
  have hhom : φ.Homotopic ψ := ⟨⟨K, fun z => by simp [K], fun z => by simp [K, ψ]⟩⟩
  have hψ : ∀ t : ℝ, ψ (Circle.exp (2 * Real.pi * t)) = φ (Circle.exp (2 * Real.pi * ρ t)) :=
    fun t => by
      change φ (Circle.exp (2 * Real.pi * t) *
        Circle.exp (2 * Real.pi * D (Circle.exp (2 * Real.pi * t)))) = _
      rw [hD, ← Circle.exp_add]
      congr 2
      ring
  have hf : ∀ t : ℝ, HasFDerivAt (fun q : ℝ × ℝ => (ρ q.1, q.2))
      ((deriv ρ t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (t, 0) := fun t =>
    (((hρ.differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt (t, (0 : ℝ))
      hasFDerivAt_fst)).prodMk hasFDerivAt_snd
  refine hhom.trans (homotopic_of_rescaled_frames (h := h) (fun z => ?_) (fun z => ?_))
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    refine ⟨deriv ρ t, hder t, ?_⟩
    rw [(hφ' t).1, hψ, mfderiv_band_comp (hb.1 0) (hf t)]
    have e2 : (OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * ρ t))) (Fin.cast h 0) :
        E × ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (ρ t, 0) (1, 0) :=
      congrArg (fun X : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) => (X.2 : E × ℝ)) (hφ (ρ t)).1
    have e4 : ((deriv ρ t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((1 : ℝ), (0 : ℝ)) = deriv ρ t • ((1 : ℝ), (0 : ℝ)) := by simp
    refine tangentBundle_mk_eq (hφ.proj_eq (ρ t)).symm ?_
    rw [e2]
    exact (congrArg _ e4).trans (map_smul _ _ _)
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    refine ⟨1, 0, one_pos, ?_⟩
    rw [(hφ' t).2, hψ, mfderiv_band_comp (hb.1 0) (hf t)]
    have e2 : (OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * ρ t))) (Fin.cast h 1) :
        E × ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (ρ t, 0) (0, 1) :=
      congrArg (fun X : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) => (X.2 : E × ℝ)) (hφ (ρ t)).2
    have e4 : ((deriv ρ t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp
    have e5 : ∀ V W : E × ℝ, V = (1 : ℝ) • V + (0 : ℝ) • W := fun V W => by
      rw [one_smul, zero_smul, add_zero]
    refine tangentBundle_mk_eq (hφ.proj_eq (ρ t)).symm ?_
    rw [e2]
    exact (congrArg _ e4).trans (e5 _ _)

/-- **The monodromy does not depend on the parametrisation of the knot.**  Let `ρ` be a smooth
map of the line with positive derivative that commutes with the translation by `1`.  If `s` is
the monodromy of the band `b` and the reparametrised band `(t, u) ↦ b (ρ t, u)` has a frame loop,
then `s` is the monodromy of the reparametrised band. -/
theorem IsSpinMonodromy.reparam {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hper : ∀ x, ρ (x + 1) = ρ x + 1) (hder : ∀ x, 0 < deriv ρ x)
    (hs : IsSpinMonodromy σ b s)
    (hφ' : IsBandFrameLoop o h (fun p : ℝ × ℝ => b (ρ p.1, p.2)) φ') :
    IsSpinMonodromy σ (fun p : ℝ × ℝ => b (ρ p.1, p.2)) s := by
  obtain ⟨hb, h', φ, hφ, hval⟩ := hs
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => b (ρ p.1, p.2)) :=
    hb.comp_lengthwise (ρ := fun _ => ρ) (fun _ => hρ) (fun _ => hper) (fun _ => hder)
  have hhom : φ.Homotopic φ' := IsBandFrameLoop.homotopic_of_reparam hb hρ hper hder hφ hφ'
  exact ⟨hb', h, φ', hφ', (σ.apply_eq_of_representsLoop (representsLoop_circleClass φ')
    ((representsLoop_circleClass φ).of_homotopic hhom)).trans hval⟩

end Skein
