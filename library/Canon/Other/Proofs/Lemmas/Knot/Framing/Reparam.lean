import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking

/-!
# Changing the parameters of a framed link

Changing the parameters of the components, with their directions, and stretching the framings by
positive factors gives an isotopic framed link. Some change of parameter maps the first quarter of
the circle linearly onto a prescribed short interval.

## Main results

* `Canon.SpatialFramedLink.isIsotopicVia_reparameterised`
* `Canon.CircleReparam.exists_quarter`
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- Some direction-preserving change of parameter of the circle maps `[0, 1/4]` linearly onto the
interval of radius `2κ` about `s`. -/
theorem CircleReparam.exists_quarter (s : ℝ) {κ : ℝ} (hκ : 0 < κ) (hκ' : 16 * κ ≤ 1) :
    ∃ h : CircleReparam, ∀ t ∈ Icc (0 : ℝ) (1 / 4), h.toFun t = s + (16 * κ * t - 2 * κ) := by
  set g : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 3 / 4) - t with hg
  have hsm : ContDiff ℝ ∞ g :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
      contDiff_id
  have hjoin : ∀ᶠ t in 𝓝 (0 : ℝ), g (t + 1) = g t := by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 8) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 8 by norm_num)] with t ⟨h1, h2⟩
    simp only [hg, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * t - 3 / 4 ≤ 0),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * (t + 1) - 3 / 4)]
    ring
  set p := periodicContinuation one_pos g
  set f : ℝ → ℝ := fun t => s + (t - 2 * κ + (1 - 16 * κ) * p t)
  have hp : ContDiff ℝ ∞ p := contDiff_periodicContinuation one_pos hsm hjoin
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).add (contDiff_const.mul hp))
  have hone : ∀ t, f (t + 1) = f t + 1 := fun t => by
    simp only [f, p, periodicContinuation_periodic one_pos g t]
    ring
  refine ⟨⟨f, hf, fun t => ?_, hone⟩, fun t ht => ?_⟩
  · have hd : HasDerivAt f (1 + (1 - 16 * κ) * deriv p t) t :=
      (((hasDerivAt_id' t).sub_const (2 * κ)).fun_add
        ((hp.differentiable (by simp) t).hasDerivAt.const_mul (1 - 16 * κ))).const_add s
    have hge : -1 ≤ deriv p t := by
      have hper : Function.Periodic (deriv p) 1 := fun u => by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f u) (funext (periodicContinuation_periodic one_pos g))
      obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ one_pos t
      rw [e, (periodicContinuation_eventuallyEq one_pos hjoin hu).deriv_eq]
      have h2 : HasDerivAt g (deriv Real.smoothTransition (2 * u - 3 / 4) * 2 - 1) u :=
        HasDerivAt.fun_sub (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
          _).hasDerivAt.comp u (by simpa using ((hasDerivAt_id' u).const_mul 2).sub_const (3 / 4)))
          (hasDerivAt_id' u)
      rw [h2.deriv]
      have : 0 ≤ deriv Real.smoothTransition (2 * u - 3 / 4) :=
        Real.smoothTransition.monotone.deriv_nonneg
      linarith
    rw [hd.deriv]
    nlinarith
  · have hpt : p t = -t := by
      rw [show p t = g t from periodicContinuation_eq one_pos g ⟨ht.1, by linarith [ht.2]⟩]
      simp only [hg, Real.smoothTransition.zero_of_nonpos (by linarith [ht.2] : 2 * t - 3 / 4 ≤ 0),
        zero_sub]
    simp only [f, hpt]
    ring

namespace SpatialFramedLink

variable (L : SpatialFramedLink) (h : Fin L.numComponents → CircleReparam)
  (c : Fin L.numComponents → ℝ) (hc : ∀ k, 0 < c k)

/-- The link with new parameters on its components and stretched framings. -/
def reparameterised : SpatialFramedLink where
  numComponents := L.numComponents
  curve k t := L.curve k ((h k).toFun t)
  smooth k := (L.smooth k).comp (h k).smooth
  periodic k t := by simp only [(h k).map_add_one, L.periodic k _]
  deriv_ne_zero k t e := by
    have hd : HasDerivAt (fun t => L.curve k ((h k).toFun t))
        (deriv (h k).toFun t • deriv (L.curve k) ((h k).toFun t)) t :=
      ((L.smooth k).differentiable (by simp) _).hasDerivAt.scomp t
        ((h k).differentiable t).hasDerivAt
    exact smul_ne_zero ((h k).deriv_pos t).ne' (L.deriv_ne_zero k _) (hd.deriv.symm.trans e)
  eq_imp a b s t e := by
    obtain ⟨rfl, m, hm⟩ := L.eq_imp a b _ _ e
    exact ⟨rfl, m, (h a).strictMono.injective (by rw [(h a).map_add_int, hm])⟩
  framing k t := c k • L.framing k ((h k).toFun t)
  isFraming k := ((L.isFraming k).comp (h k).smooth
    (fun t => ⟨1, by simp [(h k).map_add_one]⟩) (L.smooth k)).smul_pos contDiff_const
      (fun _ => rfl) fun _ => hc k

/-- New parameters and stretched framings give an isotopic framed link. -/
theorem isIsotopicVia_reparameterised :
    L.IsIsotopicVia (L.reparameterised h c hc) (Equiv.refl _) := by
  refine IsIsotopicVia.symm (F := L.reparameterised h c hc) (G := L) (e := Equiv.refl _)
    ⟨.refl, h, fun k t => rfl, fun k => ?_⟩
  set v := fun t => L.framing k ((h k).toFun t)
  have hv : IsFraming (fun t => L.curve k ((h k).toFun t)) v :=
    (L.isFraming k).comp (h k).smooth (fun t => ⟨1, by simp [(h k).map_add_one]⟩) (L.smooth k)
  refine ⟨fun u t => ((1 - Real.smoothTransition u) * c k + Real.smoothTransition u) • v t,
    ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_const).add (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
        (hv.smooth.comp contDiff_snd)), fun u => hv.smul_pos contDiff_const (fun _ => rfl)
          fun _ => ?_, funext fun t => ?_, funext fun t => by simp [v]; rfl⟩
  · have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases h1.eq_or_lt with e | e
    · simp [e]
    · nlinarith [mul_pos (sub_pos.2 e) (hc k)]
  · simp [v, reparameterised, AmbientIsotopy.refl]

end SpatialFramedLink

end Canon

end
