import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame

/-!
# Framings turned against one another

A framing is turned `k` times against another one when it runs `k` times round it in a positive
frame. The turned framing is determined up to deformation by the first one and the number of
turns, so isotopic framed links stay isotopic when their framings are turned alike.

## Main definitions

* `Canon.IsTurnedBy`

## Main results

* `Canon.IsTurnedBy.areFramingsHomotopic`
* `Canon.SpatialFramedLink.IsIsotopicVia.turned`
-/

noncomputable section

open Real Function
open scoped ContDiff
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The field `W` runs `k` times round `v` in a positive frame along `γ`. -/
def IsTurnedBy (γ v : ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ)
    (W : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (φ : ℝ → ℝ) (v' : ℝ → E), ContDiff ℝ ∞ φ ∧ (∀ t, φ (t + 1) = φ t + k * (2 * π)) ∧
    ContDiff ℝ ∞ v' ∧ Periodic v' 1 ∧ (∀ t, 0 < triple (deriv γ t) (v t) (v' t)) ∧
    W = fun t => cos (φ t) • v t + sin (φ t) • v' t

variable {γ v w W W' : ℝ → EuclideanSpace ℝ (Fin 3)} {k : ℤ}

/-- A combination of a vector and a completion is independent of the first vector. -/
theorem turn_ne_smul {a b b' : EuclideanSpace ℝ (Fin 3)} (h : 0 < triple a b b') (θ r : ℝ) :
    cos θ • b + sin θ • b' ≠ r • a := by
  intro e
  have h1 := congrArg (fun x => triple a b x) e
  have h2 : triple a b (r • a) = 0 := by simp [triple_def]; ring
  have h3 : triple a b (cos θ • b + sin θ • b') = sin θ * triple a b b' := by
    simp [triple_def]; ring
  simp only [h2, h3, mul_eq_zero, h.ne', or_false] at h1
  rw [h1, zero_smul, add_zero] at e
  have hc : cos θ ≠ 0 := fun hc => by simpa [h1, hc] using sin_sq_add_cos_sq θ
  refine ne_smul_of_triple_ne_zero h.ne' (r / cos θ) ?_
  rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- An angle gaining whole turns in a period gives periodic cosines and sines. -/
theorem cos_sin_periodic_of_map_add_one {φ : ℝ → ℝ} (h : ∀ t, φ (t + 1) = φ t + k * (2 * π))
    (t : ℝ) : cos (φ (t + 1)) = cos (φ t) ∧ sin (φ (t + 1)) = sin (φ t) :=
  ⟨by rw [h, cos_add_int_mul_two_pi], by rw [h, sin_add_int_mul_two_pi]⟩

/-- A family of turned fields along one curve is a deformation of framings. -/
theorem areFramingsHomotopic_of_turned_family {φ : ℝ → ℝ → ℝ} {A B : ℝ → ℝ → E}
    (hφ : ContDiff ℝ ∞ (uncurry φ)) (hA : ContDiff ℝ ∞ (uncurry A))
    (hB : ContDiff ℝ ∞ (uncurry B)) (hφp : ∀ u t, φ u (t + 1) = φ u t + k * (2 * π))
    (hAp : ∀ u, Periodic (A u) 1) (hBp : ∀ u, Periodic (B u) 1)
    (hpos : ∀ u t, 0 < triple (deriv γ t) (A u t) (B u t)) :
    AreFramingsHomotopic γ (fun t => cos (φ 0 t) • A 0 t + sin (φ 0 t) • B 0 t)
      (fun t => cos (φ 1 t) • A 1 t + sin (φ 1 t) • B 1 t) := by
  refine ⟨fun u t => cos (φ u t) • A u t + sin (φ u t) • B u t,
    (hφ.cos.smul hA).add (hφ.sin.smul hB), fun u => ⟨?_, fun t => ?_, fun t r => ?_⟩, rfl, rfl⟩
  · exact ((hφ.comp (contDiff_const.prodMk contDiff_id)).cos.smul
      (hA.comp (contDiff_const.prodMk contDiff_id))).add
        ((hφ.comp (contDiff_const.prodMk contDiff_id)).sin.smul
          (hB.comp (contDiff_const.prodMk contDiff_id)))
  · obtain ⟨hc, hs⟩ := cos_sin_periodic_of_map_add_one (hφp u) t
    simp only [hc, hs, hAp u t, hBp u t]
  · exact turn_ne_smul (hpos u t) _ r

/-- Every framing is turned no times against itself. -/
theorem IsFraming.isTurnedBy (hγ : ContDiff ℝ ∞ γ) (hγp : Periodic γ 1)
    (hreg : ∀ t, deriv γ t ≠ 0) (hv : IsFraming γ v) : IsTurnedBy γ v 0 v := by
  refine ⟨fun _ => 0, fun t => frameCompletion (deriv γ t) (v t), contDiff_const, fun t => by simp,
    contDiff_frameCompletion (contDiff_infty_iff_deriv.1 hγ).2 hv.smooth, fun t => ?_,
    fun t => triple_frameCompletion_pos (hreg t) (hv.ne_smul_deriv t), by simp⟩
  have : deriv γ (t + 1) = deriv γ t := by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hγp)
  simp only [this, hv.periodic t]

/-- Fields turned equally often against homotopic framings are homotopic. -/
theorem IsTurnedBy.areFramingsHomotopic (hγ : ContDiff ℝ ∞ γ) (hγp : Periodic γ 1)
    (hreg : ∀ t, deriv γ t ≠ 0) (h : AreFramingsHomotopic γ v w)
    (hW : IsTurnedBy γ v k W) (hW' : IsTurnedBy γ w k W') : AreFramingsHomotopic γ W W' := by
  obtain ⟨V, hV, hVf, rfl, rfl⟩ := h
  obtain ⟨φ, v', hφ, hφp, hv', hv'p, hpos, rfl⟩ := hW
  obtain ⟨ψ, w', hψ, hψp, hw', hw'p, hpos', rfl⟩ := hW'
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hdp : Periodic (deriv γ) 1 := fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hγp)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  -- the completion is straightened
  have hstr : ∀ (a : ℝ) {χ : ℝ → ℝ} {B : ℝ → E}, ContDiff ℝ ∞ χ →
      (∀ t, χ (t + 1) = χ t + k * (2 * π)) → ContDiff ℝ ∞ B → Periodic B 1 →
      (∀ t, 0 < triple (deriv γ t) (V a t) (B t)) →
      AreFramingsHomotopic γ (fun t => cos (χ t) • V a t + sin (χ t) • B t)
        fun t => cos (χ t) • V a t + sin (χ t) • frameCompletion (deriv γ t) (V a t) := by
    intro a χ B hχ hχp hB hBp hpos
    have h := areFramingsHomotopic_of_turned_family (γ := γ) (k := k) (φ := fun _ => χ)
      (A := fun _ => V a)
      (B := fun u t => (1 - smoothTransition u) • B t +
        smoothTransition u • frameCompletion (deriv γ t) (V a t))
      (hχ.comp contDiff_snd) ((hVf a).smooth.comp contDiff_snd)
      (((contDiff_const.sub hσ).smul (hB.comp contDiff_snd)).add
        (hσ.smul ((contDiff_frameCompletion hd (hVf a).smooth).comp contDiff_snd)))
      (fun _ => hχp) (fun _ => (hVf a).periodic)
      (fun u t => by simp only [hBp t, hdp t, (hVf a).periodic t]) fun u t => by
        rw [triple_add_smul]
        have h0 := smoothTransition.nonneg u
        rcases (smoothTransition.le_one u).eq_or_lt with h1 | h1
        · simp only [h1, sub_self, zero_mul, one_mul, zero_add]
          exact triple_frameCompletion_pos (hreg t) ((hVf a).ne_smul_deriv t)
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (hpos t))
            (mul_nonneg h0 (triple_frameCompletion_pos (hreg t) ((hVf a).ne_smul_deriv t)).le)
    simpa [smoothTransition.zero, smoothTransition.one] using h
  refine ((hstr 0 hφ hφp hv' hv'p hpos).trans ?_).trans (hstr 1 hψ hψp hw' hw'p hpos').symm
  simpa using areFramingsHomotopic_of_turned_family (γ := γ) (k := k)
    (φ := fun u t => (1 - u) * φ t + u * ψ t) (A := V)
    (B := fun u t => frameCompletion (deriv γ t) (V u t))
    (((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
      (contDiff_fst.mul (hψ.comp contDiff_snd)))
    hV (contDiff_frameCompletion (hd.comp contDiff_snd) hV)
    (fun u t => by rw [hφp, hψp]; ring) (fun u => (hVf u).periodic)
    (fun u t => by simp only [hdp t, (hVf u).periodic t])
    (fun u t => triple_frameCompletion_pos (hreg t) ((hVf u).ne_smul_deriv t))

/-- Running the curve backwards keeps the number of turns. -/
theorem IsTurnedBy.comp_neg (h : IsTurnedBy γ v k W) :
    IsTurnedBy (fun t => γ (-t)) (fun t => v (-t)) k fun t => W (-t) := by
  obtain ⟨φ, v', hφ, hφp, hv', hv'p, hpos, rfl⟩ := h
  refine ⟨fun t => -φ (-t), fun t => -v' (-t), (hφ.comp contDiff_neg).neg, fun t => ?_,
    (hv'.comp contDiff_neg).neg, fun t => ?_, fun t => ?_, funext fun t => by simp⟩
  · have := hφp (-t - 1)
    rw [sub_add_cancel] at this
    show -φ (-(t + 1)) = -φ (-t) + k * (2 * π)
    rw [show -(t + 1) = -t - 1 by ring]
    linarith
  · show -v' (-(t + 1)) = -v' (-t)
    rw [show -(t + 1) = -t - 1 by ring, ← hv'p (-t - 1), sub_add_cancel]
  · rw [deriv_comp_neg]
    have := hpos (-t)
    simp [triple_def] at this ⊢
    linarith

/-- A change of parameter keeps the number of turns. -/
theorem IsTurnedBy.comp (hγ : ContDiff ℝ ∞ γ) (g : CircleReparam) (h : IsTurnedBy γ v k W) :
    IsTurnedBy (fun t => γ (g.toFun t)) (fun t => v (g.toFun t)) k fun t => W (g.toFun t) := by
  obtain ⟨φ, v', hφ, hφp, hv', hv'p, hpos, rfl⟩ := h
  refine ⟨fun t => φ (g.toFun t), fun t => v' (g.toFun t), hφ.comp g.smooth,
    fun t => by simp only [g.map_add_one, hφp], hv'.comp g.smooth,
    fun t => by simp only [g.map_add_one, hv'p (g.toFun t)], fun t => ?_, rfl⟩
  have hd : deriv (fun t => γ (g.toFun t)) t = deriv g.toFun t • deriv γ (g.toFun t) :=
    ((hγ.differentiable (by simp) _).hasDerivAt.scomp t (g.differentiable t).hasDerivAt).deriv
  rw [hd]
  have := mul_pos (g.deriv_pos t) (hpos (g.toFun t))
  simp [triple_def] at this ⊢
  linarith

/-- The end of an ambient isotopy keeps the number of turns. -/
theorem IsTurnedBy.map (hγ : ContDiff ℝ ∞ γ) (hγp : Periodic γ 1) (ψ : AmbientIsotopy)
    (h : IsTurnedBy γ v k W) :
    IsTurnedBy (fun t => ψ.toFun 1 (γ t)) (fun t => fderiv ℝ (ψ.toFun 1) (γ t) (v t)) k
      fun t => fderiv ℝ (ψ.toFun 1) (γ t) (W t) := by
  obtain ⟨φ, v', hφ, hφp, hv', hv'p, hpos, rfl⟩ := h
  have hs : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨φ, fun t => fderiv ℝ (ψ.toFun 1) (γ t) (v' t), hφ, hφp,
    ((hs.fderiv_right (by norm_num)).comp hγ).clm_apply hv',
    fun t => by simp only [hγp t, hv'p t], fun t => ?_, funext fun t => by simp⟩
  rw [show deriv (fun t => ψ.toFun 1 (γ t)) t = fderiv ℝ (ψ.toFun 1) (γ t) (deriv γ t) from
    ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).deriv, triple_map]
  exact mul_pos (ψ.det_fderiv_pos 1 _) (hpos t)

namespace SpatialFramedLink

/-- Isotopic framed links stay isotopic when their framings are turned alike. -/
theorem IsIsotopicVia.turned {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (k : Fin F.numComponents → ℤ) {V : Fin F.numComponents → ℝ → E}
    {W : Fin G.numComponents → ℝ → E} (hV : ∀ i, IsFraming (F.curve i) (V i))
    (hW : ∀ j, IsFraming (G.curve j) (W j))
    (hVt : ∀ i, IsTurnedBy (F.curve i) (F.framing i) (k i) (V i))
    (hWt : ∀ i, IsTurnedBy (G.curve (e i)) (G.framing (e i)) (k i) (W (e i))) :
    IsIsotopicVia ⟨F.toLink, V, hV⟩ ⟨G.toLink, W, hW⟩ e := by
  obtain ⟨ψ, g, H, K⟩ := h
  refine ⟨ψ, g, H, fun i => ?_⟩
  have h1 := (hVt i).map (F.smooth i) (F.periodic i) ψ
  rw [show (fun t => ψ.toFun 1 (F.curve i t)) = fun t => G.curve (e i) ((g i).toFun t) from
    funext (H i)] at h1
  exact h1.areFramingsHomotopic ((G.smooth _).comp (g i).smooth)
    (periodic_comp_circleReparam (G.periodic _) _)
    (fun t => G.toLink.deriv_comp_circleReparam_ne_zero _ _ t) (K i)
    ((hWt i).comp (G.smooth _) (g i))

end SpatialFramedLink

end Canon

end
