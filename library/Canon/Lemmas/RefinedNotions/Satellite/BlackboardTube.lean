/-
Tubes of links of space along the horizontal normals, and the framing numbers of their cables.
-/
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Lasagna.GlTwo.Framing.VerticalNumber
import Canon.Lemmas.FurtherNotions.AlternatingFraming

/-!
# Blackboard tubes

A link of space whose velocity is nowhere vertical has thin tubes whose discs are spanned by the
horizontal normals and the vertical unit vector.  The parallels at the real points of the discs are
push-offs in the plane of projection.  A cable in such a tube is framed by the vertical, so its
framing number is the writhe of its diagram.

## Main results

* `RefinedNotions.exists_blackboardTube`: the tubes.
* `RefinedNotions.framingNumber_blackboard`: **the framing number of a cable is the writhe**.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter FoamCat FoamCat.KirbyColour Lasagna Lasagna.GlTwo
open _root_.Diagram (leftNormal)

noncomputable section

namespace RefinedNotions

/-- **Blackboard tubes.**  A link of space with nowhere vertical velocity has thin tubes whose real
points are push-offs along the horizontal normals. -/
theorem exists_blackboardTube {n : ℕ} (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, deriv (M i) t 0 ≠ 0 ∨ deriv (M i) t 1 ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ T : Knot.Tube M, ∀ i t (w : ℂ), T i (t, w) = M i t +
      (ε * (√(1 + ‖w‖ ^ 2))⁻¹) • (w.re • leftNormal (deriv (M i) t) +
        w.im • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) := by
  let u : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => leftNormal (deriv (M i) t)
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hu : ∀ i, ContDiff ℝ ∞ (u i) := fun i =>
    Diagram.contDiff_leftNormal (contDiff_infty_iff_deriv.1 (M.contDiff i)).2
  let Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    M i p.1 + p.2.re • u i p.1 + p.2.im • e
  have hΦ : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => (((M.contDiff i).comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul ((hu i).comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_const)
  have hD : ∀ i (t a : ℝ) (w : ℂ),
      fderiv ℝ (Φ i) (t, 0) (a, w) = a • deriv (M i) t + w.re • u i t + w.im • e := by
    intro i t a w
    have hf : HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) :=
      hasFDerivAt_fst
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => M i p.1)
        (((ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight (deriv (M i) t)) (t, 0) := by
      refine ((((M.contDiff i).differentiable (by simp)) t).hasDerivAt.hasFDerivAt.comp
        ((t, 0) : ℝ × ℂ) hf).congr_fderiv ?_
      ext x <;> simp
    have h2 := ((Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      ((((hu i).differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf))
    have h3 := ((Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul_const e)
    rw [show fderiv ℝ (Φ i) (t, 0) = _ from ((h1.add h2).add h3).fderiv]
    simp
  have hinv : ∀ i t, ∃ f : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (f : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, 0) := by
    intro i t
    have hinj : Injective (fderiv ℝ (Φ i) (t, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [← Prod.mk.eta (p := p), hD] at hp
      by_cases hw : p.2.re ≠ 0 ∨ p.2.im ≠ 0
      · refine absurd ?_ (Diagram.leftNormal_combination_ne (h i t) hw (-p.1))
        rw [neg_smul, eq_neg_iff_add_eq_zero, ← hp]
        abel
      · obtain ⟨h1, h2⟩ := not_or.1 hw
        rw [not_not.1 h1, not_not.1 h2, zero_smul, zero_smul, add_zero, add_zero] at hp
        exact Prod.ext ((smul_eq_zero.1 hp).resolve_right (M.deriv_ne_zero i t))
          (Complex.ext (not_not.1 h1) (not_not.1 h2))
    refine ⟨(LinearMap.linearEquivOfInjective
      (fderiv ℝ (Φ i) (t, 0) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
      ?_).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨ε, hε, hle, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall M Φ hΦ
    (fun i t z => by simp only [Φ, u, M.periodic i t, Diagram.periodic_deriv_link M i t])
    (fun i t => by simp [Φ]) hinv hδ
  refine ⟨ε, hε, hle, T, fun i t w => ?_⟩
  rw [hT, Knot.univBall_zero_apply hε, smul_add, smul_smul, smul_smul, ← add_assoc]
  simp [Φ, u, e]

variable {n : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {V : Knot.Tube M} {ε : ℝ}

/-- **The framing number of a cable in a blackboard tube** is the writhe of its diagram. -/
theorem framingNumber_blackboard (hε : 0 < ε)
    (hV : ∀ i t (w : ℂ), V i (t, w) = M i t + (ε * (√(1 + ‖w‖ ^ 2))⁻¹) •
      (w.re • leftNormal (deriv (M i) t) +
        w.im • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))))
    {m : Fin n → ℕ} {D : _root_.Diagram.PlaneDiagram (Fintype.card (Parallel m))}
    (hD : D.IsProjectionOf (alternatingCable V m)) :
    framingNumber (framedCable V m) = D.writhe := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let A := alternatingCable V m
  let ν : Fin (Fintype.card (Parallel m)) → ℝ → TangentBundle (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun i t =>
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨A i t, e⟩
  have h1 : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (ν i) := fun i =>
    contMDiff_stereoVector_field (A.contDiff i) e
  have h2 : ∀ i, Periodic (ν i) (2 * Real.pi) := fun i t =>
    congrArg (fun x => tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
      (⟨x, e⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (A.periodic i t)
  have h3 : ∀ i t (c : ℝ), ν i t ≠
      ⟨A.toSphere i t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (A.toSphere i) t (1 : ℝ)⟩ := fun i t c h => by
    have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (A.toSphere i) t (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (A i t) (deriv (A i) t) := by
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ A i) t (1 : ℝ) = _
      rw [mfderiv_comp t (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        ((A.contDiff i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    have hv := eq_of_heq ((Bundle.TotalSpace.mk.injEq ..).mp h).2
    change mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (A i t) e = _ at hv
    exact hD.vertical_ne_smul_deriv i t c (Knot.mfderiv_stereoInv_injective _
      (hv.trans ((congrArg (c • ·) hm).trans (map_smul _ c _).symm)))
  let K : SphereLink := ⟨RoundLink.tangents ⟨_, A.toSphere⟩, {v | ∃ i t, v = ν i t},
    ⟨_, A.toSphere, ν, h1, h2, fun _ _ => rfl, h3, rfl, rfl⟩⟩
  let P : FramedLoops K := ⟨_, A.toSphere, ν, h1, h2, fun _ _ => rfl, h3, rfl, rfl⟩
  have hvec : ∀ i t, P.vec i t = stereoVector _root_.Diagram.vertical (A i t) := fun i t =>
    mfderiv_coe_tangentMap_stereoInv e (A i t)
  have hK : framingNumber K = D.writhe := by
    obtain ⟨ε₀, hε₀, hw⟩ := exists_pos_sum_curvesLinking_vertical hD
    have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < ε₀ := Ioo_mem_nhdsGT hε₀
    obtain ⟨δ, ⟨hδ, hlt⟩, -, hsum⟩ := (hpos.and (eventually_linkingSum_push_eq P)).exists
    obtain ⟨-, -, -, h⟩ := hw δ hδ hlt (P.push δ) fun j t => by
      rw [← hvec j t]
      exact P.coe_push δ j t
    exact hsum.symm.trans h
  have hpush := FurtherNotions.KirbyColour.isPush_parallelPush V (m := m)
  have hP : P.IsPush fun i => FurtherNotions.KirbyColour.parallelPush V
      ((Fintype.equivFin (Parallel m)).symm i) := by
    refine ⟨hpush.contMDiff, hpush.periodic, hpush.start, fun i t => ?_⟩
    set a := (Fintype.equivFin (Parallel m)).symm i with ha
    set r : ℝ := copyRadius a.2
    set s : ℝ := parallelSign a.2 * t
    let g : ℝ → ℝ := fun x => ε * (√(1 + (r ^ 2 + x ^ 2)))⁻¹
    have hc : ∀ x : ℝ, V a.1 (s, (r : ℂ) + x * Complex.I) =
        M a.1 s + g x • (r • leftNormal (deriv (M a.1) s) + x • e) := fun x => by
      rw [hV, Complex.sq_norm, Complex.normSq_add_mul_I]
      simp [g]
    have hg : HasDerivAt g 0 0 := by
      have hq : HasDerivAt (fun x : ℝ => 1 + (r ^ 2 + x ^ 2)) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (r ^ 2)).const_add 1
      have h := ((hq.sqrt (by positivity)).inv (by positivity)).const_mul ε
      simpa using h
    have hd : HasDerivAt (fun x : ℝ => V a.1 (s, (r : ℂ) + x * Complex.I)) (g 0 • e) 0 := by
      simp only [hc]
      have := (hg.smul (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add
        (r • leftNormal (deriv (M a.1) s)))).const_add (M a.1 s)
      simpa using this
    have h0 : V a.1 (s, (r : ℂ) + (0 : ℝ) * Complex.I) = A i t := by
      rw [Complex.ofReal_zero, zero_mul, add_zero]
      rfl
    refine ⟨g 0, by positivity, 0, ?_⟩
    rw [hvec, zero_smul, add_zero]
    have hf : DifferentiableAt ℝ (fun z => (Knot.stereoInv z : EuclideanSpace ℝ (Fin 4)))
        (V a.1 (s, (r : ℂ) + (0 : ℝ) * Complex.I)) :=
      Knot.contDiff_coe_stereoInv.differentiable (by simp) _
    refine (hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv.trans ?_
    rw [map_smul, h0]
    rfl
  obtain ⟨δ, h, h'⟩ := ((eventually_linkingSum_eq_framingNumber _ hpush).and
    (eventually_linkingSum_eq_framingNumber P hP)).exists
  rw [← hK]
  exact h.2.symm.trans h'.2

end RefinedNotions

end
