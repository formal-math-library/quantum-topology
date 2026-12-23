/-
Spheres of the symmetric product with complex frames that turn along them.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.FramedFilling
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Disc
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Bridge

/-!
# Spheres with turned frames

A map of the plane into the symmetric product that is one point outside a square is a sphere.  The
complex frames along it that are constant beside and below a larger square turn above it, and half
the Maslov index of the sphere is the number of turns.  With one basepoint and two or more circles
the sphere of multiplicity one has index two, so its frames turn once; mirror images and sums give
spheres with every number of turns.

## Main definitions

* `RefinedNotions.SignedNaturality.IsTurnedSphere`: a sphere with frames that turn `k` times.

## Main results

* `RefinedNotions.SignedNaturality.exists_isTurnedSphere`: every number of turns occurs.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology Real Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} [NeZero d]

section Sphere

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A smooth map `v` of the plane that is `x` outside the unit square, and smooth complex frames `Ψ`
along it that are `B` beside and below a larger square and turn `k` times above it. -/
structure IsTurnedSphere (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : X) (k : ℤ) (v : ℝ × ℝ → X)
    (Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  /-- The frames are smooth and complex. -/
  isFrameAt (p : ℝ × ℝ) : IsFrameAt v Ψ p
  /-- The map is constant outside the square. -/
  eq_point (p : ℝ × ℝ) : 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = x
  /-- The frames outside a larger square. -/
  frame_eq (p : ℝ × ℝ) : 2 ≤ |p.1| ∨ p.2 ≤ -2 ∨ 3 ≤ p.2 → Ψ p = B * halfTurn d k p

variable {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {x : X} {k l : ℤ} {v v' : ℝ × ℝ → X}
  {Ψ Ψ' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The mirror image of a half turn. -/
theorem halfTurn_neg (k : ℤ) (p : ℝ × ℝ) : halfTurn d k (-p.1, p.2) = halfTurn d (-k) p := by
  rw [halfTurn, halfTurn]
  congr 1
  split_ifs
  · have : phaseStep (-p.1) = 1 - phaseStep p.1 := by
      simp only [phaseStep, blend]
      ring_nf
    rw [this, ← mul_one (Complex.exp (_ * (phaseStep p.1 : ℂ))),
      ← Complex.exp_int_mul_two_pi_mul_I k, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp

/-- Half turns above the axis add up. -/
theorem halfTurn_mul (k l : ℤ) {a b b' c : ℝ} (hb : 0 < b) (hb' : 0 < b') (hc : 0 < c) :
    halfTurn d l (a, b) * halfTurn d k (a, b') = halfTurn d (k + l) (a, c) := by
  simp only [halfTurn, hb, hb', hc, if_true]
  rw [firstScale_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

namespace IsTurnedSphere

/-- The constant sphere. -/
theorem const (hB : IsUnit B) (hI : Commute B (Gauge.mulI d))
    (x : X) : IsTurnedSphere B x 0 (fun _ => x) fun _ => B :=
  ⟨fun _ => ⟨contMDiffAt_const, hB, hI, fun _ _ => contDiffAt_const⟩, fun _ _ => rfl, fun _ _ => by
    simp [halfTurn, firstScale_one]⟩

/-- **The mirror image** turns the other way round. -/
theorem mirror (h : IsTurnedSphere B x k v Ψ) :
    IsTurnedSphere B x (-k) (fun p => v (-p.1, p.2)) fun p => Ψ (-p.1, p.2) where
  isFrameAt p := (h.isFrameAt (-p.1, p.2)).comp (f := fun p : ℝ × ℝ => (-p.1, p.2))
    (contDiff_fst.neg.prodMk contDiff_snd).contDiffAt
  eq_point p hp := h.eq_point _ (by simpa using hp)
  frame_eq p hp := by rw [h.frame_eq _ (by simpa using hp), halfTurn_neg]

/-- **The sum** of two spheres, one above the other. -/
theorem stack (h : IsTurnedSphere B x k v Ψ) (h' : IsTurnedSphere B x l v' Ψ') :
    IsTurnedSphere B x (k + l)
      (fun p => if p.2 < 0 then v (p.1, 8 * p.2 + 4) else v' (p.1, 8 * p.2 - 4))
      fun p => if p.2 < 0 then Ψ (p.1, 8 * p.2 + 4) else
        Ψ' (p.1, 8 * p.2 - 4) * halfTurn d k (p.1, 1) := by
  have sdown : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 8 * p.2 + 4) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have sup : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 8 * p.2 - 4) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have sturn : ContDiff ℝ ∞ fun p : ℝ × ℝ => halfTurn d k (p.1, 1) := by
    simp only [halfTurn, zero_lt_one, if_true]
    exact contDiff_firstScale (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_phaseStep.comp contDiff_fst))).cexp
  have hv : ∀ p : ℝ × ℝ, -1 / 8 < p.2 → p.2 < 1 / 8 →
      v (p.1, 8 * p.2 + 4) = v' (p.1, 8 * p.2 - 4) := fun p h₁ h₂ => by
    rw [h.eq_point _ (.inr (le_abs.2 (.inl (by dsimp only; linarith)))),
      h'.eq_point _ (.inr (le_abs.2 (.inr (by dsimp only; linarith))))]
  have hΨ : ∀ p : ℝ × ℝ, -1 / 8 < p.2 → p.2 < 1 / 8 →
      Ψ (p.1, 8 * p.2 + 4) = Ψ' (p.1, 8 * p.2 - 4) * halfTurn d k (p.1, 1) := fun p h₁ h₂ => by
    rw [h.frame_eq _ (.inr (.inr (by dsimp only; linarith))),
      h'.frame_eq _ (.inr (.inl (by dsimp only; linarith))),
      halfTurn_eq_one (k := l) (.inr (by dsimp only; linarith)), mul_one, halfTurn, halfTurn,
      if_pos (by dsimp only; linarith), if_pos one_pos]
  constructor
  · intro p
    rcases lt_or_ge p.2 (1 / 8) with hp | hp
    · refine ((h.isFrameAt (p.1, 8 * p.2 + 4)).comp (q := p) (f := fun p : ℝ × ℝ =>
        (p.1, 8 * p.2 + 4)) sdown.contDiffAt).congr ?_
      filter_upwards [continuousAt_snd.eventually_lt_const hp] with q hq
      split_ifs with h0
      · exact ⟨rfl, rfl⟩
      · exact ⟨(hv q (by linarith) hq).symm, (hΨ q (by linarith) hq).symm⟩
    · refine (((h'.isFrameAt (p.1, 8 * p.2 - 4)).comp (q := p) (f := fun p : ℝ × ℝ =>
        (p.1, 8 * p.2 - 4)) sup.contDiffAt).mul sturn.contDiffAt
        (isUnit_firstScale (Complex.exp_ne_zero _)) (commute_firstScale_mulI _)).congr ?_
      filter_upwards [continuousAt_snd.eventually_const_lt
        (show -1 / 8 < p.2 by linarith)] with q hq
      split_ifs with h0
      · exact ⟨hv q hq (by linarith), hΨ q hq (by linarith)⟩
      · exact ⟨rfl, rfl⟩
  · intro p hp
    split_ifs with h0
    · exact h.eq_point _ (hp.imp_right fun h1 => le_abs.2 (.inr (by
        rcases le_abs.1 h1 with h1 | h1 <;> dsimp only <;> linarith)))
    · exact h'.eq_point _ (hp.imp_right fun h1 => le_abs.2 (.inl (by
        rcases le_abs.1 h1 with h1 | h1 <;> dsimp only <;> linarith)))
  · intro p hp
    rcases hp with h2 | h2 | h2
    · have key : ∀ (m : ℤ) (b : ℝ), halfTurn d m (p.1, b) = 1 := fun m b =>
        halfTurn_eq_one (.inl (one_le_two.trans h2))
      rw [h.frame_eq (p.1, 8 * p.2 + 4) (.inl h2), h'.frame_eq (p.1, 8 * p.2 - 4) (.inl h2),
        key, key, key, mul_one, mul_one, ite_self]
      exact (mul_one B).symm.trans (congrArg (B * ·) (key _ p.2).symm)
    · rw [if_pos (by linarith), h.frame_eq _ (.inr (.inl (by dsimp only; linarith))),
        halfTurn_eq_one (.inr (by dsimp only; linarith)), halfTurn_eq_one (.inr (by linarith))]
    · rw [if_neg (by linarith), h'.frame_eq _ (.inr (.inr (by dsimp only; linarith))), mul_assoc,
        halfTurn_mul k l (by linarith) one_pos (by linarith : 0 < p.2)]

end IsTurnedSphere

/-- **The frames along a sphere** turn some number of times. -/
theorem exists_isTurnedSphere_of_eq_point [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hB : IsUnit B) (hI : Commute B (Gauge.mulI d))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v)
    (hx : ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = x) : ∃ k Ψ, IsTurnedSphere B x k v Ψ := by
  obtain ⟨k, Ψ, hu, hs, hout⟩ := exists_wideBoxFrame hv hx ⟨hB, hI⟩ 0
  let r : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / 16 + 1 / 2, p.2 / 16)
  have hr : ContDiff ℝ ∞ r :=
    ((contDiff_fst.div_const _).add contDiff_const).prodMk (contDiff_snd.div_const _)
  have hsr : ∀ p, scaled (r p) = p := fun p => by
    simp only [scaled, r]
    exact Prod.ext (by ring) (by ring)
  -- the turn that the frames of the strip have too much
  let E : ℝ × ℝ → ℂ := fun p => Complex.exp (-(2 * π * Complex.I * k *
    (phaseShare (p.2 / 16) * (p.1 / 16 + 1 / 2 - phaseStep p.1) : ℝ)))
  have hE : ContDiff ℝ ∞ E :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp ((contDiff_snd.div_const _).sub contDiff_const)).mul
        (((contDiff_fst.div_const _).add contDiff_const).sub
          (contDiff_phaseStep.comp contDiff_fst))))).neg.cexp
  refine ⟨k, fun p => Ψ (r p) * firstScale d (E p), fun p => ?_, hx, fun p hp => ?_⟩
  · refine IsFrameAt.mul ⟨hv p, (hu _).1, (hu _).2, fun z hz => ?_⟩
      (contDiff_firstScale hE).contDiffAt (isUnit_firstScale (Complex.exp_ne_zero _))
      (commute_firstScale_mulI _)
    simpa only [Function.comp_def, hsr] using (hs (r p) z (by rwa [hsr])).comp p hr.contDiffAt
  · have h0 : TR.endRotation (0 : Fin d → ℝ) (r p).1 = 1 := ContinuousLinearMap.ext fun w =>
      funext fun i => by simp [TR.endRotation_apply]
    rw [hout (r p) (by rwa [hsr]), mul_assoc, firstScale_mul, ← Complex.exp_add, h0, mul_one,
      turnAngle, hsr, halfTurn]
    have : 0 < (r p).2 ↔ 0 < p.2 := div_pos_iff_of_pos_right (by norm_num)
    simp only [this, r]
    congr 3
    push_cast
    ring

end Sphere

/-- **A turn of the frames** changes the argument of the tangent space of a torus. -/
theorem exists_isArgumentChange_torus {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {c : Fin d → Circle → S} (hc : CurveFamily.IsCurveFamily c)
    (σ : Fin d → Circle) {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : IsUnit A ∧ Commute A (Gauge.mulI d)) {θ : ℝ → ℝ} (hθ : Continuous θ) {b b' : ℝ}
    (hb : Tendsto θ atTop (𝓝 b)) (hb' : Tendsto θ atBot (𝓝 b')) :
    ∃ G : ℝ → Submodule ℝ (Fin d → ℂ), IsArgumentChange G (b - b') ∧
      ∀ t v, v ∈ G t ↔ ∃ δ : Fin d → ℝ,
        IndexBridge.torusVector SymmetricProductSpace.mk c σ (fun k => (δ k : ℂ)) =
          (A * firstScale d (Complex.exp (-(θ t * Complex.I)))) v := by
  let T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := IndexBridge.torusVector SymmetricProductSpace.mk c σ
      map_add' := fun v w => by simpa using torusVector_add_smul (c := c) σ 1 v w
      map_smul' := fun z v => by
        have h0 := torusVector_add_smul (c := c) σ 1 0 0
        have := torusVector_add_smul (c := c) σ z v 0
        simp only [smul_zero, add_zero, one_smul, left_eq_add] at h0
        simpa [h0] using this }
  have hT : Function.Injective T := IndexBridge.torusVector_injective
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hc σ
  classical
  have hI : ∀ v, Ring.inverse A (Complex.I • v) = Complex.I • Ring.inverse A v := fun v =>
    DFunLike.congr_fun (commute_inverse hA.2 hA.1).eq v
  let L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    (IndexBridge.toComplex (Ring.inverse A)).toLinearMap ∘ₗ T
  have hL : ∀ v, L v = Ring.inverse A (T v) := fun v => IndexBridge.toComplex_apply hI _
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun k => L (Pi.single k 1)
  have hLinj : Function.Injective L := fun v w h => hT
    ((ContinuousLinearMap.isUnit_iff_bijective.1 hA.1.ringInverse).1
      ((hL v).symm.trans (h.trans (hL w))))
  have hM : M.det ≠ 0 := by
    have : M = (LinearMap.toMatrix' L)ᵀ := Matrix.ext fun k i => by
      simp [M, LinearMap.toMatrix'_apply]
    rw [this, Matrix.det_transpose, LinearMap.det_toMatrix']
    exact (LinearEquiv.ofInjectiveEndo L hLinj).isUnit_det'.ne_zero
  let e : ℝ → Fin d → Fin d → ℂ := fun t k =>
    firstScale d (Complex.exp (θ t * Complex.I)) (L (Pi.single k 1))
  refine ⟨fun t => Submodule.span ℝ (range (e t)), ⟨e, fun t => Complex.arg M.det + θ t, ?_,
    continuous_const.add hθ, fun t => ⟨rfl, ‖M.det‖, norm_pos_iff.2 hM, ?_⟩, _, _,
    hb.const_add _, hb'.const_add _, by ring⟩, fun t v => ?_⟩
  · refine continuous_pi fun k => continuous_pi fun i => ?_
    simp only [e, firstScale_apply]
    split_ifs
    · fun_prop
    · exact continuous_const
  · have h1 : Matrix.of (e t) = M * Matrix.diagonal fun i : Fin d =>
        if (i : ℕ) = 0 then Complex.exp (θ t * Complex.I) else 1 := Matrix.ext fun k i => by
      rw [Matrix.mul_diagonal]
      simp only [e, M, Matrix.of_apply, firstScale_apply]
      split_ifs <;> ring
    have h2 : (∏ i : Fin d, if (i : ℕ) = 0 then Complex.exp (θ t * Complex.I) else 1) =
        Complex.exp (θ t * Complex.I) := by
      simp only [Fin.val_eq_zero_iff]
      rw [Finset.prod_ite_eq' Finset.univ (0 : Fin d), if_pos (Finset.mem_univ _)]
    rw [h1, Matrix.det_mul, Matrix.det_diagonal, h2]
    push_cast
    rw [add_mul, Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  · have hsum : ∀ δ : Fin d → ℝ, ∑ k, δ k • e t k =
        firstScale d (Complex.exp (θ t * Complex.I)) (L fun k => (δ k : ℂ)) := fun δ => by
      have : (fun k => (δ k : ℂ)) = ∑ k, (δ k : ℂ) • (Pi.single k 1 : Fin d → ℂ) :=
        funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
      rw [this, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Complex.coe_smul, map_smul]
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun δ => ?_
    have hU : IsUnit (A * firstScale d (Complex.exp (-(θ t * Complex.I)))) :=
      hA.1.mul (isUnit_firstScale (Complex.exp_ne_zero _))
    have key : (A * firstScale d (Complex.exp (-(θ t * Complex.I)))) (∑ k, δ k • e t k) =
        T fun k => (δ k : ℂ) := by
      rw [hsum, hL, ← mul_apply_eq_comp, mul_assoc, firstScale_mul, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, firstScale_one, mul_one, ← mul_apply_eq_comp,
        Ring.mul_inverse_cancel _ hA.1]
      rfl
    exact ⟨fun h => key.symm.trans (congrArg _ h), fun h =>
      (ContinuousLinearMap.isUnit_iff_bijective.1 hU).1 (key.trans h)⟩

section Diagram

variable {D : PointedDiagram} [NeZero D.d] {x : D.Generator}
  {B : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)} {k : ℤ}
  {v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
  {Ψ : ℝ × ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)}

/-- **Half the Maslov index** of the sphere is the number of turns. -/
theorem IsTurnedSphere.isMaslovIndex (h : IsTurnedSphere B x.1 k v Ψ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 u)
    (huv : ∀ q ∈ HeegaardFloer.strip,
      v (scaled q) = diskExtension u (HeegaardFloer.stripPoint q)) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩ :
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1) (2 * k) := by
  have : IsManifold 𝓘(ℂ, Fin D.d → ℂ) 1 (SymmetricProductSpace D.Surface D.d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  choose σ hσ using hp
  choose τ hτ using hq
  replace hpx : SymmetricProductSpace.mk (fun k => D.lower k (σ k)) = x.1 := by rw [funext hσ, hpx]
  replace hqx : SymmetricProductSpace.mk (fun k => D.upper k (τ k)) = x.1 := by rw [funext hτ, hqx]
  obtain ⟨Θ, hΘ, -⟩ := ClassMaslov.exists_isCornerAngle
    (SymmetricProductSpace.contMDiff_mk.mdifferentiable (by simp))
    SymmetricProductSpace.mk_eq_mk_iff D.isCurveFamily_lower D.isCurveFamily_upper
    (hpx.trans hqx.symm)
  rw [hpx] at hΘ
  -- the frames of the sphere without the turns far up
  let E : ℝ × ℝ → ℂ := fun q => Complex.exp (-(2 * π * Complex.I * k *
    (phaseShare q.2 * phaseStep (scaled q).1 : ℝ)))
  have hE : ContDiff ℝ ∞ E := (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)).mul
      (contDiff_phaseStep.comp (contDiff_fst.comp contDiff_scaled))))).neg.cexp
  let F : ℝ × ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun q =>
    Ψ (scaled q) * firstScale D.d (E q)
  have hF : ∀ q, IsUnit (F q) ∧ Commute (F q) (Gauge.mulI D.d) := fun q =>
    ⟨(h.isFrameAt _).isUnit.mul (isUnit_firstScale (Complex.exp_ne_zero _)),
      (h.isFrameAt _).commute.mul_left (commute_firstScale_mulI _)⟩
  have hup : ∀ s t : ℝ, 2 ≤ t → F (s, t) = B := fun s t ht => by
    simp only [F, E]
    rw [h.frame_eq _ (.inr (.inr (by simp only [scaled]; linarith))), halfTurn,
      if_pos (by simp only [scaled]; linarith), phaseShare,
      Real.smoothTransition.one_of_one_le (by linarith), mul_assoc, firstScale_mul,
      ← Complex.exp_add, one_mul, add_neg_cancel, Complex.exp_zero, firstScale_one, mul_one]
  have hdown : ∀ s t : ℝ, t ≤ -2 → F (s, t) = B := fun s t ht => by
    simp only [F, E]
    rw [h.frame_eq _ (.inr (.inl (by simp only [scaled]; linarith))),
      halfTurn_eq_one (.inr (by simp only [scaled]; linarith)), phaseShare,
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp [firstScale_one]
  have hleft : ∀ t : ℝ, F (0, t) = B := fun t => by
    have e : phaseStep (scaled (0, t)).1 = 0 := blend_of_le (by norm_num [scaled])
    simp only [F, E]
    rw [h.frame_eq _ (.inl (by norm_num [scaled])),
      halfTurn_eq_one (.inl (by norm_num [scaled])), e]
    simp [firstScale_one]
  have hright : ∀ t : ℝ, F (1, t) = B * firstScale D.d
      (Complex.exp (-((2 * π * k * phaseShare t : ℝ) * Complex.I))) := fun t => by
    have e : phaseStep (scaled (1, t)).1 = 1 := blend_of_ge (by norm_num [scaled])
    simp only [F, E]
    rw [h.frame_eq _ (.inl (by norm_num [scaled])),
      halfTurn_eq_one (.inl (by norm_num [scaled])), e, mul_one]
    congr 3
    push_cast
    ring
  have hB : IsUnit B ∧ Commute B (Gauge.mulI D.d) := hup 0 2 le_rfl ▸ hF _
  obtain ⟨G₀, hG₀, hG₀v⟩ := exists_isArgumentChange_torus D.isCurveFamily_upper τ hB
    (θ := fun _ => 0) continuous_const tendsto_const_nhds tendsto_const_nhds
  obtain ⟨G₁, hG₁, hG₁v⟩ := exists_isArgumentChange_torus D.isCurveFamily_lower σ hB
    (θ := fun t => 2 * π * k * phaseShare t) (b := 2 * π * k) (b' := 0)
    (continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_sub_right 1)))
    (tendsto_nhds_of_eventually_eq ((eventually_ge_atTop 2).mono fun t ht => by
      rw [phaseShare, Real.smoothTransition.one_of_one_le (by linarith), mul_one]))
    (tendsto_nhds_of_eventually_eq ((eventually_le_atBot 0).mono fun t ht => by
      rw [phaseShare, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]))
  refine ⟨u, hu, rfl, IndexBridge.hasMaslovIndex_of_frame SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    D.isCurveFamily_lower D.isCurveFamily_upper (w := fun q => v (scaled q)) (F := F) (Kp := B)
    (Km := B) (T := 2) (fun s _ t ht => h.eq_point _ (.inr (le_abs.2 (.inl ?_))))
    (fun s _ t ht => h.eq_point _ (.inr (le_abs.2 (.inr ?_)))) (fun p _ => hF p) ?_
    (fun s _ t ht => hup s t ht) (fun s _ t ht => hdown s t ht) (F₀ := G₀) (F₁ := G₁)
    (fun t => ⟨σ, ?_, fun w => ?_⟩) (fun t => ⟨τ, ?_, fun w => ?_⟩) hG₀ hG₁ hu
    (fun p hp => ?_) hΘ hΘ ?_⟩
  · simp only [scaled]
    linarith
  · simp only [scaled]
    linarith
  · intro x₀ p _ hx₀
    have h1 := (((h.isFrameAt (scaled p)).smooth x₀ (by rwa [extChartAt_source])).comp p
      contDiff_scaled.contDiffAt).mul (contDiff_firstScale hE).contDiffAt
    have h2 : ∀ᶠ p' in 𝓝 p, v (scaled p') ∈ TrivializationFamily.dom D.d x₀ :=
      ((h.isFrameAt (scaled p)).map.continuousAt.comp
        contDiff_scaled.continuous.continuousAt).preimage_mem_nhds
          ((chartAt (Fin D.d → ℂ) x₀).open_source.mem_nhds hx₀)
    refine (h1.continuousAt.congr (h2.mono fun p' hp' => ?_)).continuousWithinAt
    rw [← IndexBridge.mfderiv_extChartAt_eq_change hp']
    exact mul_assoc _ _ _
  · rw [hpx]
    exact (h.eq_point _ (.inl (by norm_num [scaled]))).symm
  · rw [hG₁v, hright]
  · rw [hqx]
    exact (h.eq_point _ (.inl (by norm_num [scaled]))).symm
  · rw [hG₀v, hleft]
    simp [firstScale_one]
  · rw [stripForm_eq_diskExtension, huv p hp]
  · push_cast
    ring

/-- **The sphere of multiplicity one** turns once, for one basepoint and two or more circles. -/
theorem exists_isTurnedSphere_one (hk : D.k = 1) (hd : 2 ≤ D.d) (x : D.Generator)
    (hB : IsUnit B) (hI : Commute B (Gauge.mulI D.d)) : ∃ v Ψ, IsTurnedSphere B x.1 1 v Ψ := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  let o := D.w ⟨0, by omega⟩
  have ho : o ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem _
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((chartAt ℂ o).open_target.mem_nhds (mem_chart_target ℂ o))
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := id x.2
  obtain ⟨u, hu, hux, hu1⟩ := exists_isWhitneyDisk_self_one hd hε hball
    (fun G _ Θ hadd hinv => smallLoop_eq_zero hε hball (Θ := fun ⦃p q⦄ γ => Θ p q γ)
      ⟨fun γ δ => hadd _ _ _ γ δ, fun hγ => hinv _ _ _ _ hγ⟩) x.2.1 x.2.2
    (fun k => ⟨p k, fun e => (notMem_of_mem_offCurves ho).1 k (mem_singleton_iff.1 e ▸ hp k)⟩) hpx
  -- its domain is the surface
  choose s hs using fun k => show ∃ s : ℝ, D.lower k (Circle.exp s) = p k from
    let ⟨z, hz⟩ := hp k
    ⟨Complex.arg z, by rw [Circle.exp_arg, hz]⟩
  choose t ht using fun k => show ∃ t : ℝ, D.upper k (Circle.exp t) = q k from
    let ⟨z, hz⟩ := hq k
    ⟨Complex.arg z, by rw [Circle.exp_arg, hz]⟩
  have hbd : ∀ τ : ℝ, diskExtension u (Complex.exp (τ * Complex.I)) = x.1 := fun τ => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I τ).le)]
    exact hux _ (Complex.norm_exp_ofReal_mul_I τ)
  have hdom : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) fun _ => 1 := by
    refine isDomain_of_hasJump ha hb D.crosses hu ho hu1 (va := fun k _ => s k)
      (vb := fun k _ => t k) ⟨fun _ => continuousOn_const, fun τ _ => ?_⟩
      ⟨fun _ => continuousOn_const, fun τ _ => ?_⟩ rfl (fun _ _ => .of_forall fun _ => rfl)
      (fun k θ _ => ?_) fun k θ _ => ?_
    · rw [hbd, funext hs, hpx]
    · rw [hbd, funext ht, hqx]
    · rw [crossCount_self]
      exact hasJump_const 1
    · rw [crossCount_self]
      exact hasJump_const 1
  obtain ⟨v, hv, hvx, u', hu', hclass, hmap⟩ := exists_boxMap (d := D.d) hu hux
  obtain ⟨k, Ψ, h⟩ := exists_isTurnedSphere_of_eq_point hB hI hv hvx
  -- two of them have twice the index and twice the domain
  have hμ := h.isMaslovIndex hu' hmap
  rw [hclass] at hμ
  have e := D.isMaslovIndex_eq_add hμ
    ((isMaslovIndex_juxtapose ha hb D.crosses x.2 x.2 x.2 hμ hμ _).2 rfl) hdom
    (isDomain_juxtapose x.2 x.2 x.2 hdom hdom) (n := 1) fun _ _ => rfl
  obtain rfl : k = 1 := by
    rw [hk] at e
    push_cast at e
    linarith
  exact ⟨v, Ψ, h⟩

/-- **Every number of turns** occurs, for one basepoint and two or more circles. -/
theorem exists_isTurnedSphere (hk : D.k = 1) (hd : 2 ≤ D.d) (x : D.Generator)
    (hB : IsUnit B) (hI : Commute B (Gauge.mulI D.d)) (k : ℤ) :
    ∃ v Ψ, IsTurnedSphere B x.1 k v Ψ := by
  obtain ⟨v₁, Ψ₁, h₁⟩ := exists_isTurnedSphere_one hk hd x hB hI
  induction k using Int.induction_on with
  | zero => exact ⟨_, _, .const hB hI x.1⟩
  | succ n ih =>
    obtain ⟨v, Ψ, h⟩ := ih
    exact ⟨_, _, h.stack h₁⟩
  | pred n ih =>
    obtain ⟨v, Ψ, h⟩ := ih
    exact ⟨_, _, h.stack h₁.mirror⟩

end Diagram

end RefinedNotions.SignedNaturality
