import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Tube.DiscCutoff
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Knot.Tube.Precomp
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# A smooth tube read in space

Near the core, a smooth tube in the three-sphere about a knot of space is, up to the direction of
its disc factor, a frame map of space. A pattern which the tube carries onto a knot of space is,
shrunk, a thin pattern of that frame map: the pattern is first moved off the centre by a small
amount so that on its way to the core it does not pass the point at infinity.

## Main definitions

* `Canon.spaceLift`: a tube in the coordinates `(x, ζ) ↦ (exp (2 π i x), ζ)`, read in space.
* `Canon.tubeFrame`: the same with the disc coordinate cut off away from the core.

## Main results

* `Canon.exists_isFrameMap_tubeFrame`: it is a frame map, perhaps after reflecting the disc.
* `Canon.eventually_isIsotopic_tubeFrame`: the image of a pattern is the knot of its thin copies.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- Two knots of space with the same points differ by an isotopy and a direction. -/
theorem Link.isIsotopicUnoriented_of_range_eq {L L' : Link} (e : Fin 1 ≃ Fin L.numComponents)
    (e' : Fin 1 ≃ Fin L'.numComponents) (h : range (L.curve (e 0)) = range (L'.curve (e' 0))) :
    L.IsIsotopicUnoriented L' := by
  obtain ⟨r, g, hg⟩ := exists_circleReparam (L.smooth (e 0)) (L'.smooth (e' 0)) (L.periodic _)
    (L'.periodic _) (L.deriv_ne_zero _) (L'.deriv_ne_zero _)
    (fun s t h => (L.eq_imp _ _ s t h).2) (fun s t h => (L'.eq_imp _ _ s t h).2) h.subset
  refine ⟨fun _ => r, e.symm.trans e', .refl, fun _ => g, fun i t => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  obtain rfl := Subsingleton.elim j 0
  have := hg t
  show (if r then L.curve (e 0) (-t) else L.curve (e 0) t) = L'.curve (e' (e.symm (e 0))) (g.toFun t)
  rw [e.symm_apply_apply]
  cases r <;> simpa using this

/-- A tube in the coordinates `(x, ζ) ↦ (exp (2 π i x), ζ)`, read in space. -/
def spaceLift (f : Circle × ℂ → SphereThree) (p : ℝ × ℂ) : E :=
  ofSphereThree (f (Circle.exp (2 * π * p.1), p.2))

/-- The tube read in space, its disc coordinate cut off at the radius `ρ`. -/
def tubeFrame (f : Circle × ℂ → SphereThree) (ρ : ℝ) (x : ℝ) (ζ : ℂ) : E :=
  spaceLift f (x, discCutoff ρ ζ)

/-- An injective linear map has values of non-zero triple product on the three units. -/
lemma triple_ne_zero_of_injective (D : ℝ × ℂ →L[ℝ] E) (h : Injective D) :
    GaussIntegral.triple (D (1, 0)) (D (0, 1)) (D (0, Complex.I)) ≠ 0 := by
  intro h0
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![fun j => D (1, 0) j, fun j => D (0, 1) j, fun j => D (0, Complex.I) j]
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [GaussIntegral.triple_def] at h0
    simp [M]
    linarith
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have e : D (v 0, ⟨v 1, v 2⟩) = 0 := by
    have hs : ((v 0, (⟨v 1, v 2⟩ : ℂ)) : ℝ × ℂ) =
        v 0 • (1, 0) + v 1 • (0, 1) + v 2 • (0, Complex.I) :=
      Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    rw [hs, map_add, map_add, map_smul, map_smul, map_smul]
    ext j
    have := congrFun hvM j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M] at this
    simpa using this
  obtain ⟨e0, e12⟩ := Prod.ext_iff.1 (h (e.trans (map_zero D).symm))
  refine hv (funext fun j => ?_)
  have := Complex.ext_iff.1 e12
  fin_cases j <;> simp_all

/-- A tube whose core avoids the point at infinity avoids it near the core. -/
theorem exists_radius_ne_northPole {f : Circle × ℂ → SphereThree} (hf : Continuous f)
    (h0 : ∀ z, f (z, 0) ≠ northPole) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Circle, ∀ ζ : ℂ, ‖ζ‖ < ρ → f (z, ζ) ≠ northPole := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
    (P := fun w z => f (z, w) ≠ northPole) fun z _ =>
      ((hf.comp continuous_swap).continuousAt (x := ((0 : ℂ), z))).eventually_ne (h0 z)
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  exact ⟨ρ, hρ, fun z ζ hζ => hball (mem_closedBall_zero_iff.2 hζ.le) z (mem_univ z)⟩

variable {f : Circle × ℂ → SphereThree}
  (hfs : ContMDiff cylinder (𝓡 3) ∞ f)

lemma spaceLift_add_int (p : ℝ × ℂ) (k : ℤ) :
    spaceLift f (p + ((k : ℝ), 0)) = spaceLift f p := by
  simp [spaceLift, mul_add, Circle.exp_add, mul_comm (2 * π) (k : ℝ)]

/-- Where two points of the cylinder have one point of space, they differ by periods. -/
theorem spaceLift_eq_imp (hf : Injective f) {p q : ℝ × ℂ}
    (hp : f (Circle.exp (2 * π * p.1), p.2) ≠ northPole)
    (hq : f (Circle.exp (2 * π * q.1), q.2) ≠ northPole) (h : spaceLift f p = spaceLift f q) :
    ∃ k : ℤ, q = p + ((k : ℝ), 0) := by
  have h' := hf ((toSphereThree_ofSphereThree hp).symm.trans
    ((congrArg toSphereThree h).trans (toSphereThree_ofSphereThree hq)))
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1.symm
  refine ⟨k, Prod.ext ?_ (by simpa using h2.symm)⟩
  simp only [Prod.fst_add]
  have := Real.two_pi_pos
  nlinarith

/-- The coordinates as a continuous linear map into space. -/
private def coordCLM : ℝ × ℂ →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ,
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ),
      Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)])

private lemma circlePlane_coordCLM (p : ℝ × ℂ) :
    circlePlane (coordCLM p) = (Circle.exp (2 * π * p.1), p.2) := by
  rw [circlePlane_apply]
  exact Prod.ext (by simp [coordCLM]) (Complex.ext (by simp [coordCLM]) (by simp [coordCLM]))

include hfs

/-- The tube read in the coordinates of `ℝ × ℂ` and the sphere's ambient space is smooth. -/
private lemma contDiff_coe_lift :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => ((f (Circle.exp (2 * π * p.1), p.2)) : EuclideanSpace ℝ (Fin 4)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have h := contMDiff_coe_sphere.comp (hfs.comp (contMDiff_circlePlane.comp coordCLM.contDiff.contMDiff))
  rw [show (fun p : ℝ × ℂ => ((f (Circle.exp (2 * π * p.1), p.2)) : EuclideanSpace ℝ (Fin 4))) =
    Subtype.val ∘ f ∘ circlePlane ∘ coordCLM from funext fun p => by simp [circlePlane_coordCLM]]
  exact contMDiff_iff_contDiff.1 h

/-- The lift is smooth away from the point at infinity. -/
theorem contDiffAt_spaceLift {p : ℝ × ℂ} (hp : f (Circle.exp (2 * π * p.1), p.2) ≠ northPole) :
    ContDiffAt ℝ ∞ (spaceLift f) p := by
  have h := fun j => (contDiff_euclidean.1 (contDiff_coe_lift hfs) j).contDiffAt (x := p)
  have h3 : (1 : ℝ) - (f (Circle.exp (2 * π * p.1), p.2)).1 3 ≠ 0 :=
    sub_ne_zero.2 fun e => hp ((eq_northPole_iff _).2 e.symm)
  refine contDiffAt_euclidean.2 fun j => ?_
  fin_cases j <;> simp [spaceLift, ofSphereThree] <;>
    exact (h _).div (contDiffAt_const.sub (h 3)) h3

/-- The lift is immersed away from the point at infinity. -/
theorem injective_fderiv_spaceLift
    (hfi : ∀ p, Injective (mfderiv cylinder (𝓡 3) f p)) {p : ℝ × ℂ}
    (hp : f (Circle.exp (2 * π * p.1), p.2) ≠ northPole) :
    Injective (fderiv ℝ (spaceLift f) p) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hs := (contDiffAt_spaceLift hfs hp).differentiableAt (by simp)
  have he : toSphereThree ∘ spaceLift f =ᶠ[𝓝 p] f ∘ circlePlane ∘ coordCLM := by
    have hc : Continuous fun q : ℝ × ℂ => f (Circle.exp (2 * π * q.1), q.2) :=
      hfs.continuous.comp (by fun_prop)
    filter_upwards [hc.continuousAt.eventually_ne hp] with q hq
    simp [spaceLift, toSphereThree_ofSphereThree hq, circlePlane_coordCLM]
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (toSphereThree ∘ spaceLift f) p =
      (mfderiv (𝓡 3) (𝓡 3) toSphereThree (spaceLift f p)).comp (fderiv ℝ (spaceLift f) p) := by
    rw [mfderiv_comp p (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      hs.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f ∘ circlePlane ∘ coordCLM) p =
      (mfderiv cylinder (𝓡 3) f (circlePlane (coordCLM p))).comp
        ((mfderiv (𝓡 3) cylinder circlePlane (coordCLM p)).comp coordCLM) := by
    rw [mfderiv_comp p (hfs.mdifferentiableAt (by simp))
      ((contMDiff_circlePlane.comp coordCLM.contDiff.contMDiff).mdifferentiableAt (by simp)),
      mfderiv_comp p (contMDiff_circlePlane.mdifferentiableAt (by simp))
        coordCLM.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, coordCLM.fderiv]
    rfl
  have hinj : Injective coordCLM := fun a b e => by
    have h0 := congrArg (fun x : E => x 0) e
    have h1 := congrArg (fun x : E => x 1) e
    have h2 := congrArg (fun x : E => x 2) e
    simp [coordCLM, Real.pi_ne_zero] at h0 h1 h2
    exact Prod.ext h0 (Complex.ext h1 h2)
  rw [he.mfderiv_eq] at h1
  intro a b e
  refine hinj ((bijective_mfderiv_circlePlane (coordCLM p)).1 (hfi _ ?_))
  have := congrArg (fun v => mfderiv (𝓡 3) (𝓡 3) toSphereThree (spaceLift f p) v) e
  exact ((congrArg (fun T => T a) h2).symm.trans ((congrArg (fun T => T a) h1).trans
    (this.trans ((congrArg (fun T => T b) h1).symm.trans (congrArg (fun T => T b) h2)))))

variable {ρ : ℝ} (hρ : 0 < ρ)
  (hρf : ∀ z : Circle, ∀ ζ : ℂ, ‖ζ‖ < ρ → f (z, ζ) ≠ northPole)

include hρ hρf

/-- The cut-off tube is smooth. -/
theorem contDiff_tubeFrame : ContDiff ℝ ∞ (uncurry (tubeFrame f ρ)) :=
  contDiff_iff_contDiffAt.2 fun q =>
    (contDiffAt_spaceLift hfs (p := (q.1, discCutoff ρ q.2))
      (hρf _ _ (norm_discCutoff_lt hρ _))).comp q
      (contDiff_fst.prodMk ((contDiff_discCutoff ρ).comp contDiff_snd)).contDiffAt

omit hfs hρf in
/-- Near the core the cut-off does nothing. -/
theorem tubeFrame_eventuallyEq (x : ℝ) :
    uncurry (tubeFrame f ρ) =ᶠ[𝓝 (x, 0)] spaceLift f := by
  filter_upwards [(continuous_snd.norm).continuousAt.eventually_lt
    (continuousAt_const (y := ρ / 2)) (by simpa using half_pos hρ)] with q hq
  simp [uncurry, tubeFrame, discCutoff_of_le hρ hq.le]

/-- The cut-off tube is, perhaps after reflecting the disc, a frame map. -/
theorem exists_isFrameMap_tubeFrame (hf : Injective f)
    (hfi : ∀ p, Injective (mfderiv cylinder (𝓡 3) f p)) :
    IsFrameMap (tubeFrame f ρ) ∨ IsFrameMap fun x ζ => tubeFrame f ρ x (conj ζ) := by
  set G := tubeFrame f ρ with hG
  have hGs := contDiff_tubeFrame hfs hρ hρf
  have hD : ∀ x, fderiv ℝ (uncurry G) (x, 0) = fderiv ℝ (spaceLift f) (x, 0) := fun x =>
    (tubeFrame_eventuallyEq hρ x).fderiv_eq
  have hpole : ∀ x : ℝ, f (Circle.exp (2 * π * x), 0) ≠ northPole := fun x =>
    hρf _ _ (by simpa using hρ)
  set T : ℝ → ℝ := fun x => GaussIntegral.triple (fderiv ℝ (uncurry G) (x, 0) (1, 0))
    (fderiv ℝ (uncurry G) (x, 0) (0, 1)) (fderiv ℝ (uncurry G) (x, 0) (0, Complex.I)) with hT
  have hTc : Continuous T := by
    have hF := (hGs.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const :
      Continuous fun x : ℝ => (x, (0 : ℂ)))
    simp only [hT, GaussIntegral.triple_def]
    fun_prop
  have hT0 : ∀ x, T x ≠ 0 := fun x h => by
    have hi : Injective (fderiv ℝ (uncurry G) (x, 0)) := by
      rw [hD]; exact injective_fderiv_spaceLift hfs hfi (hpole x)
    exact triple_ne_zero_of_injective _ hi h
  have haxis : ∀ x x', G x 0 = G x' 0 → ∃ k : ℤ, x' = x + k := fun x x' e => by
    have h0 : discCutoff ρ 0 = 0 := discCutoff_of_le hρ (by simp; linarith)
    simp only [hG, tubeFrame, h0] at e
    obtain ⟨k, hk⟩ := spaceLift_eq_imp hf (p := (x, 0)) (q := (x', 0)) (hpole x) (hpole x') e
    exact ⟨k, by simpa using congrArg Prod.fst hk⟩
  have hper : ∀ x ζ, G (x + 1) ζ = G x ζ := fun x ζ => by
    simpa [hG, tubeFrame] using spaceLift_add_int (f := f) (x, discCutoff ρ ζ) 1
  have hsign : (∀ x, 0 < T x) ∨ ∀ x, T x < 0 := by
    rcases lt_or_gt_of_ne (hT0 0) with h | h
    · refine .inr fun x => lt_of_not_ge fun hx => ?_
      obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (a := 0) (b := x) (mem_univ _)
        (mem_univ _) hTc.continuousOn ⟨h.le, hx⟩
      exact hT0 y hy
    · refine .inl fun x => lt_of_not_ge fun hx => ?_
      obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (a := x) (b := 0) (mem_univ _)
        (mem_univ _) hTc.continuousOn ⟨hx, h.le⟩
      exact hT0 y hy
  rcases hsign with h | h
  · exact .inl ⟨hGs, hper, haxis, h⟩
  refine .inr ⟨hGs.comp (contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)),
    fun x ζ => hper x _, fun x x' e => haxis x x' (by simpa using e), fun x => ?_⟩
  have hc : HasFDerivAt (uncurry fun x ζ => G x (conj ζ))
      ((fderiv ℝ (uncurry G) (x, 0)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ))) (x, 0) := by
    have h0 : HasFDerivAt (uncurry G) (fderiv ℝ (uncurry G) (x, 0)) (x, conj (0 : ℂ)) := by
      rw [map_zero]; exact (hGs.differentiable (by simp) (x, 0)).hasFDerivAt
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, conj q.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (x, 0) :=
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt
    exact h0.comp (x, 0) h1
  rw [hc.fderiv]
  have := h x
  simp only [hT, GaussIntegral.triple_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map] at this ⊢
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    map_zero, map_one, Complex.conj_I] at this ⊢
  have e : fderiv ℝ (uncurry G) (x, 0) (0, -Complex.I) =
      -fderiv ℝ (uncurry G) (x, 0) (0, Complex.I) := by
    rw [← map_neg]; simp
  rw [e]
  simp only [PiLp.neg_apply]
  linarith

omit hfs hρ hρf

/-- A pattern shrunk and moved in the plane is a pattern. -/
theorem IsLoopPattern.affine {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P) {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    IsLoopPattern fun t => ((P t).1, r • (P t).2 + c) := by
  have h := hP.thinLoop hr
  have e : (fun t => ((P t).1, r • (P t).2 + c)) = fun t => Canon.thinLoop r P t + (0, c) :=
    funext fun t => by simp [Canon.thinLoop]
  rw [e]
  exact ⟨h.contDiff.add contDiff_const, fun t => by simp [h.periodic t],
    fun t t' k he => h.injective t t' k (by
      rw [add_right_comm] at he; exact add_right_cancel he),
    fun t => by rw [deriv_add_const]; exact h.deriv_ne_zero t⟩

/-- A smooth motion in the cylinder that avoids the point at infinity is smooth in space. -/
theorem contDiff_spaceLift_comp (hfs : ContMDiff cylinder (𝓡 3) ∞ f) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : Y → ℝ × ℂ} (hg : ContDiff ℝ ∞ g)
    (hnp : ∀ y, f (Circle.exp (2 * π * (g y).1), (g y).2) ≠ northPole) :
    ContDiff ℝ ∞ fun y => spaceLift f (g y) :=
  contDiff_iff_contDiffAt.2 fun y =>
    ContDiffAt.comp (g := spaceLift f) (f := g) y (contDiffAt_spaceLift hfs (hnp y)) hg.contDiffAt

/-- Patterns that avoid the point at infinity all along a family are read as isotopic knots. -/
theorem exists_isIsotopic_spaceLift (hfs : ContMDiff cylinder (𝓡 3) ∞ f) (hf : Injective f)
    (hfi : ∀ p, Injective (mfderiv cylinder (𝓡 3) f p)) {Q : ℝ → ℝ → ℝ × ℂ}
    (hQ : ContDiff ℝ ∞ (uncurry Q)) (hQp : ∀ u ∈ Icc (0 : ℝ) 1, IsLoopPattern (Q u))
    (hnp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, f (Circle.exp (2 * π * (Q u t).1), (Q u t).2) ≠ northPole) :
    ∃ L L' : Link, (∃ e : Fin 1 ≃ Fin L.numComponents,
        L.curve (e 0) = fun t => spaceLift f (Q 0 t)) ∧
      (∃ e : Fin 1 ≃ Fin L'.numComponents, L'.curve (e 0) = fun t => spaceLift f (Q 1 t)) ∧
        L.IsIsotopic L' := by
  have hst : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let H : Fin 1 → ℝ → ℝ → E := fun _ u t => spaceLift f (Q (Real.smoothTransition u) t)
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)) := fun _ =>
    contDiff_spaceLift_comp hfs
      (g := fun y : ℝ × ℝ => Q (Real.smoothTransition y.1) y.2)
      (hQ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      fun y => hnp _ (hst _) _
  have hfam : ∀ u : ℝ, ∃ (L : Link) (e : Fin 1 ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = H i u := by
    intro u
    have hP := hQp _ (hst u)
    refine ⟨⟨1, fun i t => H i u t, fun i => contDiff_spaceLift_comp hfs hP.contDiff (hnp _ (hst u)),
      fun i t => by simp [H, hP.periodic t], fun i t e => ?_, fun i j s t e => ?_⟩, Equiv.refl _,
      fun i => rfl⟩
    · have hd : HasDerivAt (H i u) (fderiv ℝ (spaceLift f) (Q (Real.smoothTransition u) t)
          (deriv (Q (Real.smoothTransition u)) t)) t :=
        ((contDiffAt_spaceLift hfs (hnp _ (hst u) t)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t (hP.contDiff.differentiable (by simp) t).hasDerivAt
      rw [hd.deriv] at e
      exact hP.deriv_ne_zero t (injective_fderiv_spaceLift hfs hfi (hnp _ (hst u) t)
        (e.trans (map_zero _).symm))
    · obtain ⟨k, hk⟩ := spaceLift_eq_imp hf (hnp _ (hst u) s) (hnp _ (hst u) t) e
      exact ⟨Subsingleton.elim i j, hP.injective s t k hk⟩
  obtain ⟨L, e, he⟩ := hfam 0
  obtain ⟨L', e', he'⟩ := hfam 1
  refine ⟨L, L', ⟨e, ?_⟩, ⟨e', ?_⟩, Link.isIsotopic_of_family hH (fun u _ => hfam u) e he e' he'⟩
  · rw [he]; simp [H]
  · rw [he']; simp [H]

/-- A tube carries a pattern onto the knot type of the thin copies of the pattern in the cut-off
tube, if the pattern crosses each level of the axis only finitely often. -/
theorem eventually_isIsotopic_tubeFrame (hfs : ContMDiff cylinder (𝓡 3) ∞ f) (hf : Injective f)
    (hfi : ∀ p, Injective (mfderiv cylinder (𝓡 3) f p)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρf : ∀ z : Circle, ∀ ζ : ℂ, ‖ζ‖ < ρ → f (z, ζ) ≠ northPole)
    {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P)
    (hfin : ∀ x : ℝ, {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (P t).1 = x + k}.Finite)
    (hnp : ∀ t, f (Circle.exp (2 * π * (P t).1), (P t).2) ≠ northPole) :
    ∃ L₀ : Link, (∃ e : Fin 1 ≃ Fin L₀.numComponents,
        L₀.curve (e 0) = fun t => spaceLift f (P t)) ∧ IsLoopModel (tubeFrame f ρ) P L₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hP.contDiff.continuous.snd.continuousOn
  have hw : ∀ t, ‖(P t).2‖ ≤ |C| + 1 := fun t => by
    obtain ⟨s, hs, e⟩ := hP.periodic.exists_mem_Ico₀ one_pos t
    rw [e]
    linarith [hC s (Ico_subset_Icc_self hs), le_abs_self C]
  set σ := min (1 / 2) (ρ / (8 * (|C| + 1))) with hσdef
  have hσ0 : 0 < σ := lt_min one_half_pos (by positivity)
  have hσw : ∀ r ∈ Icc (0 : ℝ) σ, ∀ t, ‖r • (P t).2‖ ≤ ρ / 8 := fun r hr t => by
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    calc r * ‖(P t).2‖ ≤ ρ / (8 * (|C| + 1)) * (|C| + 1) :=
          mul_le_mul (hr.2.trans (min_le_right _ _)) (hw t) (norm_nonneg _) (by positivity)
      _ = ρ / 8 := by field_simp
  -- a small translation that keeps the way to the core off the point at infinity
  obtain ⟨c, hcn, hc⟩ : ∃ c : ℂ, ‖c‖ ≤ ρ / 8 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      f (Circle.exp (2 * π * (P t).1),
        ((1 - u) + u * σ) • (P t).2 + u • c) ≠ northPole := by
    by_cases hr : ∃ y, f y = northPole
    swap
    · exact ⟨0, by rw [norm_zero]; positivity, fun u _ t h => hr ⟨_, h⟩⟩
    obtain ⟨⟨z₀, w₀⟩, hy⟩ := hr
    set S : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | Circle.exp (2 * π * (P t).1) = z₀} with hS
    have hSfin : S.Finite := by
      by_cases hne : S.Nonempty
      · obtain ⟨t₀, -, ht₀⟩ := hne
        refine (hfin (P t₀).1).subset fun t ⟨ht, htz⟩ => ⟨ht, ?_⟩
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (htz.trans ht₀.symm)
        exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hk]; ring)⟩
      · rw [not_nonempty_iff_eq_empty.1 hne]; exact finite_empty
    let b : ℝ → ℂ := fun t => (1 - σ) • (P t).2
    let d : ℝ → ℂ := fun t => w₀ - (P t).2
    have hd : ∀ t ∈ S, d t ≠ 0 := fun t ht h => hnp t (by
      rw [ht.2, ← sub_eq_zero.1 h]; exact hy)
    let poly : ℝ → Polynomial ℝ := fun t => Polynomial.C (d t).re * Polynomial.X ^ 2 -
      Polynomial.C (d t).im * Polynomial.X -
        Polynomial.C ((b t).im * (d t).re - (b t).re * (d t).im)
    have hpoly : ∀ t ∈ S, poly t ≠ 0 := fun t ht h => by
      have h2 := congrArg (fun q => Polynomial.coeff q 2) h
      have h1 := congrArg (fun q => Polynomial.coeff q 1) h
      simp [poly, Polynomial.coeff_C] at h1 h2
      exact hd t ht (Complex.ext h2 h1)
    obtain ⟨s, ⟨hs0, hs1⟩, hsbad⟩ : ∃ s ∈ Ioo (0 : ℝ) (min 1 (ρ / 16)),
        ∀ t ∈ S, ¬ (poly t).IsRoot s := by
      have hfin' : (⋃ t ∈ S, {s | (poly t).IsRoot s}).Finite :=
        hSfin.biUnion fun t ht => Polynomial.finite_setOfPred_isRoot (hpoly t ht)
      obtain ⟨s, hs, hn⟩ :=
        ((Ioo_infinite (lt_min one_pos (by positivity : 0 < ρ / 16))).sdiff hfin').nonempty
      exact ⟨s, hs, fun t ht h => hn (mem_iUnion₂.2 ⟨t, ht, h⟩)⟩
    refine ⟨⟨s, s ^ 2⟩, ?_, fun u hu t h => ?_⟩
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hs1
      simp only [abs_of_pos hs0, abs_of_pos (pow_pos hs0 2)]
      nlinarith
    obtain ⟨t', ht', et⟩ := hP.periodic.exists_mem_Ico₀ one_pos t
    rw [et] at h
    obtain ⟨hz, hwz⟩ := Prod.ext_iff.1 (hf (h.trans hy.symm))
    rcases hu.1.eq_or_lt with rfl | hu0
    · simp at hwz
      exact hnp t' (hy ▸ congrArg f (Prod.ext hz hwz))
    refine hsbad t' ⟨ht', hz⟩ ?_
    have hre := congrArg Complex.re hwz
    have him := congrArg Complex.im hwz
    simp at hre him
    simp [poly, b, d]
    apply mul_left_cancel₀ hu0.ne'
    linear_combination (w₀.re - (P t').2.re) * him - (w₀.im - (P t').2.im) * hre
  have hQ : ∀ (r : ℝ → ℝ) (c' : ℝ → ℂ), ContDiff ℝ ∞ r → ContDiff ℝ ∞ c' →
      ContDiff ℝ ∞ (uncurry fun u t => ((P t).1, r u • (P t).2 + c' u)) := fun r c' hr hc' =>
    (hP.contDiff.fst.comp contDiff_snd).prodMk
      (((hr.comp contDiff_fst).smul (hP.contDiff.snd.comp contDiff_snd)).add
        (hc'.comp contDiff_fst))
  have hr0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * σ := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | h <;> nlinarith [hu.1, mul_nonneg hu.1 hσ0.le]
  obtain ⟨L₀, L₁, ⟨e₀, he₀⟩, ⟨e₁, he₁⟩, h01⟩ := exists_isIsotopic_spaceLift hfs hf hfi
    (Q := fun u t => ((P t).1, ((1 - u) + u * σ) • (P t).2 + u • c))
    (hQ _ _ (by fun_prop) (contDiff_id.smul contDiff_const))
    (fun u hu => hP.affine (hr0 u hu).ne' _)
    (fun u hu t => hc u hu t)
  refine ⟨L₀, ⟨e₀, by simpa using he₀⟩, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hσ0] with ε ⟨hε0, hεσ⟩ L ⟨e, he⟩
  have hsmall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      ‖((1 - u) * σ + u * ε) • (P t).2 + (1 - u) • c‖ ≤ ρ / 4 := fun u hu t => by
    have hr : (1 - u) * σ + u * ε ∈ Icc (0 : ℝ) σ :=
      ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (1 - u), Real.norm_of_nonneg (by linarith [hu.2])]
    nlinarith [hσw _ hr t, norm_nonneg c, hu.1, hu.2]
  obtain ⟨M₁, M₂, ⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩, h12⟩ := exists_isIsotopic_spaceLift hfs hf hfi
    (Q := fun u t => ((P t).1, ((1 - u) * σ + u * ε) • (P t).2 + (1 - u) • c))
    (hQ _ _ (by fun_prop) ((contDiff_const.sub contDiff_id).smul contDiff_const))
    (fun u hu => hP.affine (by nlinarith [hu.1, hu.2] : (1 - u) * σ + u * ε ≠ 0) _)
    (fun u hu t => hρf _ _ ((hsmall u hu t).trans_lt (by linarith)))
  have hL : L.curve (e 0) = M₂.curve (d₂ 0) := by
    rw [he, hd₂]
    funext t
    have h := hsmall 1 (by simp) t
    simp only [sub_self, zero_mul, one_mul, zero_add, zero_smul, add_zero] at h
    have h' := discCutoff_of_le hρ (h.trans (by linarith : ρ / 4 ≤ ρ / 2))
    simp [thinLoop, tubeFrame, h', -Complex.real_smul]
  have h1 : L₁.curve (e₁ 0) = M₁.curve (d₁ 0) := by
    rw [he₁, hd₁]
    simp
  refine (Link.isIsotopic_of_curve_eq e d₂ fun i => by rw [Subsingleton.elim i 0]; exact hL).trans
    (h12.symm.trans ((Link.isIsotopic_of_curve_eq e₁ d₁ fun i => by
      rw [Subsingleton.elim i 0]; exact h1).symm.trans h01.symm))

omit hfs in
/-- Reflecting the disc in the coordinates and in the pattern keeps the thin copies. -/
theorem IsLoopModel.conj {G : ℝ → ℂ → E} {P : ℝ → ℝ × ℂ} {M : Link} (h : IsLoopModel G P M) :
    IsLoopModel (fun x ζ => G x (conj ζ)) (fun t => ((P t).1, conj (P t).2)) M := by
  filter_upwards [h] with ε hε L ⟨e, he⟩
  refine hε L ⟨e, he.trans (funext fun t => ?_)⟩
  simp [thinLoop]

end Canon
