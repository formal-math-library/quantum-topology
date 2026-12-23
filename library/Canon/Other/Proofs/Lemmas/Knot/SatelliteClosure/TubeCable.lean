import Canon.Other.Proofs.Knot.Sphere.Cable
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.TubeFrame

/-!
# A cable is a thin circle pattern

A knot on the torus of radius one half that winds `q` times along a smooth tube and `P` times
around it is isotopic, up to direction, to the thin circle patterns in the tube read in space: the
torus shrinks to the core, turned by half a step where it would meet the north pole.

## Main results

* `Canon.eventually_isIsotopicUnoriented_tubeCable`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Canon.SphereThree

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

lemma circlePattern_eq_exp (P : ℤ) (t : ℝ) :
    circlePattern P t = (Circle.exp (2 * π * (P * t)) : ℂ) := by
  simp [circlePattern, Circle.coe_exp]

lemma norm_circlePattern (P : ℤ) (t : ℝ) : ‖circlePattern P t‖ = 1 := by
  rw [circlePattern_eq_exp, Circle.norm_coe]

/-- The point of the cylinder at the time `t` of the curve that winds `q` times along it and `P`
times round it, starting over `c`. -/
private def cablePoint (P : ℤ) (q : ℕ) (c : ℂ) (t : ℝ) : Circle × ℂ :=
  (Circle.exp (2 * π * (q * t)), c * circlePattern P t)

/-- That curve read in space. -/
private def cableCurve (f : Circle × ℂ → SphereThree) (P : ℤ) (q : ℕ) (c : ℂ) (t : ℝ) : E :=
  spaceLift f (q * t, c * circlePattern P t)

variable {f : Circle × ℂ → SphereThree} {P : ℤ} {q : ℕ}

private lemma exists_eq_add_div {s t : ℝ} (hq : 0 < q)
    (e : Circle.exp (2 * π * (q * s)) = Circle.exp (2 * π * (q * t))) :
    ∃ m : ℤ, s = t + m / q := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
  refine ⟨m, ?_⟩
  have h : (q : ℝ) * s = q * t + m :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  field_simp
  linarith

private lemma contDiff_cableCurve (hfs : ContMDiff cylinder (𝓡 3) ∞ f) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {c : X → ℂ} {t : X → ℝ} (hc : ContDiff ℝ ∞ c)
    (ht : ContDiff ℝ ∞ t) (hN : ∀ x, f (cablePoint P q (c x) (t x)) ≠ northPole) :
    ContDiff ℝ ∞ fun x => cableCurve f P q (c x) (t x) :=
  contDiff_spaceLift_comp hfs (g := fun x => ((q : ℝ) * t x, c x * circlePattern P (t x)))
    ((contDiff_const.mul ht).prodMk (hc.mul ((contDiff_circlePattern P).comp ht))) hN

variable (hf : IsOpenEmbedding f) (hfs : ContMDiff cylinder (𝓡 3) ∞ f)
  (hfi : ∀ p, Injective (mfderiv cylinder (𝓡 3) f p)) (hq : 0 < q) (hp : IsCoprime P q)

include hf hfs hfi hq hp in
/-- The curve is a knot where it avoids the north pole. -/
private lemma exists_cableKnot {c : ℂ} (hc : c ≠ 0)
    (hN : ∀ t, f (cablePoint P q c t) ≠ northPole) :
    ∃ K : Knot, K.curve = cableCurve f P q c := by
  have hsep := isSeparatedPattern_circlePattern hq hp
  have hs : ContDiff ℝ ∞ (cableCurve f P q c) :=
    contDiff_cableCurve hfs contDiff_const contDiff_id hN
  refine ⟨Knot.ofCurve (cableCurve f P q c) hs (fun t => ?_) (fun t => ?_) (fun s t e => ?_), rfl⟩
  · simp only [cableCurve, hsep.periodic t]
    convert spaceLift_add_int (f := f) ((q : ℝ) * t, c * circlePattern P t) q using 2
    simp [mul_add]
  · have hd : HasDerivAt (fun t : ℝ => ((q : ℝ) * t, c * circlePattern P t))
        ((q : ℝ), c * deriv (circlePattern P) t) t := by
      refine HasDerivAt.prodMk (by simpa using (hasDerivAt_id t).const_mul (q : ℝ)) ?_
      exact (((contDiff_circlePattern P).differentiable (by simp) t).hasDerivAt).const_mul c
    have hd' := (((contDiffAt_spaceLift hfs (p := ((q : ℝ) * t, c * circlePattern P t)) (hN t))
      |>.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t hd
    change deriv (fun t => spaceLift f ((q : ℝ) * t, c * circlePattern P t)) t ≠ 0
    erw [hd'.deriv]
    intro e
    have h0 := injective_fderiv_spaceLift hfs hfi
      (p := ((q : ℝ) * t, c * circlePattern P t)) (hN t) (e.trans (map_zero _).symm)
    exact hq.ne' (by simpa using congrArg Prod.fst h0)
  · obtain ⟨k, hk⟩ := spaceLift_eq_imp hf.injective (p := ((q : ℝ) * t, c * circlePattern P t))
      (q := ((q : ℝ) * s, c * circlePattern P s)) (hN t) (hN s) e.symm
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hk
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at e1 e2
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    obtain rfl : s = t + k / q := by field_simp; linarith
    obtain ⟨k, rfl⟩ := hsep.apart t k (mul_left_cancel₀ hc e2)
    push_cast
    rw [mul_div_cancel_left₀ _ hq']
    simp

include hf hfs hfi hq hp in
/-- A path of starting points off the north pole gives isotopic knots. -/
private lemma isIsotopic_of_path {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hne : ∀ u, c u ≠ 0)
    (hN : ∀ u t, f (cablePoint P q (c u) t) ≠ northPole) {K K' : Knot}
    (h0 : K.curve = cableCurve f P q (c 0)) (h1 : K'.curve = cableCurve f P q (c 1)) :
    K.1.IsIsotopic K'.1 := by
  refine Link.isIsotopic_of_family (n := 1) (H := fun _ u t => cableCurve f P q (c u) t)
    (fun _ => contDiff_cableCurve hfs (hc.comp contDiff_fst) contDiff_snd fun _ => hN _ _)
    (a := 0) (b := 1) (fun u _ => ?_) (finCongr (K.2 : K.1.numComponents = 1).symm)
    (fun i => by rw [Knot.curve_apply, h0]) (finCongr (K'.2 : K'.1.numComponents = 1).symm)
    (fun i => by rw [Knot.curve_apply, h1])
  obtain ⟨J, hJ⟩ := exists_cableKnot hf hfs hfi hq hp (hne u) (hN u)
  exact ⟨J.1, finCongr (J.2 : J.1.numComponents = 1).symm, fun i => by rw [Knot.curve_apply, hJ]⟩

include hf hfs hfi hq hp in
/-- Shrinking the torus: there is a bound below which the knots are isotopic to the one of radius
one half. -/
private lemma exists_isIsotopic_small
    (hhalf : ∀ t, f (cablePoint P q (1 / 2 : ℝ) t) ≠ northPole) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ K K' : Knot, K.curve = cableCurve f P q (1 / 2 : ℝ) →
      K'.curve = cableCurve f P q (δ : ℝ) → K.1.IsIsotopic K'.1 := by
  set σ := Real.smoothTransition
  have hσ : ∀ u, 0 ≤ σ u ∧ σ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  by_cases hgood : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t, f (cablePoint P q (s : ℝ) t) ≠ northPole
  · refine ⟨1 / 2, by norm_num, fun δ hδ K K' h h' => ?_⟩
    have hmem : ∀ u, (1 - σ u) * (1 / 2) + σ u * δ ∈ Ioc (0 : ℝ) (1 / 2) := fun u =>
      ⟨by nlinarith [hσ u, hδ.1, hδ.2], by nlinarith [hσ u, hδ.1, hδ.2]⟩
    exact isIsotopic_of_path hf hfs hfi hq hp
      (c := fun u => (((1 - σ u) * (1 / 2) + σ u * δ : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub hσs).mul contDiff_const).add (hσs.mul contDiff_const)))
      (fun u => by exact_mod_cast (hmem u).1.ne') (fun u => hgood _ (hmem u))
      (by simp [σ, h]) (by simp [σ, h'])
  push Not at hgood
  obtain ⟨s₁, ⟨hs₀, hs₁⟩, t₁, hbad⟩ := hgood
  have hs₁' : s₁ < 1 / 2 := hs₁.lt_of_ne fun e => hhalf t₁ (by rw [← e]; exact hbad)
  -- the north pole is met only at radius `s₁`
  have hkey : ∀ {c : ℂ} {t : ℝ}, f (cablePoint P q c t) = northPole →
      Circle.exp (2 * π * (q * t)) = Circle.exp (2 * π * (q * t₁)) ∧
        c * circlePattern P t = s₁ * circlePattern P t₁ := fun {c t} h =>
    Prod.ext_iff.1 (hf.injective (h.trans hbad.symm))
  have hrad : ∀ {c : ℂ} {t : ℝ}, f (cablePoint P q c t) = northPole → ‖c‖ = s₁ := fun {c t} h => by
    have := congrArg (‖·‖) (hkey h).2
    simpa [norm_circlePattern, abs_of_pos hs₀] using this
  refine ⟨s₁, hs₀, fun δ hδ K K' h h' => ?_⟩
  set e : ℂ := (Circle.exp (π / q) : ℂ) with he
  have hen : ‖e‖ = 1 := Circle.norm_coe _
  have he0 : e ≠ 0 := Circle.coe_ne_zero _
  have hoff : ∀ s : ℝ, 0 < s → ∀ t, f (cablePoint P q ((s : ℂ) * e) t) ≠ northPole := by
    intro s hs t hst
    obtain ⟨h1, h2⟩ := hkey hst
    have hs' : s = s₁ := by
      have := hrad hst
      simpa [hen, abs_of_pos hs] using this
    subst hs'
    obtain ⟨m, rfl⟩ := exists_eq_add_div hq h1
    rw [mul_assoc] at h2
    have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h2
    rw [he, circlePattern_eq_exp, circlePattern_eq_exp, ← Circle.coe_mul, ← Circle.exp_add] at h3
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective h3)
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    have h4 : (1 : ℝ) + 2 * (P * m) = 2 * (n * q) := by
      field_simp at hn
      linarith
    have h5 : (1 : ℤ) + 2 * (P * m) = 2 * (n * q) := by exact_mod_cast h4
    omega
  have hoff' : ∀ c : ℂ, ‖c‖ ≠ s₁ → ∀ t, f (cablePoint P q c t) ≠ northPole :=
    fun c hc t h => hc (hrad h)
  have hturn : ∀ a : ℝ, ‖(Circle.exp a : ℂ)‖ = 1 := fun a => Circle.norm_coe _
  have hhalf' : ((1 / 2 : ℝ) : ℂ) * e ≠ 0 := mul_ne_zero (by norm_num) he0
  have hδ' : (δ : ℂ) * e ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hδ.1.ne') he0
  obtain ⟨A, hA⟩ := exists_cableKnot hf hfs hfi hq hp hhalf' (hoff _ (by norm_num))
  obtain ⟨B, hB⟩ := exists_cableKnot hf hfs hfi hq hp hδ' (hoff _ hδ.1)
  have hcirc : ∀ {a : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun u => (Circle.exp (a u) : ℂ) :=
    fun {a} ha => by
      simp only [Circle.coe_exp]
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const)
  -- turn at radius one half, shrink, and turn back
  refine ((isIsotopic_of_path hf hfs hfi hq hp
    (c := fun u => ((1 / 2 : ℝ) : ℂ) * (Circle.exp (σ u * (π / q)) : ℂ))
    (contDiff_const.mul (hcirc (hσs.mul contDiff_const)))
    (fun u => mul_ne_zero (by norm_num) (Circle.coe_ne_zero _))
    (fun u => hoff' _ (by
      rw [norm_mul, hturn, Complex.norm_real, mul_one, Real.norm_of_nonneg (by norm_num)]
      exact hs₁'.ne')) (K := K) (K' := A) (by simp [σ, h]) (by simp [σ, hA, he])).trans (isIsotopic_of_path hf hfs hfi hq hp
    (c := fun u => (((1 - σ u) * (1 / 2) + σ u * δ : ℝ) : ℂ) * e)
    ((Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.sub hσs).mul contDiff_const).add (hσs.mul contDiff_const))).mul
        contDiff_const)
    (fun u => mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) he0) (fun u => hoff _ ?_)
    (K := A) (K' := B) (by simp [σ, hA]) (by simp [σ, hB]))).trans (isIsotopic_of_path hf hfs hfi hq hp
    (c := fun u => (δ : ℂ) * (Circle.exp ((1 - σ u) * (π / q)) : ℂ))
    (contDiff_const.mul (hcirc ((contDiff_const.sub hσs).mul contDiff_const)))
    (fun u => mul_ne_zero (Complex.ofReal_ne_zero.2 hδ.1.ne') (Circle.coe_ne_zero _))
    (fun u => hoff' _ (by
      rw [norm_mul, hturn, Complex.norm_real, mul_one, Real.norm_of_nonneg hδ.1.le]
      exact hδ.2.ne)) (K := B) (K' := K') (by simp [σ, hB, he]) (by simp [σ, h']))
  · have : 0 < (1 - σ u) * (1 / 2) + σ u * δ := by nlinarith [hσ u, hδ.1, hδ.2]
    exact this.ne'
  · nlinarith [hσ u, hδ.1, hδ.2]

include hf hfs hfi hq hp in
/-- A knot that is the `(P, q)` curve of a tube is isotopic, up to direction, to the thin circle
patterns in the coordinates of the tube. -/
theorem eventually_isIsotopicUnoriented_tubeCable {τ : SolidTorus → SphereThree}
    (hfτ : ∀ p : SolidTorus, τ p = f (p.1, p.2)) {ρ : ℝ} (hρ : 0 < ρ) (L : Knot)
    (hL : L.1.sphereImage = τ '' cablePattern P q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ M, IsPatternLink (tubeFrame f ρ) q (circlePattern P) ε M →
      L.1.IsIsotopicUnoriented M := by
  have hpt : ∀ t, τ (halfwayMap (torusCurve P q (Circle.exp (2 * π * t)))) =
      f (cablePoint P q (1 / 2 : ℝ) t) := fun t => by
    rw [hfτ, cablePoint]
    refine congrArg f (Prod.ext ?_ ?_)
    · show Circle.exp (2 * π * t) ^ (q : ℤ) = _
      rw [← Circle.exp_intCast_mul]
      push_cast
      ring_nf
    · show midpoint ℝ (0 : ℂ) (Circle.exp (2 * π * t) ^ P : Circle) = _
      rw [← Circle.exp_intCast_mul, circlePattern_eq_exp, midpoint_eq_smul_add]
      simp only [zero_add, Complex.real_smul]
      rw [show (P : ℝ) * (2 * π * t) = 2 * π * (P * t) by ring]
      norm_num
  have himg : toSphereThree '' range L.curve = range fun t => f (cablePoint P q (1 / 2 : ℝ) t) := by
    rw [← Knot.image_eq_range, ← Link.sphereImage, hL, cablePattern, ← range_comp, ← range_comp]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨Complex.arg (z : ℂ) / (2 * π), (hpt _).symm.trans ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
      rfl
    · rintro ⟨t, rfl⟩
      exact ⟨_, hpt t⟩
  have hhalf : ∀ t, f (cablePoint P q (1 / 2 : ℝ) t) ≠ northPole := fun t e => by
    obtain ⟨x, -, hx⟩ : northPole ∈ toSphereThree '' range L.curve := himg ▸ ⟨t, e⟩
    exact toSphereThree_ne_northPole x hx
  obtain ⟨H, hH⟩ := exists_cableKnot hf hfs hfi hq hp (c := ((1 / 2 : ℝ) : ℂ)) (by norm_num) hhalf
  have hLH : L.1.IsIsotopicUnoriented H.1 := by
    refine Link.isIsotopicUnoriented_of_range_eq (finCongr (L.2 : L.1.numComponents = 1).symm)
      (finCongr (H.2 : H.1.numComponents = 1).symm) ?_
    rw [Knot.curve_apply, Knot.curve_apply]
    refine toSphereThree_injective.image_injective ?_
    rw [himg, hH, ← range_comp]
    exact congrArg range (funext fun t => (toSphereThree_ofSphereThree (hhalf t)).symm)
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_isIsotopic_small hf hfs hfi hq hp hhalf
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (half_pos hρ))] with ε ⟨hε, hεδ⟩ M ⟨e, hM⟩
  obtain ⟨hεδ, hερ⟩ := lt_min_iff.1 hεδ
  have hcurve : M.curve (e 0) = cableCurve f P q (ε : ℂ) := by
    rw [hM]
    funext t
    have h : ‖(ε : ℂ) * circlePattern P t‖ ≤ ρ / 2 := by
      rw [norm_mul, norm_circlePattern, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_one]
      exact hερ.le
    simp [tubeFrame, cableCurve, Complex.real_smul, discCutoff_of_le hρ h]
  let M' : Knot := ⟨M, by simpa [Link.IsKnot] using (Fintype.card_congr e).symm⟩
  have hM' : M'.curve = cableCurve f P q (ε : ℂ) := by
    rw [← hcurve]
    exact (Knot.curve_apply M' (e 0)).symm
  exact hLH.trans (hsmall ε ⟨hε, hεδ⟩ H M' hH hM').isIsotopicUnoriented

end Canon
