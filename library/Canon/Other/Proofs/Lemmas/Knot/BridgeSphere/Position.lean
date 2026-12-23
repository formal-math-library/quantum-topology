import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Radial
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum

/-!
# Positions of a decomposing sphere

A connected sum is carried by a conformal map into a knot `M` that meets the unit sphere in two
points, one summand inside and one outside. A position is an ambient isotopy `φ`: it places the
pair of `M` and the sphere in space, and is judged by the height `x ↦ ‖φ x‖ ^ 2`, whose levels on
space less the origin are spheres. Along the knot its maxima are counted; on the sphere it is
Morse, and the number of its critical points is the measure that the argument lowers.

## Main definitions

* `Canon.BridgeSphere.IsSphereSum`: a plane sum carried to the unit sphere.
* `Canon.BridgeSphere.radialHeight`, `Canon.BridgeSphere.maxima`.
* `Canon.BridgeSphere.sphereChart`, `Canon.BridgeSphere.sphereCritical`.
* `Canon.BridgeSphere.IsPrePosition`, `Canon.BridgeSphere.IsPosition`.

## Main statements

* `Canon.BridgeSphere.exists_isSphereSum`: every connected sum is isotopic to a sphere sum.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Real Function Filter

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace BridgeSphere

/-- The conformal map carrying the plane `x₀ = 0` to the unit sphere and `x₀ < 0` inside it. -/
def toSphere (y : E) : E := (2 : ℝ) • Tie.specialConformal (-1) y + Tie.axis 1

/-- `M` is a plane sum of `M₁` and `M₂`, lying in the slab `|x₀| < 1`, carried to the unit
sphere: the part from `M₁` is inside. -/
def IsSphereSum (M₁ M₂ M : Knot) : Prop :=
  ∃ P : Knot, Link.IsPlaneSum M₁.1 M₂.1 P.1 ∧ (∀ t, |P.curve t 0| < 1) ∧
    M.curve = toSphere ∘ P.curve

/-- The height of a position: the squared distance of the placed point from the origin. -/
def radialHeight (φ : AmbientIsotopy) (x : E) : ℝ := ‖φ.toFun 1 x‖ ^ 2

/-- The number of maxima of the height of a position on one turn of the knot. -/
def maxima (φ : AmbientIsotopy) (M : Knot) : ℕ :=
  (peaks fun t => radialHeight φ (M.curve t)).ncard

/-- The two stereographic charts of the unit sphere, from the poles of the third axis. -/
def sphereChart (south : Bool) (y : ℝ × ℝ) : E :=
  (1 + y.1 ^ 2 + y.2 ^ 2)⁻¹ •
    !₂[2 * y.1, 2 * y.2, (if south then -1 else 1) * (1 - y.1 ^ 2 - y.2 ^ 2)]

/-- The critical points of a function on the unit sphere. -/
def sphereCritical (g : E → ℝ) : Set E :=
  ⋃ s : Bool, sphereChart s '' {y | fderiv ℝ (g ∘ sphereChart s) y = 0}

/-- All critical points on the unit sphere are non-degenerate. -/
def IsSphereMorse (g : E → ℝ) : Prop :=
  ∀ (s : Bool) (y : ℝ × ℝ), fderiv ℝ (g ∘ sphereChart s) y = 0 →
    ∀ u, (∀ v, fderiv ℝ (fderiv ℝ (g ∘ sphereChart s)) y u v = 0) → u = 0

/-- A position of `M` and the unit sphere up to a small perturbation: the knot is Morse, the
sphere avoids the origin and is Morse, and at the punctures the height is not critical along the
knot. -/
structure IsPrePosition (M : Knot) (φ : AmbientIsotopy) : Prop where
  knot : (M.move φ).IsRadialMorse
  ne_zero : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0
  morse : IsSphereMorse (radialHeight φ)
  deriv_ne_zero : ∀ t, ‖M.curve t‖ = 1 → deriv (fun u => radialHeight φ (M.curve u)) t ≠ 0

/-- A position of `M` and the unit sphere: moreover the critical values on the sphere are distinct
and differ from the heights of the punctures, which differ from each other. -/
structure IsPosition (M : Knot) (φ : AmbientIsotopy) : Prop extends IsPrePosition M φ where
  injOn : InjOn (radialHeight φ) (sphereCritical (radialHeight φ))
  regular : ∀ t, ‖M.curve t‖ = 1 →
    ∀ x ∈ sphereCritical (radialHeight φ), radialHeight φ x ≠ radialHeight φ (M.curve t)
  injOn_punctures : InjOn (radialHeight φ) {x ∈ range M.curve | ‖x‖ = 1}

lemma contDiff_radialHeight (φ : AmbientIsotopy) : ContDiff ℝ ∞ (radialHeight φ) :=
  (φ.smooth_at 1).norm_sq ℝ

/-- The height of a position on the knot is the squared distance on the placed knot. -/
lemma radialHeight_curve (φ : AmbientIsotopy) (M : Knot) :
    (fun t => radialHeight φ (M.curve t)) = fun t => ‖(M.move φ).curve t‖ ^ 2 :=
  funext fun t => by rw [Knot.move_curve_apply]; rfl

/-- Only the height of a position matters. -/
theorem IsPosition.of_radialHeight_eq {M : Knot} {φ φ' : AmbientIsotopy} (h : IsPosition M φ)
    (e : radialHeight φ' = radialHeight φ) : IsPosition M φ' := by
  have hne : ∀ x, φ.toFun 1 x ≠ 0 → φ'.toFun 1 x ≠ 0 := fun x hx h0 => hx <| norm_eq_zero.1 <|
    (pow_eq_zero_iff two_ne_zero).1 (show ‖φ.toFun 1 x‖ ^ 2 = 0 by
      rw [show ‖φ.toFun 1 x‖ ^ 2 = radialHeight φ' x from (congrFun e x).symm, radialHeight, h0,
        norm_zero, zero_pow two_ne_zero])
  refine ⟨⟨⟨fun t => ?_, ?_⟩, fun x hx => hne x (h.ne_zero x hx), e.symm ▸ h.morse,
    fun t ht => by rw [e]; exact h.deriv_ne_zero t ht⟩, by rw [e]; exact h.injOn,
    fun t ht => by rw [e]; exact h.regular t ht, by rw [e]; exact h.injOn_punctures⟩
  · rw [Knot.move_curve_apply]
    exact hne _ (by rw [← Knot.move_curve_apply]; exact h.knot.ne_zero t)
  · rw [← radialHeight_curve, e, radialHeight_curve]
    exact h.knot.simple

lemma norm_sphereChart (s : Bool) (y : ℝ × ℝ) : ‖sphereChart s y‖ = 1 := by
  have hd : 0 < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, Tie.norm_sq_coords]
  cases s <;> simp [sphereChart] <;> field_simp <;> ring

lemma contDiff_sphereChart (s : Bool) : ContDiff ℝ ∞ (sphereChart s) :=
  ((((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)).inv
    fun y => by positivity).smul (contDiff_euclidean.2 fun j => by
      cases s <;> fin_cases j <;> simp <;> fun_prop))

lemma norm_of_mem_sphereCritical {g : E → ℝ} {x : E} (h : x ∈ sphereCritical g) : ‖x‖ = 1 := by
  obtain ⟨s, y, -, rfl⟩ := mem_iUnion.1 h
  exact norm_sphereChart s y

/-- The image of a point of the slab under `toSphere` has norm one exactly on the plane. -/
lemma norm_toSphere_sq {y : E} (h : y 0 < 1) :
    ‖toSphere y‖ ^ 2 - 1 = 4 * y 0 / Tie.conformalDen (-1) y := by
  have hd : 0 < Tie.conformalDen (-1) y := Tie.conformalDen_pos (by linarith)
  rw [Tie.norm_sq_coords]
  have hD : Tie.conformalDen (-1) y = 1 - 2 * y 0 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    rw [Tie.conformalDen, Tie.norm_sq_coords]; ring
  simp [toSphere, Tie.specialConformal, Tie.axis, Tie.norm_sq_coords y]
  field_simp
  rw [hD]
  ring

/-- The parameters at which a sphere sum meets the sphere are those at which the plane sum meets
the plane. -/
lemma norm_eq_one_iff {P M : Knot} (hb : ∀ t, |P.curve t 0| < 1)
    (hM : M.curve = toSphere ∘ P.curve) (t : ℝ) : ‖M.curve t‖ = 1 ↔ P.curve t 0 = 0 := by
  have h := norm_toSphere_sq (abs_lt.1 (hb t)).2
  have hd : Tie.conformalDen (-1) (P.curve t) ≠ 0 :=
    (Tie.conformalDen_pos (by linarith [(abs_lt.1 (hb t)).2])).ne'
  rw [hM, comp_apply, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    ← sub_eq_zero, h, div_eq_zero_iff]
  simp [hd]

/-- A sphere sum crosses the unit sphere transversally. -/
theorem IsSphereSum.inner_deriv_ne_zero {M₁ M₂ M : Knot} (h : IsSphereSum M₁ M₂ M) {t : ℝ}
    (ht : ‖M.curve t‖ = 1) : ⟪M.curve t, deriv M.curve t⟫ ≠ 0 := by
  obtain ⟨P, hP, hb, hM⟩ := h
  have h0 : P.curve t 0 = 0 := (norm_eq_one_iff hb hM t).1 ht
  have hden : ∀ u, 0 < Tie.conformalDen (-1) (P.curve u) := fun u =>
    Tie.conformalDen_pos (by linarith [(abs_lt.1 (hb u)).2])
  have hx : HasDerivAt (fun u => P.curve u 0) (deriv (fun u => P.curve u 0) t) t :=
    ((P.contDiff_curve_apply 0).differentiable (by simp) t).hasDerivAt
  have hd : DifferentiableAt ℝ (fun u => Tie.conformalDen (-1) (P.curve u)) t := by
    have := P.contDiff_curve.differentiable (by simp) t
    exact (hx.differentiableAt.const_mul _).const_add 1 |>.add ((this.norm_sq ℝ).const_mul _)
  have h1 := ((hx.const_mul 4).div hd.hasDerivAt (hden t).ne').const_add 1
  have h2 : (fun u => ‖M.curve u‖ ^ 2) =
      fun u => 1 + 4 * P.curve u 0 / Tie.conformalDen (-1) (P.curve u) := funext fun u => by
    rw [hM, comp_apply, ← norm_toSphere_sq (abs_lt.1 (hb u)).2]; ring
  intro hi
  have h3 := (M.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq
  rw [hi, mul_zero, h2] at h3
  have h4 := h3.unique h1
  rw [h0] at h4
  have h5 := (Knot.isPlaneSum_iff.1 hP).2.1 t h0
  field_simp [(hden t).ne'] at h4
  exact (hden t).ne' (by simpa [h5] using h4)

/-- A plane sum in the slab is isotopic to its image on the sphere. -/
theorem exists_toSphere {P : Knot} (hb : ∀ t, |P.curve t 0| < 1) :
    ∃ M : Knot, M.curve = toSphere ∘ P.curve ∧ P.type = M.type := by
  obtain ⟨N, hN, ht⟩ := Tie.exists_specialConformal (K := P) (c := -1) fun u hu t => by
    nlinarith [hu.1, hu.2, (abs_lt.1 (hb t)).2, (abs_lt.1 (hb t)).1]
  obtain ⟨M, hM, ht'⟩ := Tie.exists_affine (K := N) ((2 : ℝ) • ContinuousLinearMap.id ℝ E)
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) (fun x => by simp [smul_smul])
    (fun x => by simp [smul_smul]) (by
      rw [ContinuousLinearMap.det]
      simp [LinearMap.det_smul]) (Tie.axis 1)
  exact ⟨M, funext fun t => by rw [hM, hN]; rfl, ht.trans ht'⟩

/-- Positive multiples of the three knots of a plane sum form a plane sum. -/
lemma isPlaneSum_smul {K₁ K₂ K L₁ L₂ L : Knot} (h : Link.IsPlaneSum K₁.1 K₂.1 K.1) {r : ℝ}
    (hr : 0 < r) (h₁ : L₁.curve = fun t => r • K₁.curve t) (h₂ : L₂.curve = fun t => r • K₂.curve t)
    (h₀ : L.curve = fun t => r • K.curve t) : Link.IsPlaneSum L₁.1 L₂.1 L.1 := by
  obtain ⟨hn, ht, hl, hu⟩ := Knot.isPlaneSum_iff.1 h
  have hside : ∀ (σ : ℝ) (J J' : Knot), J'.curve = (fun t => r • J.curve t) →
      range J'.curve ∩ {p : E | 0 < σ * p 0} = (fun p : E => r • p) ''
        (range J.curve ∩ {p | 0 < σ * p 0}) := fun σ J J' hJ => by
    ext p
    constructor
    · rintro ⟨⟨s, rfl⟩, hp⟩
      refine ⟨J.curve s, ⟨mem_range_self s, ?_⟩, by rw [hJ]⟩
      simp only [mem_ofPred_eq, hJ, PiLp.smul_apply, smul_eq_mul] at hp ⊢
      exact (mul_pos_iff_of_pos_left hr).1 (by linarith)
    · rintro ⟨q, ⟨⟨s, rfl⟩, hq⟩, rfl⟩
      refine ⟨⟨s, by rw [hJ]⟩, ?_⟩
      simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hq ⊢
      rw [mul_left_comm]; positivity
  have hcl : ∀ (σ : ℝ) (J J' : Knot), J'.curve = (fun t => r • J.curve t) →
      Link.IsPlanarClosure σ J.1 K.1 → Link.IsPlanarClosure σ J'.1 L.1 := fun σ J J' hJ hc => by
    obtain ⟨hi, hd, hz, s, hs⟩ := Knot.isPlanarClosure_iff.1 hc
    refine Knot.isPlanarClosure_iff.2 ⟨?_, fun a b hab hb => ?_, fun a ha => ?_, s, ?_⟩
    · rw [hside σ J J' hJ, hside σ K L h₀, hi]
    · simp only [hJ, h₀, PiLp.smul_apply, smul_eq_mul] at hab hb
      obtain ⟨c, hc0, hc⟩ := hd a b (smul_right_injective E hr.ne' hab) (by
        rw [mul_left_comm] at hb; exact (mul_pos_iff_of_pos_left hr).1 hb)
      refine ⟨c, hc0, ?_⟩
      rw [hJ, h₀, deriv_fun_const_smul_field r, deriv_fun_const_smul_field r, hc, smul_comm]
    · simp only [hJ, PiLp.smul_apply, smul_eq_mul] at ha ⊢
      rw [hz a (by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith [mul_pos hr hcon]), mul_zero]
    · simp only [hJ, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_pos hr hs]
  refine Knot.isPlaneSum_iff.2 ⟨?_, fun s hs => ?_, hcl _ _ _ h₁ hl, hcl _ _ _ h₂ hu⟩
  · simpa [h₀, hr.ne'] using hn
  · simp only [h₀, PiLp.smul_apply, smul_eq_mul] at hs ⊢
    rw [deriv_const_mul_field']
    exact mul_ne_zero hr.ne' (ht s (by simpa [hr.ne'] using hs))

/-- Every connected sum of knots is isotopic to a sphere sum of knots isotopic to the summands. -/
theorem exists_isSphereSum {K₁ K₂ K : Knot} (h : Knot.IsConnectedSum K₁ K₂ K) :
    ∃ M₁ M₂ M : Knot, K₁.1.IsIsotopic M₁.1 ∧ K₂.1.IsIsotopic M₂.1 ∧ K.1.IsIsotopic M.1 ∧
      IsSphereSum M₁ M₂ M := by
  obtain ⟨A₁, A₂, A, hA₁, hA₂, hA, hs⟩ := h
  obtain ⟨e, -⟩ := id hA
  obtain ⟨e₁, -⟩ := id hA₁
  obtain ⟨e₂, -⟩ := id hA₂
  have hone : ∀ {n : ℕ} {J : Knot}, (Fin J.1.numComponents ≃ Fin n) → n = 1 := fun {n J} e => by
    have := Fintype.card_congr e
    simpa [show J.1.numComponents = 1 from J.2] using this.symm
  set B : Knot := ⟨A, hone e⟩
  set B₁ : Knot := ⟨A₁, hone e₁⟩
  set B₂ : Knot := ⟨A₂, hone e₂⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    B.contDiff_curve.continuous.continuousOn
  set r : ℝ := (|C| + 1)⁻¹
  have hr : 0 < r := by positivity
  have scale : ∀ J : Knot, ∃ L : Knot, (L.curve = fun t => r • J.curve t) ∧ J.type = L.type := by
    intro J
    obtain ⟨L, hL, hJL⟩ := Tie.exists_affine (K := J) (r • ContinuousLinearMap.id ℝ E)
      (r⁻¹ • ContinuousLinearMap.id ℝ E) (fun x => by simp [smul_smul, hr.ne'])
      (fun x => by simp [smul_smul, hr.ne']) (by
        rw [ContinuousLinearMap.det]
        simp [LinearMap.det_smul]
        positivity) 0
    exact ⟨L, funext fun t => by simp [hL], hJL⟩
  obtain ⟨L, hL, tL⟩ := scale B
  obtain ⟨L₁, hL₁, tL₁⟩ := scale B₁
  obtain ⟨L₂, hL₂, tL₂⟩ := scale B₂
  have hb : ∀ t, |L.curve t 0| < 1 := fun t => by
    obtain ⟨s, hs', he⟩ := B.periodic_curve.exists_mem_Ico₀ one_pos t
    simp only [hL, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
    rw [he]
    calc r * |B.curve s 0| ≤ r * |C| := by
          refine mul_le_mul_of_nonneg_left ?_ hr.le
          exact (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le (B.curve s) 0).trans
            ((hC s (Ico_subset_Icc_self hs')).trans (le_abs_self C)))
      _ < 1 := by
          simp only [r]; rw [inv_mul_lt_iff₀ (by positivity)]; linarith
  obtain ⟨M, hM, tM⟩ := exists_toSphere hb
  exact ⟨L₁, L₂, M, hA₁.trans (Knot.type_eq_iff.1 tL₁), hA₂.trans (Knot.type_eq_iff.1 tL₂),
    hA.trans (Knot.type_eq_iff.1 (tL.trans tM)), L,
    isPlaneSum_smul (show Link.IsPlaneSum B₁.1 B₂.1 B.1 from hs) hr hL₁ hL₂ hL, hb, hM⟩

end BridgeSphere

end Canon
