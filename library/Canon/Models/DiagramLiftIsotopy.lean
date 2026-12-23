import Canon.Topology.Knot.Diagram.Basic

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

namespace DiagramLiftIsotopy

open Set Function Real
open scoped ContDiff

/-- The member at `u` of a jointly smooth family of knots.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 1.2.1.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def familyKnot (F : ℝ → Circle → ℝ³) (hinj : ∀ u, Injective (F u))
    (hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 (Circle.exp p.2))
    (hd : ∀ u t, deriv (fun t => F u (Circle.exp t)) t ≠ 0) (u : ℝ) : ParametrizedKnot where
  toFun := F u
  injective' := hinj u
  contDiff' := hcd.comp (contDiff_const.prodMk contDiff_id)
  deriv_ne_zero' := hd u

/-- Two members of a jointly smooth family of knots have one knot type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 1.2.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem knotType_mk_eq_of_family (F : ℝ → Circle → ℝ³) (hinj : ∀ u, Injective (F u))
    (hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 (Circle.exp p.2))
    (hd : ∀ u t, deriv (fun t => F u (Circle.exp t)) t ≠ 0) {a b : ℝ} {f g : ParametrizedKnot}
    (hf : ∀ z, F a z = f z) (hg : ∀ z, F b z = g z) : KnotType.mk f = KnotType.mk g := by
  let H : f.Isotopy :=
    { interval := univ
      knot := familyKnot F hinj hcd hd
      isSmoothFamily := ⟨ordConnected_univ, hcd.contDiffOn⟩
      base := a
      base_mem := trivial
      knot_base := DFunLike.ext _ _ hf }
  have hfg : f.Isotopic g := ⟨H, b, trivial, DFunLike.ext _ _ hg⟩
  exact Quot.sound ⟨_, _, rfl, rfl, hfg⟩

/-- A curve of `ℝ³` whose projection to the first two coordinates is a knot diagram has a
nowhere-zero velocity.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.3, p. 21.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem deriv_ne_zero_of_proj (D : KnotDiagram) {g : ℝ → ℝ³} (hg : Differentiable ℝ g)
    (h : ∀ t, (g t 0, g t 1) = D.toFun (Circle.exp t)) (t : ℝ) : deriv g t ≠ 0 := by
  intro h0
  apply D.deriv_ne_zero' t
  have e0 : HasDerivAt (fun t => g t 0) (deriv g t 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hg t).hasDerivAt
  have e1 : HasDerivAt (fun t => g t 1) (deriv g t 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hg t).hasDerivAt
  have hD : (fun t => D.toFun (Circle.exp t)) = fun t => (g t 0, g t 1) :=
    funext fun t => (h t).symm
  rw [hD, (e0.prodMk e1).deriv, h0]
  rfl

/-- A convex combination of two strict inequalities is strict.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.3, p. 21.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem convex_lt {s a b c d : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hba : b < a) (hdc : d < c) :
    (1 - s) * b + s * d < (1 - s) * a + s * c := by
  rcases hs.lt_or_eq with hs' | rfl
  · nlinarith [mul_pos hs' (sub_pos.2 hdc), mul_nonneg (sub_nonneg.2 hs1) (sub_pos.2 hba).le]
  · linarith

/-- The straight-line family between two lifts `k`, `k'`: `(1 - sin² u) k + sin² u k'`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.3, p. 21.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def liftFamily (k k' : ParametrizedKnot) (u : ℝ) (z : Circle) : ℝ³ :=
  (1 - sin u ^ 2) • k z + sin u ^ 2 • k' z

/-- The coordinates of the straight-line family.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.3, p. 21.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem liftFamily_apply (k k' : ParametrizedKnot) (u : ℝ) (z : Circle) (i : Fin 3) :
    liftFamily k k' u z i = (1 - sin u ^ 2) * k z i + sin u ^ 2 * k' z i := by
  simp [liftFamily]

/-- Two lifts of one knot diagram, with the same branch higher at each crossing, have one knot
type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.3, p. 21.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem eq_of_isDiagramOf {D : KnotDiagram} {K K' : KnotType} (h : D.IsDiagramOf K)
    (h' : D.IsDiagramOf K') : K = K' := by
  obtain ⟨k, rfl, hk, hko⟩ := h
  obtain ⟨k', rfl, hk', hko'⟩ := h'
  have p0 : ∀ z, k z 0 = (D.toFun z).1 := fun z => congrArg Prod.fst (hk z)
  have p1 : ∀ z, k z 1 = (D.toFun z).2 := fun z => congrArg Prod.snd (hk z)
  have q0 : ∀ z, k' z 0 = (D.toFun z).1 := fun z => congrArg Prod.fst (hk' z)
  have q1 : ∀ z, k' z 1 = (D.toFun z).2 := fun z => congrArg Prod.snd (hk' z)
  have proj : ∀ u z, (liftFamily k k' u z 0, liftFamily k k' u z 1) = D.toFun z := fun u z => by
    rw [liftFamily_apply, liftFamily_apply, p0, p1, q0, q1]
    ext <;> ring
  have hs0 : ∀ u : ℝ, 0 ≤ sin u ^ 2 := fun u => sq_nonneg _
  have hs1 : ∀ u : ℝ, sin u ^ 2 ≤ 1 := fun u => sin_sq_le_one u
  have hinj : ∀ u, Injective (liftFamily k k' u) := fun u z w hzw => by
    by_contra hne
    have hD : D.toFun z = D.toFun w := by
      rw [← proj u z, ← proj u w, hzw]
    have h2 := congrArg (· 2) hzw
    simp only [liftFamily_apply] at h2
    by_cases hz : z ∈ D.over
    · have a := hko z hz w (Ne.symm hne) hD.symm
      have a' := hko' z hz w (Ne.symm hne) hD.symm
      have := convex_lt (hs0 u) (hs1 u) a a'
      linarith
    · have hw : w ∈ D.over := by
        by_contra hw
        exact hw ((D.over_iff' w z (Ne.symm hne) hD.symm).2 hz)
      have a := hko w hw z hne hD
      have a' := hko' w hw z hne hD
      have := convex_lt (hs0 u) (hs1 u) a a'
      linarith
  have hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ => liftFamily k k' p.1 (Circle.exp p.2) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k (Circle.exp p.2)) := k.contDiff'.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k' (Circle.exp p.2)) :=
      k'.contDiff'.comp contDiff_snd
    have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => sin p.1 ^ 2) := (contDiff_sin.comp contDiff_fst).pow 2
    exact ((contDiff_const.sub hs).smul h1).add (hs.smul h2)
  have hd : ∀ u t, deriv (fun t => liftFamily k k' u (Circle.exp t)) t ≠ 0 := fun u t =>
    deriv_ne_zero_of_proj D
      ((hcd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (fun t => proj u _) t
  refine knotType_mk_eq_of_family (liftFamily k k') hinj hcd hd (a := 0) (b := π / 2)
    (fun z => ?_) (fun z => ?_)
  · simp [liftFamily]
  · simp [liftFamily]

/-- The rotation about the first axis of the circle `z ↦ (Re z, 0, Im z)`:
`z ↦ (Re z, Im z sin u, Im z cos u)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def rotationFamily (u : ℝ) (z : Circle) : ℝ³ :=
  !₂[(z : ℂ).re, (z : ℂ).im * sin u, (z : ℂ).im * cos u]

/-- Each member of the rotation family is injective.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rotationFamily_injective (u : ℝ) : Injective (rotationFamily u) := fun z w h => by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp only [rotationFamily, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have him : (z : ℂ).im = (w : ℂ).im := by
    linear_combination sin u * h1 + cos u * h2 - ((z : ℂ).im - (w : ℂ).im) * sin_sq_add_cos_sq u
  exact Circle.ext (Complex.ext h0 him)

/-- The rotation family is jointly smooth.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rotationFamily_contDiff :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => rotationFamily p.1 (Circle.exp p.2) := by
  simp only [rotationFamily, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- The members of the rotation family have nowhere-zero velocity.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rotationFamily_deriv_ne_zero (u t : ℝ) :
    deriv (fun t => rotationFamily u (Circle.exp t)) t ≠ 0 := by
  simp only [rotationFamily, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hd := (hasDerivAt_pi (φ := fun t => ![cos t, sin t * sin u, sin t * cos u])
    (φ' := ![-sin t, cos t * sin u, cos t * cos u])).2 fun i => by
      fin_cases i
      exacts [hasDerivAt_cos t, (hasDerivAt_sin t).mul_const _, (hasDerivAt_sin t).mul_const _]
  rw [show deriv (fun t => !₂[cos t, sin t * sin u, sin t * cos u]) t = _ from
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt
      |>.comp_hasDerivAt t hd).deriv]
  intro h
  have h0 : -sin t = 0 := congrArg (· 0) h
  have h1 : cos t * sin u = 0 := congrArg (· 1) h
  have h2 : cos t * cos u = 0 := congrArg (· 2) h
  have hc : cos t = 0 := by
    linear_combination sin u * h1 + cos u * h2 - cos t * sin_sq_add_cos_sq u
  have := sin_sq_add_cos_sq t
  rw [neg_eq_zero.1 h0, hc] at this
  norm_num at this

/-- The circle `z ↦ (Re z, 0, Im z)` in the plane `x₁ = 0`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def xzCircle : ParametrizedKnot :=
  familyKnot rotationFamily rotationFamily_injective rotationFamily_contDiff
    rotationFamily_deriv_ne_zero 0

/-- The values of `xzCircle`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem xzCircle_apply (z : Circle) : xzCircle z = !₂[(z : ℂ).re, 0, (z : ℂ).im] := by
  show rotationFamily 0 z = _
  simp [rotationFamily]

/-- The circle of the plane `x₁ = 0` is the unknot: a quarter turn about the first axis carries
it to the plane circle.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2; 1.2.4.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem mk_xzCircle : KnotType.mk xzCircle = KnotType.unknot :=
  knotType_mk_eq_of_family rotationFamily rotationFamily_injective rotationFamily_contDiff
    rotationFamily_deriv_ne_zero (a := 0) (b := π / 2) (fun _ => rfl) (fun z => by
      show rotationFamily (π / 2) z = ParametrizedKnot.standardCircle.toFun z
      simp [rotationFamily, ParametrizedKnot.standardCircle])

/-- Reparametrization by a rotation of the circle keeps the knot type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.1, p. 18.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem mk_eq_of_comp_mul {f g : ParametrizedKnot} (c : Circle) (h : ∀ z, g z = f (z * c)) :
    KnotType.mk f = KnotType.mk g := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective c
  have hφ : Circle.IsDiffeoOfDegree 1 (fun z => z * Circle.exp a) :=
    ⟨fun t => t + a, by fun_prop, fun t => by simp, fun t => by simp; ring,
      fun t => (Circle.exp_add t a).symm⟩
  have hr : ParametrizedKnot.Reparam 1 f g := ⟨_, hφ, funext fun z => h z⟩
  exact congrArg (Quot.mk _) (Quot.sound hr)

/-- The rotation of `ℝ³` about the third axis by the complex number `c` (a turn when `|c| = 1`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def rotC (c : ℂ) (x : ℝ³) : ℝ³ :=
  !₂[c.re * x 0 - c.im * x 1, c.im * x 0 + c.re * x 1, x 2]

/-- The coordinates of `rotC`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rotC_apply (c : ℂ) (x : ℝ³) :
    rotC c x 0 = c.re * x 0 - c.im * x 1 ∧ rotC c x 1 = c.im * x 0 + c.re * x 1 ∧
      rotC c x 2 = x 2 := by
  simp [rotC]

/-- A rotation by a unit complex number sends only `0` to `0`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rotC_eq_zero {c : ℂ} (hc : c.re * c.re + c.im * c.im = 1) {x : ℝ³} (h : rotC c x = 0) :
    x = 0 := by
  obtain ⟨h0, h1, h2⟩ := rotC_apply c x
  rw [h] at h0 h1 h2
  simp only [PiLp.zero_apply] at h0 h1 h2
  have e0 : x 0 = 0 := by linear_combination (-c.re) * h0 - c.im * h1 - x 0 * hc
  have e1 : x 1 = 0 := by linear_combination c.im * h0 - c.re * h1 - x 1 * hc
  ext i
  fin_cases i
  exacts [e0, e1, h2.symm]

/-- The rotation `rotC c` as a continuous linear map.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def rotCL (c : ℂ) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := rotC c
      map_add' := fun x y => by ext i; fin_cases i <;> simp [rotC] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [rotC] <;> ring }

/-- `rotCL c` is `rotC c`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rotCL_apply (c : ℂ) (x : ℝ³) : rotCL c x = rotC c x := rfl

/-- A knot turned about the third axis by `c` and reparametrized by the rotation `z ↦ z d` of the
circle: `z ↦ rotC c (f (z d))`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def rotReparam (f : ParametrizedKnot) (c d : Circle) : ParametrizedKnot where
  toFun z := rotC c (f (z * d))
  injective' z w h := by
    have h' : rotC c (f (z * d) - f (w * d)) = 0 := by
      rw [← rotCL_apply, map_sub]
      exact sub_eq_zero.2 h
    have hc : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    exact mul_right_cancel (f.injective' (sub_eq_zero.1 (rotC_eq_zero hc h')))
  contDiff' := by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective d
    simp only [← Circle.exp_add, ← rotCL_apply]
    exact (rotCL c).contDiff.comp (f.contDiff'.comp (contDiff_id.add contDiff_const))
  deriv_ne_zero' t := by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective d
    simp only [← Circle.exp_add, ← rotCL_apply]
    have hf : HasDerivAt (fun t => f (Circle.exp t)) (deriv (fun t => f (Circle.exp t)) (t + a))
        (t + a) := ((f.contDiff'.differentiable (by simp)) (t + a)).hasDerivAt
    have hd : HasDerivAt (fun t => rotCL c (f (Circle.exp (t + a))))
        (rotCL c (deriv (fun t => f (Circle.exp t)) (t + a))) t :=
      (rotCL c).hasFDerivAt.comp_hasDerivAt t (hf.comp_add_const t a)
    rw [hd.deriv, rotCL_apply]
    have hc : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    exact fun h => f.deriv_ne_zero' _ (rotC_eq_zero hc h)

/-- The rotation by `1` is the identity.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rotC_one (x : ℝ³) : rotC 1 x = x := by
  ext i; fin_cases i <;> simp [rotC]

/-- Turning about the third axis and rotating the parameter keep the knot type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem mk_rotReparam (f : ParametrizedKnot) (c d : Circle) :
    KnotType.mk (rotReparam f c d) = KnotType.mk f := by
  have h1 : KnotType.mk f = KnotType.mk (rotReparam f 1 d) :=
    mk_eq_of_comp_mul d fun z => by
      show rotC ((1 : Circle) : ℂ) (f (z * d)) = f (z * d)
      rw [Circle.coe_one, rotC_one]
  obtain ⟨a, rfl⟩ := Circle.exp_surjective c
  obtain ⟨b, rfl⟩ := Circle.exp_surjective d
  have hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      rotReparam f (Circle.exp p.1) (Circle.exp b) (Circle.exp p.2) := by
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f (Circle.exp (p.2 + b)) :=
      f.contDiff'.comp (contDiff_snd.add contDiff_const)
    have h0 := contDiff_euclidean.1 hf 0
    have h1 := contDiff_euclidean.1 hf 1
    have h2 := contDiff_euclidean.1 hf 2
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.1 := contDiff_cos.comp contDiff_fst
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.1 := contDiff_sin.comp contDiff_fst
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ => rotC (Circle.exp p.1) (f (Circle.exp p.2 *
        Circle.exp b)) 0
      simp only [← Circle.exp_add, rotC, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      exact (hc.mul h0).sub (hs.mul h1)
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ => rotC (Circle.exp p.1) (f (Circle.exp p.2 *
        Circle.exp b)) 1
      simp only [← Circle.exp_add, rotC, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      exact (hs.mul h0).add (hc.mul h1)
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ => rotC (Circle.exp p.1) (f (Circle.exp p.2 *
        Circle.exp b)) 2
      simp only [← Circle.exp_add, rotC]
      exact h2
  have h2 := knotType_mk_eq_of_family (fun u => rotReparam f (Circle.exp u) (Circle.exp b))
    (fun u => (rotReparam f (Circle.exp u) (Circle.exp b)).injective') hcd
    (fun u => (rotReparam f (Circle.exp u) (Circle.exp b)).deriv_ne_zero') (a := 0) (b := a)
    (f := rotReparam f 1 (Circle.exp b)) (g := rotReparam f (Circle.exp a) (Circle.exp b))
    (fun z => by rw [Circle.exp_zero]) (fun z => rfl)
  exact (h1.trans h2).symm

/-- The reflection `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)` as a continuous linear map.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def reflCL : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- The coordinates of the reflection.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem reflCL_apply (x : ℝ³) : reflCL x = !₂[x 0, x 1, -x 2] := rfl

/-- The reflection is injective.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2, p. 20.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem reflCL_injective : Injective reflCL := fun x y h => by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp only [reflCL_apply] at h0 h1 h2
  simp at h0 h1 h2
  ext i
  fin_cases i
  exacts [h0, h1, h2]

end DiagramLiftIsotopy
