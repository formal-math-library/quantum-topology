/-
The translates of the axis of a hyperbolic deck element in logarithmic lambda coordinates.
-/
import Canon.Lemmas.Teichmuller.Penner.Developed
import Canon.Lemmas.Teichmuller.Penner.WPHyperbolic
import Canon.Lemmas.Teichmuller.Penner.WPPeriod
import Canon.Lemmas.Teichmuller.Penner.WPVectors

/-!
# The axes of a deck element at every point

A deck element `g` whose holonomy is hyperbolic at every point has, for every vector system, an
axis; its translates are indexed by the cosets of the powers of `g`, and the set of cusps on the
left of each is the same at every point.  The cusps on the two sides are not linked, some edge
crosses the axis and is moved forward by `g`, and only finitely many translates separate two
cusps.

## Main definitions and statements

* `Teichmuller.Penner.AxisLeft`, `axisAt`, `axisSide`: the base side, the axes and their sides.
* `Teichmuller.Penner.exists_crossing`, `finite_separating`.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing UpperHalfPlane

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T}

/-- The cusp `c` lies to the left of the axis of the holonomy of `g`, tested at the origin. -/
def AxisLeft (T : FareySet.IdealTriangulation G p cusp ι) (B : BaseFace T)
    (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (c : C) : Prop :=
  0 < axisForm (axisMat (ρ g 0)) (logVec T B 0 c)

/-- The generator of a translate of the axis of `g`. -/
noncomputable def axisAt (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (y : ι → ℝ)
    (k : G ⧸ Subgroup.zpowers g) : Matrix (Fin 2) (Fin 2) ℝ :=
  ρ k.out y * axisMat (ρ g y) * (ρ k.out y).adjugate

/-- The cusps to the left of a translate of the axis of `g`. -/
def axisSide (T : FareySet.IdealTriangulation G p cusp ι) (B : BaseFace T)
    (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (k : G ⧸ Subgroup.zpowers g) (c : C) :
    Prop :=
  AxisLeft T B ρ g (k.out⁻¹ • c)

/-- The determinant of a product with a scalar. -/
theorem det_smul_left (t : ℝ) (u v : Fin 2 → ℝ) :
    det (of ![t • u, v]) = t * det (of ![u, v]) := by
  simp only [det_pair, Pi.smul_apply, smul_eq_mul]
  ring

/-- The determinant is linear in the second vector. -/
theorem det_smul_right (t : ℝ) (u v : Fin 2 → ℝ) :
    det (of ![u, t • v]) = t * det (of ![u, v]) := by
  simp only [det_pair, Pi.smul_apply, smul_eq_mul]
  ring

/-- Negation commutes with the adjugate of two-by-two matrices. -/
theorem adjugate_neg_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) : (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- The form of the generator is a multiple of the determinant of a vector and its image. -/
theorem axisForm_axisMat (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    axisForm (axisMat M) u = (M 0 0 + M 1 1) / |M 0 0 + M 1 1| /
      √((M 0 0 + M 1 1) ^ 2 - 4) * det (of ![u, M *ᵥ u]) := by
  simp only [axisForm, axisMat, smul_mulVec, sub_mulVec, one_mulVec, det_pair, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

/-- An eigenvalue of a unimodular matrix gives its trace. -/
theorem trace_eq_of_mulVec {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) {u : Fin 2 → ℝ}
    (hu : u ≠ 0) {t : ℝ} (h : M *ᵥ u = t • u) : (M 0 0 + M 1 1) * t = t ^ 2 + 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec_pair, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Matrix.det_fin_two] at hM
  by_contra hne
  have hne' : (M 0 0 + M 1 1) * t - t ^ 2 - 1 ≠ 0 := fun e => hne (by linarith)
  refine hu (funext fun i => ?_)
  fin_cases i
  · exact (mul_eq_zero.1 (show ((M 0 0 + M 1 1) * t - t ^ 2 - 1) * u 0 = 0 by
      linear_combination (t - M 1 1) * h0 + (M 0 1) * h1 + (u 0) * hM)).resolve_left hne'
  · exact (mul_eq_zero.1 (show ((M 0 0 + M 1 1) * t - t ^ 2 - 1) * u 1 = 0 by
      linear_combination (M 1 0) * h0 + (t - M 0 0) * h1 + (u 1) * hM)).resolve_left hne'

/-- Every vector is nonzero. -/
theorem logVec_ne_zero (y : ι → ℝ) (c : C) : logVec T B y c ≠ 0 := by
  intro h
  obtain ⟨-, e1, -, -⟩ := B.2
  replace e1 : T.IsEdge s(B.1.1, B.1.2.1) := e1
  obtain ⟨d, hd⟩ : ∃ d, d ≠ c := by
    by_cases hc : B.1.1 = c
    · exact ⟨B.1.2.1, fun e => e1.ne (hc.trans e.symm)⟩
    · exact ⟨B.1.1, hc⟩
  exact det_logVec_ne_zero (T := T) (B := B) y hd (by simp [det_pair, h])

variable [Fintype ι] {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))

include hsgn in
omit [Fintype ι] in
/-- The holonomy of a product is the product, up to sign. -/
theorem holonomy_mul (a b : G) (y : ι → ℝ) :
    ρ (a * b) y = ρ a y * ρ b y ∨ ρ (a * b) y = -(ρ a y * ρ b y) := by
  obtain ⟨-, e1, e2, e3⟩ := B.2
  replace e1 : T.IsEdge s(B.1.1, B.1.2.1) := e1
  replace e2 : T.IsEdge s(B.1.2.1, B.1.2.2) := e2
  replace e3 : T.IsEdge s(B.1.2.2, B.1.1) := e3
  have key : ∀ c, ρ (a * b) y *ᵥ logVec T B y c = (ρ a y * ρ b y) *ᵥ logVec T B y c ∨
      ρ (a * b) y *ᵥ logVec T B y c = -((ρ a y * ρ b y) *ᵥ logVec T B y c) := by
    intro c
    obtain ⟨s, hs, h1⟩ := hsgn (a * b) c
    obtain ⟨t, ht, h2⟩ := hsgn b c
    obtain ⟨r, hr, h3⟩ := hsgn a (b • c)
    have h := h1 y
    rw [mul_smul, h3 y, h2 y, mulVec_smul, mulVec_mulVec, smul_smul] at h
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h' : ρ (a * b) y *ᵥ logVec T B y c =
        (s * (r * t)) • ((ρ a y * ρ b y) *ᵥ logVec T B y c) := by
      rw [mul_smul, h, smul_smul, hss, one_smul]
    have hq : s * (r * t) = 1 ∨ s * (r * t) = -1 := by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num
    rcases hq with hq | hq
    · exact Or.inl (by rw [h', hq, one_smul])
    · exact Or.inr (by rw [h', hq, neg_one_smul])
  exact eq_or_eq_neg_of_mulVec (det_logVec_ne_zero y e1.ne) (det_logVec_ne_zero y e3.ne.symm)
    (det_logVec_ne_zero y e2.ne) (key _) (key _) (key _)

include hdet hsgn in
omit [Fintype ι] in
/-- The generator of a conjugate element. -/
theorem axisMat_holonomy_conj (h g g' : G) (hg : g' * h = h * g) (y : ι → ℝ) :
    axisMat (ρ g' y) = ρ h y * axisMat (ρ g y) * (ρ h y).adjugate := by
  rw [← axisMat_conj (hdet h y)]
  have e1 := holonomy_mul hsgn g' h y
  have e2 := holonomy_mul hsgn h g y
  rw [hg] at e1
  have hcancel : ρ g' y * ρ h y * (ρ h y).adjugate = ρ g' y := by
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1] at e2
  · rw [← e2, hcancel]
  · rw [← axisMat_neg (ρ g' y), eq_comm, ← hcancel, e2, Matrix.neg_mul, neg_neg]
  · rw [← axisMat_neg (ρ g' y), ← e2, Matrix.neg_mul, hcancel]
  · rw [← neg_inj.1 e2, hcancel]

variable {g : G} (hyp : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|)

include hdet hsgn hyp

omit [Fintype ι] in
/-- A hyperbolic element moves every cusp. -/
theorem smul_ne_of_hyperbolic (c : C) : g • c ≠ c := by
  intro he
  obtain ⟨s, hs, h⟩ := hsgn g c
  have h0 := h 0
  rw [he] at h0
  have ht : ρ g 0 *ᵥ logVec T B 0 c = s • logVec T B 0 c := by
    conv_rhs => rw [h0, smul_smul]
    rcases hs with rfl | rfl <;> simp
  have htr := trace_eq_of_mulVec (hdet g 0) (logVec_ne_zero 0 c) ht
  have := hyp 0
  rcases hs with rfl | rfl <;> rcases abs_cases (ρ g 0 0 0 + ρ g 0 1 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    nlinarith

omit [Fintype ι] in
/-- The form does not vanish at a cusp. -/
theorem axisForm_ne_zero (y : ι → ℝ) (c : C) : axisForm (axisMat (ρ g y)) (logVec T B y c) ≠ 0 := by
  have hne := smul_ne_of_hyperbolic hdet hsgn hyp c
  obtain ⟨s, hs, h⟩ := hsgn g c
  have hd := det_logVec_ne_zero (T := T) (B := B) y hne.symm
  rw [h y] at hd
  rw [axisForm_axisMat]
  have h2 : 0 < |ρ g y 0 0 + ρ g y 1 1| := by linarith [hyp y]
  have h4 : 0 < (ρ g y 0 0 + ρ g y 1 1) ^ 2 - 4 := by
    nlinarith [sq_abs (ρ g y 0 0 + ρ g y 1 1), hyp y]
  refine mul_ne_zero (div_ne_zero (div_ne_zero (abs_pos.1 h2) h2.ne') (Real.sqrt_pos.2 h4).ne')
    fun h0 => hd ?_
  simp only [det_pair, Pi.smul_apply, smul_eq_mul] at h0 ⊢
  linear_combination s * h0

variable (hsm : ∀ g i j, Continuous fun y => ρ g y i j)
include hsm

/-- The side of a cusp is the same at every point. -/
theorem axisLeft_iff (y : ι → ℝ) (c : C) :
    AxisLeft T B ρ g c ↔ 0 < axisForm (axisMat (ρ g y)) (logVec T B y c) := by
  have hcont : Continuous fun y => axisForm (axisMat (ρ g y)) (logVec T B y c) := by
    simp only [axisForm_axisMat, det_pair, mulVec_pair]
    have hc := fun i => (contDiff_logVec (T := T) (B := B) c i).continuous
    have hne : ∀ y, |ρ g y 0 0 + ρ g y 1 1| ≠ 0 := fun y => by linarith [hyp y]
    have hne' : ∀ y, √((ρ g y 0 0 + ρ g y 1 1) ^ 2 - 4) ≠ 0 := fun y => by
      refine (Real.sqrt_pos.2 ?_).ne'
      nlinarith [sq_abs (ρ g y 0 0 + ρ g y 1 1), hyp y]
    have htr : Continuous fun y => ρ g y 0 0 + ρ g y 1 1 := (hsm g 0 0).add (hsm g 1 1)
    refine ((htr.div htr.abs hne).div ((htr.pow 2).sub continuous_const).sqrt hne').mul ?_
    fun_prop
  have h := mul_pos_of_forall_ne_zero hcont (fun y => axisForm_ne_zero hdet hsgn hyp y c) 0 y
  exact pos_iff_pos_of_mul_pos h

omit hsm hyp [Fintype ι] in
/-- The axes move with the deck group. -/
theorem axisAt_smul (y : ι → ℝ) (h : G) (k : G ⧸ Subgroup.zpowers g) :
    axisAt ρ g y (h • k) = ρ h y * axisAt ρ g y k * (ρ h y).adjugate := by
  obtain ⟨z, hz⟩ : ∃ z ∈ Subgroup.zpowers g, (h • k).out = h * k.out * z := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g) (h * k.out)
    refine ⟨z, z.2, ?_⟩
    rw [← hz]
    congr 1
    conv_lhs => rw [← QuotientGroup.out_eq' k]
    rfl
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz.1
  have hm : g * g ^ m = g ^ m * g := ((Commute.refl g).zpow_right m).eq
  have hfix := axisMat_holonomy_conj hdet hsgn (g ^ m) g g hm y
  simp only [axisAt]
  rw [hz.2]
  rcases holonomy_mul hsgn (h * k.out) (g ^ m) y with e | e <;>
    rcases holonomy_mul hsgn h k.out y with e' | e' <;>
    simp only [e, e', Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.adjugate_mul_distrib,
      adjugate_neg_fin_two] <;>
    (conv_rhs => rw [hfix]) <;>
    simp only [Matrix.mul_assoc]

omit hsm hyp [Fintype ι] in
/-- The side is kept by the powers of the element. -/
theorem axisLeft_zpow_smul (m : ℤ) (c : C) :
    AxisLeft T B ρ g (g ^ m • c) ↔ AxisLeft T B ρ g c := by
  obtain ⟨s, hs, h⟩ := hsgn (g ^ m) c
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfix := axisMat_holonomy_conj hdet hsgn (g ^ m) g g ((Commute.refl g).zpow_right m).eq 0
  rw [AxisLeft, h 0]
  conv_lhs => rw [hfix, axisForm_conj (hdet _ 0) _ _ hss]
  rfl

omit hsm hyp [Fintype ι] in
/-- The sides move with the deck group. -/
theorem axisSide_smul (h : G) (k : G ⧸ Subgroup.zpowers g) (c : C) :
    axisSide T B ρ g (h • k) (h • c) ↔ axisSide T B ρ g k c := by
  obtain ⟨z, hz⟩ : ∃ z ∈ Subgroup.zpowers g, (h • k).out = h * k.out * z := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g) (h * k.out)
    refine ⟨z, z.2, ?_⟩
    rw [← hz]
    congr 1
    conv_lhs => rw [← QuotientGroup.out_eq' k]
    rfl
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz.1
  simp only [axisSide]
  rw [hz.2, _root_.mul_inv_rev, _root_.mul_inv_rev, mul_smul, mul_smul, inv_smul_smul, ← _root_.zpow_neg,
    axisLeft_zpow_smul hdet hsgn]

/-- The sides are read by the forms of the axes at every point. -/
theorem axisSide_iff (y : ι → ℝ) (k : G ⧸ Subgroup.zpowers g) (c : C) :
    axisSide T B ρ g k c ↔ 0 < axisForm (axisAt ρ g y k) (logVec T B y c) := by
  rw [axisSide, axisLeft_iff hdet hsgn hyp hsm y]
  obtain ⟨s, hs, h⟩ := hsgn k.out (k.out⁻¹ • c)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h' := h y
  rw [smul_inv_smul] at h'
  rw [h', axisAt, axisForm_conj (hdet _ _) _ _ hss]

omit hsm [Fintype ι] in
/-- The cusps on the two sides of the axis are not linked. -/
theorem not_crosses_axisLeft {a b x y : C} (ha : AxisLeft T B ρ g a) (hb : AxisLeft T B ρ g b)
    (hx : ¬ AxisLeft T B ρ g x) (hy : ¬ AxisLeft T B ρ g y) : ¬ Crosses s(a, b) s(x, y) := by
  intro hc
  have hneg : ∀ {z}, ¬ AxisLeft T B ρ g z → axisForm (axisMat (ρ g 0)) (logVec T B 0 z) < 0 :=
    fun hz => lt_of_le_of_ne (not_lt.1 hz) (axisForm_ne_zero hdet hsgn hyp 0 _)
  set u := logVec T B (0 : ι → ℝ)
  have hnl := not_linked (axisMat_trace _) ha hb (hneg hx) (hneg hy)
  have hor : sbtw a x b ∧ sbtw b y a ∨ sbtw a y b ∧ sbtw b x a := crosses_iff.1 hc
  have sw : ∀ p q : C, det (of ![u q, u p]) = -det (of ![u p, u q]) := fun p q => by
    simp only [det_pair]; ring
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have p1 := det_logVec_pos (T := T) (B := B) 0 h1
    have p2 := det_logVec_pos (T := T) (B := B) 0 h2
    have e := mul_pos p1 p2
    change 0 < det (of ![u a, u x]) * det (of ![u x, u b]) * det (of ![u b, u a]) *
      (det (of ![u b, u y]) * det (of ![u y, u a]) * det (of ![u a, u b])) at e
    rw [sw a b, sw y b, sw a y] at e
    nlinarith [mul_nonneg hnl (sq_nonneg (det (of ![u a, u b])))]
  · have p1 := det_logVec_pos (T := T) (B := B) 0 h1
    have p2 := det_logVec_pos (T := T) (B := B) 0 h2
    have e := mul_pos p1 p2
    change 0 < det (of ![u a, u y]) * det (of ![u y, u b]) * det (of ![u b, u a]) *
      (det (of ![u b, u x]) * det (of ![u x, u a]) * det (of ![u a, u b])) at e
    rw [sw a b, sw x b, sw a x] at e
    nlinarith [mul_nonneg hnl (sq_nonneg (det (of ![u a, u b])))]

omit hdet hsgn hsm hyp [Fintype ι] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] in
/-- A point and a triangle about it: the value of a form at the point is a positive combination
of its values at the vertices. -/
theorem horoSide_combination (z : ℍ) (u v w : ℝ × ℝ) (a b c : ℝ) :
    vecDet3 u v w * ((c * (z.re ^ 2 + z.im ^ 2) + a * z.re + b) / z.im) =
      -(horoSide z u v * (c * w.1 ^ 2 + a * (w.1 * w.2) + b * w.2 ^ 2) +
        horoSide z v w * (c * u.1 ^ 2 + a * (u.1 * u.2) + b * u.2 ^ 2) +
        horoSide z w u * (c * v.1 ^ 2 + a * (v.1 * v.2) + b * v.2 ^ 2)) := by
  have := z.im_pos.ne'
  simp only [vecDet3, horoSide, horoPair, vecDet]
  field_simp
  ring

omit hsm [Fintype ι] in
/-- **Some edge crosses the axis and is moved forward.** -/
theorem exists_crossing (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) :
    ∃ e : C × C, T.IsCutCrossing {c | AxisLeft T B ρ g c} e ∧ IsAhead e (g • e) := by
  classical
  have := T.isFareyAction
  obtain ⟨ε, c₀, s₀, hε, hs₀, hsc, -, hA2, hdec⟩ := exists_hyperbolic_decomp (hdet g 0) (hyp 0)
  set A := axisMat (ρ g (0 : ι → ℝ))
  have hA := axisMat_trace (ρ g (0 : ι → ℝ))
  -- a point of the axis
  obtain ⟨z, hz⟩ : ∃ z : ℍ, A 1 0 * (z.re ^ 2 + z.im ^ 2) + (A 1 1 - A 0 0) * z.re + -A 0 1 = 0 := by
    have hA' : A 1 1 = -A 0 0 := by linear_combination hA
    rw [Matrix.det_fin_two, hA'] at hA2
    by_cases h10 : A 1 0 = 0
    · have h00 : A 0 0 ≠ 0 := fun h => by rw [h10, h] at hA2; norm_num at hA2
      refine ⟨⟨⟨-A 0 1 / (2 * A 0 0), 1⟩, one_pos⟩, ?_⟩
      show A 1 0 * _ + (A 1 1 - A 0 0) * (-A 0 1 / (2 * A 0 0)) + -A 0 1 = 0
      rw [h10, hA']
      field_simp
      ring
    · refine ⟨⟨⟨A 0 0 / A 1 0, 1 / (2 * |A 1 0|)⟩, by positivity⟩, ?_⟩
      show A 1 0 * ((A 0 0 / A 1 0) ^ 2 + (1 / (2 * |A 1 0|)) ^ 2) +
        (A 1 1 - A 0 0) * (A 0 0 / A 1 0) + -A 0 1 = 0
      rw [div_pow 1, mul_pow, sq_abs, hA']
      field_simp
      linear_combination hA2
  set lam := fun i : ι => Real.exp ((0 : ι → ℝ) i)
  set u := pennerVec T lam B
  have hlam : ∀ i, 0 < lam i := fun i => Real.exp_pos _
  have hu := fun a b c => vecDet3_pennerVec_pos T hlam B (a := a) (b := b) (c := c)
  have hone : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| = 1 := fun a b he => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 he
    rw [abs_vecDet_pennerVec T hlam B hin hi]
    simp [lam]
  obtain ⟨a, b, c, hcor, s1, s2, s3⟩ := exists_corner_horoSide_nonpos (T := T) (u := u) hin hu
    one_pos (fun a b h => (hone a b h).ge) (fun a b h => (hone a b h).le) z
  obtain ⟨ho, e1, e2, e3⟩ := hcor
  have hD : 0 < vecDet3 (u a) (u b) (u c) := hu a c b (T.isEdge_comm.1 e3) ho
  have hq : ∀ d, axisForm A (logVec T B 0 d) =
      A 1 0 * (u d).1 ^ 2 + (A 1 1 - A 0 0) * ((u d).1 * (u d).2) + -A 0 1 * (u d).2 ^ 2 := by
    intro d
    simp only [axisForm, det_pair, mulVec_pair, logVec, u, lam, cons_val_zero, cons_val_one,
      cons_val_fin_one]
    ring
  have hid := horoSide_combination z (u a) (u b) (u c) (A 1 1 - A 0 0) (-A 0 1) (A 1 0)
  rw [hz, zero_div, mul_zero, ← hq, ← hq, ← hq] at hid
  have hpos := horoSide_combination z (u a) (u b) (u c) 0 1 1
  have hne : ∀ d, 0 < 1 * (u d).1 ^ 2 + 0 * ((u d).1 * (u d).2) + 1 * (u d).2 ^ 2 := fun d => by
    rcases eq_or_ne (u d).2 0 with h | h
    · have h1 : (u d).1 ≠ 0 := fun h1 => logVec_ne_zero (T := T) (B := B) 0 d (funext fun i => by
        fin_cases i
        · exact h1
        · exact h)
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u d).1]
  have hlhs : 0 < vecDet3 (u a) (u b) (u c) * ((1 * (z.re ^ 2 + z.im ^ 2) + 0 * z.re + 1) / z.im) :=
    mul_pos hD (div_pos (by nlinarith [sq_nonneg z.re, sq_nonneg z.im]) z.im_pos)
  rw [hpos] at hlhs
  have hneg : ∀ {d}, ¬ AxisLeft T B ρ g d → axisForm A (logVec T B 0 d) < 0 :=
    fun hz => lt_of_le_of_ne (not_lt.1 hz) (axisForm_ne_zero hdet hsgn hyp 0 _)
  have hmix : ¬((0 < axisForm A (logVec T B 0 a) ∧ 0 < axisForm A (logVec T B 0 b) ∧
      0 < axisForm A (logVec T B 0 c)) ∨ (axisForm A (logVec T B 0 a) < 0 ∧
      axisForm A (logVec T B 0 b) < 0 ∧ axisForm A (logVec T B 0 c) < 0)) := by
    generalize axisForm A (logVec T B 0 a) = qa at hid ⊢
    generalize axisForm A (logVec T B 0 b) = qb at hid ⊢
    generalize axisForm A (logVec T B 0 c) = qc at hid ⊢
    generalize horoSide z (u a) (u b) = S₁ at hid hlhs s1
    generalize horoSide z (u b) (u c) = S₂ at hid hlhs s2
    generalize horoSide z (u c) (u a) = S₃ at hid hlhs s3
    have hsum : S₁ * qc + S₂ * qa + S₃ * qb = 0 := by linarith
    rintro (⟨pa, pb, pc⟩ | ⟨pa, pb, pc⟩)
    · have m1 := mul_nonpos_of_nonpos_of_nonneg s1 pc.le
      have m2 := mul_nonpos_of_nonpos_of_nonneg s2 pa.le
      have m3 := mul_nonpos_of_nonpos_of_nonneg s3 pb.le
      have z1 : S₁ = 0 := (mul_eq_zero.1 (by linarith)).resolve_right pc.ne'
      have z2 : S₂ = 0 := (mul_eq_zero.1 (by linarith)).resolve_right pa.ne'
      have z3 : S₃ = 0 := (mul_eq_zero.1 (by linarith)).resolve_right pb.ne'
      rw [z1, z2, z3] at hlhs
      simp at hlhs
    · have m1 := mul_nonneg_of_nonpos_of_nonpos s1 pc.le
      have m2 := mul_nonneg_of_nonpos_of_nonpos s2 pa.le
      have m3 := mul_nonneg_of_nonpos_of_nonpos s3 pb.le
      have z1 : S₁ = 0 := (mul_eq_zero.1 (by linarith)).resolve_right pc.ne
      have z2 : S₂ = 0 := (mul_eq_zero.1 (by linarith)).resolve_right pa.ne
      have z3 : S₃ = 0 := (mul_eq_zero.1 (by linarith)).resolve_right pb.ne
      rw [z1, z2, z3] at hlhs
      simp at hlhs
  have key : ∃ l r, T.IsEdge s(l, r) ∧ AxisLeft T B ρ g l ∧ ¬ AxisLeft T B ρ g r := by
    by_cases la : AxisLeft T B ρ g a <;> by_cases lb : AxisLeft T B ρ g b
    · refine ⟨a, c, T.isEdge_comm.1 e3, la, fun lc => hmix (Or.inl ⟨la, lb, lc⟩)⟩
    · exact ⟨a, b, e1, la, lb⟩
    · exact ⟨b, a, T.isEdge_comm.1 e1, lb, la⟩
    · exact ⟨c, a, e3, by_contra fun lc => hmix (Or.inr ⟨hneg la, hneg lb, hneg lc⟩), la⟩
  obtain ⟨l, r, he, hl, hr⟩ := key
  refine ⟨(l, r), ⟨hl, hr, he⟩, ?_⟩
  have himg : ∀ d, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      logVec T B 0 (g • d) = t • ((c₀ • 1 + (2 * s₀) • A) *ᵥ logVec T B 0 d) := fun d => by
    obtain ⟨t, ht, h⟩ := hsgn g d
    refine ⟨t * ε, by rcases ht with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num, ?_⟩
    rw [h 0, ← hdec, smul_mulVec, smul_smul, mul_assoc]
    rcases hε with rfl | rfl <;> norm_num
  have sq_one : ∀ {t : ℝ}, t = 1 ∨ t = -1 → t * t = 1 := by rintro t (rfl | rfl) <;> norm_num
  constructor <;> intro hsb <;> have hp := det_logVec_pos (T := T) (B := B) 0 hsb
  · obtain ⟨t, ht, h⟩ := himg l
    have hlt := det3_mulVec_neg_left hA hA2 hs₀ hsc hl (hneg hr)
    change 0 < det (of ![logVec T B 0 l, logVec T B 0 (g • l)]) *
      det (of ![logVec T B 0 (g • l), logVec T B 0 r]) * det (of ![logVec T B 0 r, logVec T B 0 l]) at hp
    rw [h, det_smul_left, det_smul_right] at hp
    nlinarith [sq_one ht]
  · obtain ⟨t, ht, h⟩ := himg r
    have hlt := det3_mulVec_neg_right hA hA2 hs₀ hsc hl (hneg hr)
    change 0 < det (of ![logVec T B 0 l, logVec T B 0 (g • r)]) *
      det (of ![logVec T B 0 (g • r), logVec T B 0 r]) * det (of ![logVec T B 0 r, logVec T B 0 l]) at hp
    rw [h, det_smul_left, det_smul_right] at hp
    nlinarith [sq_one ht]

omit hdet hsgn hsm hyp [Fintype ι] in
/-- Any two cusps are joined by a path of edges. -/
theorem reflTransGen_isEdge (T : FareySet.IdealTriangulation G p cusp ι) (a b : C) :
    Relation.ReflTransGen (fun x y => T.IsEdge s(x, y)) a b := by
  induction hn : {t : Sym2 C | (T.label t).isSome ∧ Crosses s(a, b) t}.ncard using
    Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases he : T.IsEdge s(a, b)
    · exact .single he
    by_cases hab : a = b
    · exact hab ▸ .refl
    obtain ⟨x, y, hx, hy, hxy, hax, hay⟩ := T.exists_first_crossed hab he
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    refine .head hax (ih _ (hn ▸ Set.ncard_lt_ncard ?_ (T.finite_crosses _)) x b rfl)
    refine (Set.ssubset_iff_of_subset ?_).mpr
      ⟨s(x, y), ⟨hxy, crosses_iff.2 (Or.inl ⟨hx, hy⟩)⟩, fun ht =>
        not_crosses_of_mem (Sym2.mem_mk_left x b) (Sym2.mem_mk_left x y) ht.2⟩
    intro t
    induction t using Sym2.ind with
    | _ r r' =>
      rintro ⟨ht, hc⟩
      have n1 := T.not_crosses _ _ ht hax
      have n2 := T.not_crosses _ _ ht hxy
      refine ⟨ht, ?_⟩
      have := hbot x; have := hbot y; have := hbot b; have := hbot r; have := hbot r'
      simp only [crosses_iff, hL] at hc n1 n2 hx hy ⊢
      grind

omit hsm [Fintype ι] in
/-- **Only finitely many translates of the axis separate two cusps.** -/
theorem finite_separating (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) (x y : C) :
    {k : G ⧸ Subgroup.zpowers g |
      ¬(axisSide T B ρ g k x ↔ axisSide T B ρ g k y)}.Finite := by
  classical
  have := T.isFareyAction
  have hg1 : g ≠ 1 := fun h =>
    smul_ne_of_hyperbolic hdet hsgn hyp B.1.1 (by rw [h, one_smul])
  obtain ⟨e₀, he₀, hfwd⟩ := exists_crossing hdet hsgn hyp hin
  have hg : ∀ c, g • c ∈ {c | AxisLeft T B ρ g c} ↔ c ∈ {c | AxisLeft T B ρ g c} := fun c => by
    simpa using axisLeft_zpow_smul hdet hsgn (g := g) 1 c
  obtain ⟨N, e, -, hc, -, -, hall, -⟩ := exists_period hin
    (fun a ha b hb x hx y hy => not_crosses_axisLeft hdet hsgn hyp ha hb hx hy) hg1 hg he₀ hfwd
  induction reflTransGen_isEdge T x y with
  | refl => simp
  | @tail b c _ hbc ih =>
    refine (ih.union (?_ : Set.Finite {k : G ⧸ Subgroup.zpowers g |
      ¬(axisSide T B ρ g k b ↔ axisSide T B ρ g k c)})).subset fun k hk => ?_
    swap
    · simp only [Set.mem_union, Set.mem_ofPred_eq] at hk ⊢
      tauto
    let good : Fin N × Bool → G ⧸ Subgroup.zpowers g → Prop := fun q k => ∃ h : G,
      (h : G ⧸ Subgroup.zpowers g) = k ∧ h • e q.1 = if q.2 then (b, c) else (c, b)
    have huniq : ∀ q k k', good q k → good q k' → k = k' := by
      rintro q k k' ⟨h, rfl, hh⟩ ⟨h', rfl, hh'⟩
      have he := hh.trans hh'.symm
      have : h'⁻¹ * h = 1 := T.eq_one_of_smul_eq _ _ _ (hc q.1).2.2.ne
        (by rw [mul_smul, inv_smul_eq_iff]; exact congrArg Prod.fst he)
        (by rw [mul_smul, inv_smul_eq_iff]; exact congrArg Prod.snd he)
      rw [inv_mul_eq_one.1 this]
    have hfinq : ∀ q, {k | good q k}.Finite := fun q =>
      Set.Subsingleton.finite fun k hk k' hk' => huniq q k k' hk hk'
    refine (Set.finite_iUnion hfinq).subset fun k hk => Set.mem_iUnion.2 ?_
    set h := k.out
    obtain ⟨f, hf, hfq⟩ : ∃ f, T.IsCutCrossing {c | AxisLeft T B ρ g c} f ∧
        ((h • f.1, h • f.2) = (b, c) ∨ (h • f.1, h • f.2) = (c, b)) := by
      have he : T.IsEdge s(h⁻¹ • b, h⁻¹ • c) := (T.isEdge_smul_iff _).2 hbc
      simp only [Set.mem_ofPred_eq, axisSide] at hk
      by_cases hb : AxisLeft T B ρ g (h⁻¹ • b)
      · exact ⟨(h⁻¹ • b, h⁻¹ • c), ⟨hb, fun hc' => hk ⟨fun _ => hc', fun _ => hb⟩, he⟩,
          Or.inl (by simp)⟩
      · exact ⟨(h⁻¹ • c, h⁻¹ • b), ⟨Classical.byContradiction fun hc' =>
          hk ⟨fun x => absurd x hb, fun x => absurd x hc'⟩, hb, T.isEdge_comm.1 he⟩,
          Or.inr (by simp)⟩
    obtain ⟨j, hj, m, rfl⟩ := hall f hf
    have hk' : ((h * g ^ m : G) : G ⧸ Subgroup.zpowers g) = k := by
      conv_rhs => rw [← QuotientGroup.out_eq' k]
      exact QuotientGroup.mk_mul_of_mem h (zpow_mem (Subgroup.mem_zpowers g) m)
    rcases hfq with hfq | hfq
    · exact ⟨(⟨j, hj⟩, true), h * g ^ m, hk', by rw [mul_smul]; exact hfq⟩
    · exact ⟨(⟨j, hj⟩, false), h * g ^ m, hk', by rw [mul_smul]; exact hfq⟩

end Teichmuller.Penner
