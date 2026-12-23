/-
Two height functions on the solid torus, and their level surfaces.
-/
import Canon.Lemmas.Manifold3.DiameterParallel
import Canon.Lemmas.Published5.TorusKnotLevels.Heights

/-!
# Two height functions on the solid torus

The real part of the first coordinate of `D² × S¹` vanishes on an annulus, and the imaginary part of
the second on two meridian discs.  The annulus meets each disc in a diameter, an arc that leads from
one boundary circle of the annulus to the other but cuts a half disc from the disc.

## Main definitions and results

* `Published5.SolidTorusLevels.diameterHeight`, `Published5.SolidTorusLevels.discHeight`: the two
  functions.
* `Published5.SolidTorusLevels.exists_chart`: near each point the two surfaces are coordinate
  planes.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.SolidTorusLevels

/-- The solid torus. -/
abbrev SolidTorus : Type := closedBall (0 : ℂ) 1 × Circle

/-- The real part of the first coordinate. -/
def diameterHeight : C(SolidTorus, ℝ) := ⟨fun p => (p.1 : ℂ).re, by fun_prop⟩

/-- The imaginary part of the second coordinate. -/
def discHeight : C(SolidTorus, ℝ) := ⟨fun p => (p.2 : ℂ).im, by fun_prop⟩

/-- The solid torus as a part of `ℂ × S¹`. -/
def thick : SolidTorus ≃ₜ {q : ℂ × Circle | ‖q.1‖ ≤ 1} where
  toFun p := ⟨(p.1, p.2), mem_closedBall_zero_iff.1 p.1.2⟩
  invFun q := (⟨q.1.1, mem_closedBall_zero_iff.2 q.2⟩, q.1.2)
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The point with the negative logarithm `q.1` of the radius and the angles `q.2`. -/
def polar (q : ℝ × ℝ × ℝ) : ℂ × Circle :=
  (Complex.exp ((-q.1 : ℝ) + (q.2.1 : ℝ) * Complex.I), Circle.exp q.2.2)

theorem norm_polar (q : ℝ × ℝ × ℝ) : ‖(polar q).1‖ = Real.exp (-q.1) := by
  rw [polar, Complex.norm_exp]
  simp

/-- Charts of the solid torus off its core come from the coordinates of `ℝ³` in which the negative
logarithm of the radius is nonnegative at the points with nonnegative first coordinate. -/
theorem exists_chart_polar (B : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hB : ∀ q ∈ U, 0 ≤ (B q).1 ↔ 0 ≤ q.1) {q₀ : ℝ × ℝ × ℝ} (hq₀ : q₀ ∈ U)
    {x : {q : ℂ × Circle | ‖q.1‖ ≤ 1}} (hx : (x : ℂ × Circle) = polar (B q₀)) :
    ∃ Φ : OpenPartialHomeomorph {q : ℂ × Circle | ‖q.1‖ ≤ 1} (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, ∃ q ∈ U, (y : ℂ × Circle) = polar (B q) ∧ (Φ y).1 = vector q := by
  obtain ⟨e₁, h₁, he₁⟩ := isLocalHomeomorph_exp ((-(B q₀).1 : ℝ) + ((B q₀).2.1 : ℝ) * Complex.I)
  obtain ⟨e₂, h₂, he₂⟩ := isLocalHomeomorph_circleExp (B q₀).2.2
  let C : ℝ × ℝ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (((-q.1 : ℝ) : ℂ) + ((q.2.1 : ℝ) : ℂ) * Complex.I, q.2.2)
      invFun := fun q => (-q.1.re, q.1.im, q.2)
      left_inv := fun q => by simp
      right_inv := fun q => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let E := ((B.trans C).toOpenPartialHomeomorph.trans (e₁.prod e₂)).restrOpen U hU
  have hE : ∀ q, E q = polar (B q) := fun q => by
    show (e₁ _, e₂ _) = _
    rw [← he₁, ← he₂]
    rfl
  have hA : ∀ q ∈ E.source, E q ∈ {q : ℂ × Circle | ‖q.1‖ ≤ 1} ↔ 0 ≤ q.1 := fun q hq => by
    rw [← hB q hq.2, hE]
    show ‖(polar (B q)).1‖ ≤ 1 ↔ _
    rw [norm_polar, Real.exp_le_one_iff, neg_nonpos]
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_halfSpace_chart E hA (a := x) (by
    rw [hx, ← hE]
    exact E.map_source ⟨⟨mem_univ _, h₁, h₂⟩, hq₀⟩)
  refine ⟨Φ, hΦ, fun y hy => ?_⟩
  obtain ⟨q, hq, hqy, hv⟩ := hΦ' y hy
  exact ⟨q, hq.2, by rw [← hqy, hE], hv⟩

/-- A chart of the solid torus at an interior point: the coordinates are those of the disc and an
angle. -/
theorem exists_chart_interior (d : ℂ) (β : ℝ) (hd : ‖d‖ < 1) {x : {q : ℂ × Circle | ‖q.1‖ ≤ 1}}
    (hx : (x : ℂ × Circle) = (d, Circle.exp β)) :
    ∃ Φ : OpenPartialHomeomorph {q : ℂ × Circle | ‖q.1‖ ≤ 1} (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, ∃ t a b : ℝ, |b| < 1 ∧
        (y : ℂ × Circle) = (d + a + (t - 1 : ℝ) * Complex.I, Circle.exp (β + b)) ∧
        (Φ y).1 = vector (t, a, b) := by
  obtain ⟨e₂, h₂, he₂⟩ := isLocalHomeomorph_circleExp β
  let B : ℝ × ℝ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (d + (q.2.1 : ℂ) + ((q.1 - 1 : ℝ) : ℂ) * Complex.I, β + q.2.2)
      invFun := fun q => ((q.1 - d).im + 1, (q.1 - d).re, q.2 - β)
      left_inv := fun q => by simp
      right_inv := fun q => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let U : Set (ℝ × ℝ × ℝ) := {q | ‖(B q).1‖ < 1} ∩ {q | |q.2.2| < 1} ∩ {q | 0 < q.1}
  have hU : IsOpen U :=
    ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt continuous_const (by fun_prop))
  let E := (B.toOpenPartialHomeomorph.trans ((OpenPartialHomeomorph.refl ℂ).prod e₂)).restrOpen U hU
  have hE : ∀ q, E q = (d + (q.2.1 : ℂ) + ((q.1 - 1 : ℝ) : ℂ) * Complex.I,
      Circle.exp (β + q.2.2)) := fun q => by
    show (_, e₂ _) = _
    rw [← he₂]
    rfl
  have hA : ∀ q ∈ E.source, E q ∈ {q : ℂ × Circle | ‖q.1‖ ≤ 1} ↔ 0 ≤ q.1 := fun q hq =>
    iff_of_true (show ‖(B q).1‖ ≤ 1 from le_of_lt hq.2.1.1) (le_of_lt hq.2.2)
  have h0 : (1, 0, 0) ∈ E.source := by
    refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ⟨?_, show |(0 : ℝ)| < 1 by simp⟩,
      show (0 : ℝ) < 1 from one_pos⟩
    · show β + 0 ∈ e₂.source
      simpa using h₂
    · show ‖d + ((0 : ℝ) : ℂ) + ((1 - 1 : ℝ) : ℂ) * Complex.I‖ < 1
      simpa using hd
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_halfSpace_chart E hA (a := x) (by
    have h1 : (x : ℂ × Circle) = E (1, 0, 0) := by rw [hE, hx]; simp
    rw [h1]
    exact E.map_source h0)
  refine ⟨Φ, hΦ, fun y hy => ?_⟩
  obtain ⟨q, hq, hqy, hv⟩ := hΦ' y hy
  exact ⟨q.1, q.2.1, q.2.2, hq.2.1.2, by rw [← hqy, hE], hv⟩

theorem cos_add_eq_zero_iff {ψ a : ℝ} (hψ : Real.cos ψ = 0) (ha : |a| < 1) :
    Real.cos (ψ + a) = 0 ↔ a = 0 := by
  rw [← Real.sin_add_pi_div_two] at hψ ⊢
  rw [add_right_comm]
  exact TorusKnotLevels.sin_add_eq_zero_iff hψ ha

theorem re_exp_eq_zero_iff (r a : ℝ) :
    (Complex.exp ((r : ℂ) + (a : ℂ) * Complex.I)).re = 0 ↔ Real.cos a = 0 := by
  rw [Complex.exp_re, mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]
  simp

/-- Near each point the two surfaces are coordinate planes of one chart, if they contain the
point. -/
theorem exists_chart (p : SolidTorus) :
    ∃ Φ : OpenPartialHomeomorph SolidTorus (EuclideanHalfSpace 3), p ∈ Φ.source ∧
      (diameterHeight p = 0 → ∀ y ∈ Φ.source, diameterHeight y = 0 ↔ (Φ y).1 1 = 0) ∧
      (discHeight p = 0 → ∀ y ∈ Φ.source, discHeight y = 0 ↔ (Φ y).1 2 = 0) := by
  obtain ⟨β, hβ⟩ := Circle.exp_surjective p.2
  have hdisc : ∀ b : ℝ, |b| < 1 → discHeight p = 0 →
      ((Circle.exp (β + b) : ℂ).im = 0 ↔ b = 0) := fun b hb hp => by
    have h1 : (p.2 : ℂ).im = 0 := hp
    rw [← hβ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h1
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, TorusKnotLevels.sin_add_eq_zero_iff h1 hb]
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 p.1.2) with hlt | heq
  · obtain ⟨Φ, hΦ, h⟩ := exists_chart_interior (p.1 : ℂ) β hlt (x := thick p)
      (Prod.ext rfl hβ.symm)
    refine ⟨thick.toOpenPartialHomeomorph.trans Φ, ⟨mem_univ _, hΦ⟩, fun hp y hy => ?_,
      fun hp y hy => ?_⟩
    · obtain ⟨t, a, b, hb, hy', hv⟩ := h _ hy.2
      have h1 : (y.1 : ℂ) = p.1 + a + (t - 1 : ℝ) * Complex.I := congrArg Prod.fst hy'
      have h2 : (p.1 : ℂ).re = 0 := hp
      have h3 : diameterHeight y = a := by
        show (y.1 : ℂ).re = a
        rw [h1]
        simp [h2]
      rw [h3]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 1) hv).symm)
    · obtain ⟨t, a, b, hb, hy', hv⟩ := h _ hy.2
      have h1 : y.2 = Circle.exp (β + b) := congrArg Prod.snd hy'
      show (y.2 : ℂ).im = 0 ↔ _
      rw [h1, hdisc b hb hp]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 2) hv).symm)
  · obtain ⟨ψ, hψ⟩ := Circle.exp_surjective ⟨p.1, mem_sphere_zero_iff_norm.2 heq⟩
    have hψ' : Complex.exp (ψ * Complex.I) = p.1 := by
      rw [← Circle.coe_exp, hψ]
    let U : Set (ℝ × ℝ × ℝ) := {q | |q.2.1| < 1} ∩ {q | |q.2.2| < 1}
    have hU : IsOpen U :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨Φ, hΦ, h⟩ := exists_chart_polar (Homeomorph.addLeft (0, ψ, β)) hU
      (fun q _ => by simp) (q₀ := 0) ⟨by simp, by simp⟩ (x := thick p) (by
        simp [polar, thick, hψ', hβ])
    refine ⟨thick.toOpenPartialHomeomorph.trans Φ, ⟨mem_univ _, hΦ⟩, fun hp y hy => ?_,
      fun hp y hy => ?_⟩
    · obtain ⟨⟨r, a, b⟩, ⟨ha, -⟩, hy', hv⟩ := h _ hy.2
      have h2 : Real.cos ψ = 0 := by
        rw [← Complex.exp_ofReal_mul_I_re, hψ']
        exact hp
      have h1 : (y.1 : ℂ) = Complex.exp ((-(0 + r) : ℝ) + (ψ + a : ℝ) * Complex.I) :=
        congrArg Prod.fst hy'
      have h3 : diameterHeight y = 0 ↔ a = 0 := by
        show (y.1 : ℂ).re = 0 ↔ a = 0
        rw [h1, re_exp_eq_zero_iff, cos_add_eq_zero_iff h2 ha]
      rw [h3]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 1) hv).symm)
    · obtain ⟨⟨r, a, b⟩, ⟨-, hb⟩, hy', hv⟩ := h _ hy.2
      have h1 : y.2 = Circle.exp (β + b) := congrArg Prod.snd hy'
      show (y.2 : ℂ).im = 0 ↔ _
      rw [h1, hdisc b hb hp]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 2) hv).symm)

/-- The annulus is a properly embedded surface. -/
theorem isProperSubmanifold_diameterHeight : IsProperSubmanifold 3 2 {x | diameterHeight x = 0} :=
  isProperSubmanifold_of_forall_chart (isClosed_eq diameterHeight.continuous continuous_const)
    fun x hx => by
      obtain ⟨Φ, hΦ, h, -⟩ := exists_chart x
      exact Or.inr ⟨Φ.trans exchange.toOpenPartialHomeomorph, ⟨hΦ, mem_univ _⟩, fun y hy =>
        h hx y hy.1⟩

/-- The two meridian discs are a properly embedded surface. -/
theorem isProperSubmanifold_discHeight : IsProperSubmanifold 3 2 {x | discHeight x = 0} :=
  isProperSubmanifold_of_forall_chart (isClosed_eq discHeight.continuous continuous_const)
    fun x hx => by
      obtain ⟨Φ, hΦ, -, h⟩ := exists_chart x
      exact Or.inr ⟨Φ, hΦ, h hx⟩

/-- The boundary torus. -/
def boundaryTorus : Circle × Circle ≃ₜ boundary 3 SolidTorus where
  toFun p := ⟨(⟨p.1, mem_closedBall_zero_iff.2 (Circle.norm_coe p.1).le⟩, p.2),
    boundary_solidTorus.ge (Circle.norm_coe p.1)⟩
  invFun x := (⟨x.1.1, mem_sphere_zero_iff_norm.2 (boundary_solidTorus.le x.2)⟩, x.1.2)
  left_inv p := rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- At its zeros on the boundary torus the real part of the first coordinate changes its sign across
a circle. -/
theorem crosses_diameterHeight (p : Circle × Circle) (hp : diameterHeight (boundaryTorus p) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign
      (diameterHeight (boundaryTorus (p.1 * Circle.exp s, w))) = SignType.sign (c * s) := by
  obtain ⟨z, w⟩ := p
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective z
  have hψ : Real.cos ψ = 0 := by
    rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp]
    exact hp
  have hs : Real.sin ψ ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq ψ
    rw [h, hψ] at this
    norm_num at this
  have hU : {t : ℝ | |t| < π} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using Real.pi_pos)
  refine ⟨-Real.sin ψ, neg_ne_zero.2 hs, ?_⟩
  filter_upwards [hU] with t ht w
  show SignType.sign ((Circle.exp ψ * Circle.exp t : Circle) : ℂ).re = _
  rw [← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add, hψ, zero_mul,
    zero_sub, ← neg_mul, TorusKnotLevels.sign_mul_sin ht]

/-- The boundary torus with its two coordinates exchanged. -/
def exchangedTorus : Circle × Circle ≃ₜ boundary 3 SolidTorus :=
  (Homeomorph.prodComm _ _).trans boundaryTorus

theorem sign_discHeight {p : SolidTorus} (hp : discHeight p = 0) {s : ℝ} (hs : |s| < π) :
    SignType.sign (discHeight (p.1, p.2 * Circle.exp s)) = SignType.sign ((p.2 : ℂ).re * s) := by
  have hp : (p.2 : ℂ).im = 0 := hp
  show SignType.sign ((p.2 * Circle.exp s : Circle) : ℂ).im = _
  rw [Circle.coe_mul, Complex.mul_im, hp, zero_mul, add_zero, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, TorusKnotLevels.sign_mul_sin hs]

theorem re_ne_zero {p : SolidTorus} (hp : discHeight p = 0) : (p.2 : ℂ).re ≠ 0 := fun h =>
  Circle.coe_ne_zero p.2 (Complex.ext h hp)

theorem eventually_abs_lt_pi : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < π :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using Real.pi_pos)

/-- On the boundary torus the imaginary part of the second coordinate changes its sign across
circles. -/
theorem crosses_discHeight (p : Circle × Circle) (hp : discHeight (exchangedTorus p) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign
      (discHeight (exchangedTorus (p.1 * Circle.exp s, w))) = SignType.sign (c * s) :=
  ⟨(p.1 : ℂ).re, re_ne_zero hp, eventually_abs_lt_pi.mono fun _ hs w =>
    sign_discHeight (p := exchangedTorus (p.1, w)) hp hs⟩

/-- The annulus is a compact connected planar surface. -/
theorem isPlanar_diameterHeight : IsCompact {x | diameterHeight x = 0} ∧
    IsConnected {x | diameterHeight x = 0} ∧
      ∃ f : {x | diameterHeight x = 0} → ℂ, IsEmbedding f := by
  have hcompact : IsCompact {x | diameterHeight x = 0} :=
    (isClosed_eq diameterHeight.continuous continuous_const).isCompact
  have := isCompact_iff_compactSpace.1 hcompact
  have : ConnectedSpace (Icc (-1 : ℝ) 1) := isConnected_iff_connectedSpace.1
    (isConnected_Icc (by norm_num))
  have hmem : ∀ s : Icc (-1 : ℝ) 1, ((s : ℝ) : ℂ) * Complex.I ∈ closedBall (0 : ℂ) 1 := fun s => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact abs_le.2 s.2
  have h : {x | diameterHeight x = 0} =
      range fun p : Icc (-1 : ℝ) 1 × Circle => ((⟨_, hmem p.1⟩, p.2) : SolidTorus) := by
    ext x
    constructor
    · intro hx
      have hre : (x.1 : ℂ).re = 0 := hx
      exact ⟨(⟨(x.1 : ℂ).im, abs_le.1 ((Complex.abs_im_le_norm _).trans
        (mem_closedBall_zero_iff.1 x.1.2))⟩, x.2),
          Prod.ext (Subtype.ext (Complex.ext (by simp [hre])
          (by simp))) rfl⟩
    · rintro ⟨p, rfl⟩
      show (((p.1 : ℝ) : ℂ) * Complex.I).re = 0
      simp
  refine ⟨hcompact, h ▸ isConnected_range (by fun_prop), ?_⟩
  refine exists_isEmbedding_of_polar (r := fun x => (x.1.1 : ℂ).im + 2) (z := fun x => x.1.2)
    (by fun_prop) (by fun_prop) (fun x => ?_) fun x y h1 h2 => ?_
  · have h1 := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 x.1.1.2)
    linarith [(abs_le.1 h1).1]
  · exact Subtype.ext (Prod.ext (Subtype.ext (Complex.ext (Eq.trans x.2 (Eq.symm y.2))
      (add_right_cancel h1))) h2)

/-- The two meridian discs do not form a connected surface. -/
theorem not_isConnected_discHeight : ¬ IsConnected {x | discHeight x = 0} := by
  intro h
  have hmem : ∀ u : Circle, (u : ℂ).im = 0 →
      ((⟨0, by simp⟩, u) : SolidTorus) ∈ {x | discHeight x = 0} :=
    fun u hu => hu
  obtain ⟨x, hx, hx0⟩ :=
    h.isPreconnected.intermediate_value (f := fun x : SolidTorus => (x.2 : ℂ).re)
    (hmem (-1) (by simp)) (hmem 1 (by simp)) (by fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp, by simp⟩)
  have h1 : (x.2 : ℂ) = 0 := Complex.ext hx0 hx
  exact Circle.coe_ne_zero _ h1

end Published5.SolidTorusLevels
