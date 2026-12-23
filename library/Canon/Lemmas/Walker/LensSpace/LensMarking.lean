/-
Markings of the standard splitting of a lens space.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Walker.HalfAngle
import Canon.Lemmas.Walker.LensSpace.LensChart
import Canon.Lemmas.Walker.LensSpace.TorusMarking
import Canon.Manifold3.OrientedLensSpace
import Canon.Manifold3.RationalHomologySphere
import Canon.Published3.Manifold3.LensSplitting

/-!
# Markings of the standard splitting of a lens space

The lens space `L(p, q)` is the quotient of the three-sphere by `(z, w) ↦ (ζ z, ζ ^ q w)`, where
`ζ = exp (2πi/p)`, with the orientation of the sphere.  The torus `|z| = |w|` gives a torus in it.
Two monomials `u = z ^ i₀ * w ^ j₀` and `v = z ^ i₁ * w ^ j₁` that do not change under this rotation
and have `i₀ j₁ - i₁ j₀ = p` are positive coordinates on this torus.  With the coordinate circles
one gets a marking of the splitting into the solid tori `|z| ≤ |w|` and `|w| ≤ |z|`, and the
exponents are its words.

## Main result

* `ComparisonTheorems.Walker.exists_isMarking_lens`
-/

noncomputable section

open Set Topology Function Metric Manifold3
open Casson.IsCassonOrientation
open Casson.CliffordSplitting (torusBase)
open FundamentalGroup (windingHom)
open Published3 (lensLower lensUpper)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

/-- The point of the unit sphere of `ℂ²` with latitude `φ` and directions `a` and `b`. -/
def latitudePoint (φ : ℝ) (a b : Circle) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk (Real.cos φ * a) (Real.sin φ * b) (by
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.cos_sq_add_sin_sq])

/-- The point depends continuously on the two directions. -/
theorem continuous_latitudePoint (φ : ℝ) :
    Continuous fun w : Circle × Circle => latitudePoint φ w.1 w.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  · exact continuous_const.mul (continuous_subtype_val.comp continuous_snd)

/-- The twisted chart in complex coordinates. -/
theorem complexCoordinates_latitudePoint (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    complexCoordinates (latitudePoint (cliffordAngle (v 2)) (Circle.exp (twistedAngle A 0 v))
      (Circle.exp (twistedAngle A 1 v))) = twistedChart A v := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · show (Real.cos _ * ((Circle.exp (twistedAngle A 0 v) : Circle) : ℂ) : ℂ).re = _
    rw [Complex.re_ofReal_mul, Circle.re_exp]
    rfl
  · show (Real.cos _ * ((Circle.exp (twistedAngle A 0 v) : Circle) : ℂ) : ℂ).im = _
    rw [Complex.im_ofReal_mul, Circle.im_exp]
    rfl
  · show (Real.sin _ * ((Circle.exp (twistedAngle A 1 v) : Circle) : ℂ) : ℂ).re = _
    rw [Complex.re_ofReal_mul, Circle.re_exp]
    rfl
  · show (Real.sin _ * ((Circle.exp (twistedAngle A 1 v) : Circle) : ℂ) : ℂ).im = _
    rw [Complex.im_ofReal_mul, Circle.im_exp]
    rfl

/-- Two monomials in two points of the circle. -/
def monomials (i j : Fin 2 → ℤ) : C(Circle × Circle, Circle × Circle) :=
  ⟨fun w => (w.1 ^ i 0 * w.2 ^ j 0, w.1 ^ i 1 * w.2 ^ j 1),
    ((continuous_fst.zpow _).mul (continuous_snd.zpow _)).prodMk
      ((continuous_fst.zpow _).mul (continuous_snd.zpow _))⟩

/-- For exponents with determinant `p > 0` the first point has, up to the `p`-th power, an
expression in the two monomials, and so has the second. -/
theorem pow_eq_monomials {p : ℕ} {i j : Fin 2 → ℤ} (hdet : i 0 * j 1 - i 1 * j 0 = p)
    (w : Circle × Circle) :
    w.1 ^ p = (monomials i j w).1 ^ j 1 * (monomials i j w).2 ^ (-j 0) ∧
      w.2 ^ p = (monomials i j w).1 ^ (-i 1) * (monomials i j w).2 ^ i 0 := by
  constructor
  · show _ = (w.1 ^ i 0 * w.2 ^ j 0) ^ j 1 * (w.1 ^ i 1 * w.2 ^ j 1) ^ (-j 0)
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add, ← zpow_add, show j 0 * j 1 + j 1 * -j 0 = 0 by ring, zpow_zero, mul_one,
      show i 0 * j 1 + i 1 * -j 0 = (p : ℤ) by linarith, zpow_natCast]
  · show _ = (w.1 ^ i 0 * w.2 ^ j 0) ^ (-i 1) * (w.1 ^ i 1 * w.2 ^ j 1) ^ i 0
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add, ← zpow_add, show i 0 * -i 1 + i 1 * i 0 = 0 by ring, zpow_zero, one_mul,
      show j 0 * -i 1 + j 1 * i 0 = (p : ℤ) by linarith, zpow_natCast]

/-- For exponents with determinant `p > 0` the two monomials take all values. -/
theorem surjective_monomials {p : ℕ} (hp : 0 < p) {i j : Fin 2 → ℤ}
    (hdet : i 0 * j 1 - i 1 * j 0 = p) : Surjective (monomials i j) := by
  rintro ⟨x, y⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  obtain ⟨t, rfl⟩ := Circle.exp_surjective y
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hd : (i 0 : ℝ) * j 1 - i 1 * j 0 = p := by exact_mod_cast hdet
  refine ⟨(Circle.exp ((j 1 * s - j 0 * t) / p), Circle.exp ((-i 1 * s + i 0 * t) / p)),
    Prod.ext ?_ ?_⟩
  · show Circle.exp _ ^ i 0 * Circle.exp _ ^ j 0 = _
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, zsmul_eq_mul]
    congr 1
    field_simp
    linear_combination s * hd
  · show Circle.exp _ ^ i 1 * Circle.exp _ ^ j 1 = _
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, zsmul_eq_mul]
    congr 1
    field_simp
    linear_combination t * hd

/-- Two monomials that do not change under the rotation `(ζ, ζ ^ q)` of order `p`, with exponents of
determinant `p`, separate the orbits of this rotation. -/
theorem monomials_eq_iff {p : ℕ} (hp : 0 < p) {q : ℤ} {i j : Fin 2 → ℤ}
    (hdet : i 0 * j 1 - i 1 * j 0 = p) (hij : ∀ k, (p : ℤ) ∣ i k + q * j k)
    (w w' : Circle × Circle) :
    monomials i j w = monomials i j w' ↔ ∃ k : ℤ, w'.1 = Circle.exp (2 * Real.pi / p) ^ k * w.1 ∧
      w'.2 = Circle.exp (2 * Real.pi / p) ^ (q * k) * w.2 := by
  have hζ : Circle.exp (2 * Real.pi / p) ^ (p : ℤ) = 1 := by
    rw [zpow_natCast, Circle.exp_two_pi_div_pow_self]
  choose t ht using hij
  obtain ⟨a, b⟩ := w
  obtain ⟨a', b'⟩ := w'
  constructor
  · intro h
    have hpow := pow_eq_monomials hdet (a, b)
    have hpow' := pow_eq_monomials hdet (a', b')
    rw [← h] at hpow'
    have ha : a' ^ p = a ^ p := hpow'.1.trans hpow.1.symm
    obtain ⟨k, hk⟩ := Circle.exists_zpow_exp_two_pi_div_eq hp.ne' (ξ := a' / a) (by
      rw [div_pow, ha, div_self'])
    refine ⟨k, by rw [hk, div_mul_cancel], ?_⟩
    -- the second quotient is the power of the first
    set γ := b' / b * (a' / a) ^ (-q) with hγ
    have hcomp : ∀ l, γ ^ j l = 1 := fun l => by
      have hl : a ^ i l * b ^ j l = a' ^ i l * b' ^ j l := by
        fin_cases l
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      have h1 : (a' / a) ^ i l * (b' / b) ^ j l = 1 := by
        rw [div_zpow, div_zpow, div_mul_div_comm, hl, div_self']
      have h2 : (a' / a) ^ ((p : ℤ) * t l) = 1 := by
        rw [zpow_mul, zpow_natCast, div_pow, ha, div_self', one_zpow]
      rw [hγ, mul_zpow, ← zpow_mul, mul_comm ((b' / b) ^ j l), ← h1,
        ← one_mul ((a' / a) ^ (-q * j l) * _), ← h2, ← mul_assoc, ← zpow_add]
      congr 2
      linarith [ht l]
    have hone : -t 1 * j 0 + t 0 * j 1 = 1 := by
      have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      refine mul_left_cancel₀ hp' ?_
      linear_combination hdet + j 0 * (ht 1) - j 1 * (ht 0)
    have hγ1 : γ = 1 := by
      rw [← zpow_one γ, ← hone, zpow_add, mul_comm (-t 1), mul_comm (t 0), zpow_mul, zpow_mul,
        hcomp, hcomp, one_zpow, one_zpow, one_mul]
    have hb : b' / b = (a' / a) ^ q := by
      rw [hγ, mul_eq_one_iff_eq_inv, ← zpow_neg, neg_neg] at hγ1
      exact hγ1
    show b' = _
    rw [mul_comm q, zpow_mul, hk, ← hb, div_mul_cancel]
  · rintro ⟨k, h1, h2⟩
    have key : ∀ l, a' ^ i l * b' ^ j l = a ^ i l * b ^ j l := fun l => by
      have h1' : a' = _ := h1
      have h2' : b' = _ := h2
      rw [h1', h2', mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_add,
        show k * i l + q * k * j l = (p : ℤ) * (t l * k) by rw [← mul_assoc, ← ht l]; ring,
        zpow_mul, hζ, one_zpow, one_mul]
    exact Prod.ext (key 0).symm (key 1).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {p : ℕ} {q : ℤ}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {i j : Fin 2 → ℤ}

/-- The matrix that gives the angles of a point of the sphere from those of the two monomials. -/
def angleMatrix (p : ℕ) (i j : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![j 1 / p, -j 0 / p; -i 1 / p, i 0 / p]

/-- The monomials of the directions of a point of the twisted chart. -/
theorem monomials_exp_twistedAngle (hp : 0 < p) (hdet : i 0 * j 1 - i 1 * j 0 = p)
    (v : EuclideanSpace ℝ (Fin 3)) :
    monomials i j (Circle.exp (twistedAngle (angleMatrix p i j) 0 v),
        Circle.exp (twistedAngle (angleMatrix p i j) 1 v)) =
      (Circle.ofTan (v 0), Circle.ofTan (v 1)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hd : (i 0 : ℝ) * j 1 - i 1 * j 0 = p := by exact_mod_cast hdet
  refine Prod.ext ?_ ?_
  · show Circle.exp _ ^ i 0 * Circle.exp _ ^ j 0 = Circle.ofTan (v 0)
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, zsmul_eq_mul,
      ofTan_eq_exp]
    congr 1
    simp only [twistedAngle, angleMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination Real.arctan (v 0) * hd
  · show Circle.exp _ ^ i 1 * Circle.exp _ ^ j 1 = Circle.ofTan (v 1)
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, zsmul_eq_mul,
      ofTan_eq_exp]
    congr 1
    simp only [twistedAngle, angleMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination Real.arctan (v 1) * hd

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

omit [T2Space M] in
/-- A projection of the sphere onto a lens space identifies points of one latitude. -/
theorem latitudePoint_eq_iff (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    {φ φ' : ℝ} (hφ : 0 < Real.cos φ ∧ 0 < Real.sin φ) (hφ' : 0 < Real.cos φ' ∧ 0 < Real.sin φ')
    (w w' : Circle × Circle) :
    (π ∘ complexCoordinates) (latitudePoint φ w.1 w.2) =
        (π ∘ complexCoordinates) (latitudePoint φ' w'.1 w'.2) ↔
      Real.cos φ = Real.cos φ' ∧ Real.sin φ = Real.sin φ' ∧
        ∃ k : ℤ, w'.1 = Circle.exp (2 * Real.pi / p) ^ k * w.1 ∧
          w'.2 = Circle.exp (2 * Real.pi / p) ^ (q * k) * w.2 := by
  have key : ∀ {x x' : ℝ} {a b a' : Circle}, 0 < x → 0 < x' →
      ((x' : ℂ) * a' = b * ((x : ℂ) * a) ↔ x = x' ∧ a' = b * a) := by
    intro x x' a b a' hx hx'
    constructor
    · intro h
      have hn := congrArg norm h
      simp only [norm_mul, Circle.norm_coe, mul_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hx'.le] at hn
      refine ⟨hn.symm, Circle.ext ?_⟩
      rw [hn, mul_left_comm] at h
      rw [Circle.coe_mul]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx.ne') h
    · rintro ⟨rfl, rfl⟩
      rw [Circle.coe_mul]
      ring
  rw [hπ.eq_iff_exists_zpow]
  simp only [latitudePoint, ComplexSphere.mk_zero, ComplexSphere.mk_one, key hφ.1 hφ'.1,
    key hφ.2 hφ'.2]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, k, h2, h4⟩
  · rintro ⟨h1, h3, k, h2, h4⟩
    exact ⟨k, ⟨h1, h2⟩, h3, h4⟩

/-- The norms of the coordinates of a point of positive latitude. -/
theorem norm_latitudePoint {φ : ℝ} (hφ : 0 < Real.cos φ ∧ 0 < Real.sin φ) (a b : Circle) :
    ‖(latitudePoint φ a b).1 0‖ = Real.cos φ ∧ ‖(latitudePoint φ a b).1 1‖ = Real.sin φ := by
  constructor
  · rw [latitudePoint, ComplexSphere.mk_zero, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hφ.1.le]
  · rw [latitudePoint, ComplexSphere.mk_one, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hφ.2.le]

omit [T2Space M] in
/-- The piece of a lens space in which a point of positive latitude lies. -/
theorem latitudePoint_mem_iff (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    {φ : ℝ} (hφ : 0 < Real.cos φ ∧ 0 < Real.sin φ) (w : Circle × Circle) :
    ((π ∘ complexCoordinates) (latitudePoint φ w.1 w.2) ∈ lensLower (π ∘ complexCoordinates) ↔
        Real.cos φ ≤ Real.sin φ) ∧
      ((π ∘ complexCoordinates) (latitudePoint φ w.1 w.2) ∈ lensUpper (π ∘ complexCoordinates) ↔
        Real.sin φ ≤ Real.cos φ) := by
  rw [← (norm_latitudePoint hφ w.1 w.2).1, ← (norm_latitudePoint hφ w.1 w.2).2]
  refine ⟨⟨?_, fun h => ⟨_, h, rfl⟩⟩, ⟨?_, fun h => ⟨_, h, rfl⟩⟩⟩ <;>
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨e0, e1⟩ := ComplexSphere.norm_eq_of_cyclic hπ.eq_iff_exists_zpow hyx
    rw [e0, e1]
    exact hy

/-- The cosine and the sine of `π / 4` are positive. -/
theorem cos_pi_div_four_pos : 0 < Real.cos (Real.pi / 4) ∧ 0 < Real.sin (Real.pi / 4) := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨by positivity, by positivity⟩

/-- The points of the sphere with coordinates of one norm are those of latitude `π / 4`. -/
theorem exists_latitudePoint_eq {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : ‖x.1 0‖ = ‖x.1 1‖) : ∃ a b, latitudePoint (Real.pi / 4) a b = x := by
  have hn := ComplexSphere.norm_sq_add x
  have h0 : ‖x.1 0‖ = Real.cos (Real.pi / 4) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by rw [Real.cos_pi_div_four]; positivity),
      Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    rw [← hx] at hn
    linarith
  have h1 : ‖x.1 1‖ = Real.sin (Real.pi / 4) := by
    rw [← hx, h0, Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine ⟨Circle.exp (Complex.arg (x.1 0)), Circle.exp (Complex.arg (x.1 1)),
    ComplexSphere.ext ?_ ?_⟩
  · rw [latitudePoint, ComplexSphere.mk_zero, Circle.coe_exp, ← h0]
    exact Complex.norm_mul_exp_arg_mul_I _
  · rw [latitudePoint, ComplexSphere.mk_one, Circle.coe_exp, ← h1]
    exact Complex.norm_mul_exp_arg_mul_I _

/-- The directions of a point of positive latitude. -/
theorem direction_latitudePoint {φ : ℝ} {a b : Circle} :
    (∀ (_ : 0 < Real.sin φ) (h : ‖(latitudePoint φ a b).1 0‖ ≤ ‖(latitudePoint φ a b).1 1‖),
        ComplexSphere.direction ⟨latitudePoint φ a b, h⟩ = b) ∧
      ∀ (_ : 0 < Real.cos φ) (h : ‖(latitudePoint φ a b).1 1‖ ≤ ‖(latitudePoint φ a b).1 0‖),
        ComplexSphere.direction ⟨ComplexSphere.swap (latitudePoint φ a b), h⟩ = a := by
  have key : ∀ {r : ℝ} {c : Circle}, 0 < r → (r * c : ℂ) / (‖(r * c : ℂ)‖ : ℂ) = c := by
    intro r c hr
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  exact ⟨fun hφ h => Circle.ext (key hφ), fun hφ h => Circle.ext (key hφ)⟩

omit [T2Space M] in
/-- The first homology of the lens space `L(p, q)` has `p` elements. -/
theorem firstHomologyOrder_of_projection (hp : 0 < p)
    {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (hf : IsLensSpaceProjection (𝓡 3) p q f) :
    firstHomologyOrder M = p := by
  have := hf.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨e⟩ := hf.nonempty_fundamentalGroup_mulEquiv hp x
  calc firstHomologyOrder M = Nat.card (Abelianization (FundamentalGroup M x)) :=
        (Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).toEquiv).symm.trans
          (Nat.card_congr Additive.toMul)
    _ = Nat.card (ZMod p) := Nat.card_congr ((e.abelianizationCongr.trans
        Abelianization.equivOfComm.symm).toEquiv.trans Multiplicative.toAdd)
    _ = p := Nat.card_zmod p

/-- The latitude of a point of the chart determines its third coordinate. -/
theorem eq_of_cos_cliffordAngle {x y : ℝ}
    (h : Real.cos (cliffordAngle x) = Real.cos (cliffordAngle y)) : x = y := by
  have h1 := Real.injOn_cos
    ⟨(cliffordAngle_pos x).le, by linarith [cliffordAngle_lt x, Real.pi_pos]⟩
    ⟨(cliffordAngle_pos y).le, by linarith [cliffordAngle_lt y, Real.pi_pos]⟩ h
  unfold cliffordAngle at h1
  exact Real.arctan_injective (by linarith)

omit [T2Space M] in
/-- The projection of the sphere onto a lens space in real coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_projection
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π := by
  have h : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((π ∘ complexCoordinates) ∘ coordSphere.symm) :=
    fun x => IsLocalDiffeomorphAt.comp _ _ (coordSphere.symm.isLocalDiffeomorph x) (hπ.1 _)
  rwa [show (π ∘ complexCoordinates) ∘ coordSphere.symm = π from funext fun x =>
    congrArg π (coordSphere.toEquiv.apply_symm_apply x)] at h

omit [T2Space M] in
/-- The image of a twisted chart of the sphere in a lens space is an adapted chart for the standard
splitting. -/
theorem isDiscChart_lens (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (hdet : i 0 * j 1 - i 1 * j 0 = p)
    (hij : ∀ k, (p : ℤ) ∣ i k + q * j k) :
    IsDiscChart o (lensLower (π ∘ complexCoordinates)) (lensUpper (π ∘ complexCoordinates))
      (π ∘ twistedChart (angleMatrix p i j)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hd : (i 0 : ℝ) * j 1 - i 1 * j 0 = p := by exact_mod_cast hdet
  have hA : 0 < angleMatrix p i j 0 0 * angleMatrix p i j 1 1 -
      angleMatrix p i j 0 1 * angleMatrix p i j 1 0 := by
    simp only [angleMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (j 1 / p * (i 0 / p) - -j 0 / p * (-i 1 / p) : ℝ) =
      (i 0 * j 1 - i 1 * j 0) / (p * p) by ring, hd]
    positivity
  have hloc := isLocalDiffeomorph_of_projection hπ
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (π ∘ twistedChart (angleMatrix p i j)) :=
    hloc.contMDiff.comp (contMDiff_twistedChart _)
  have hor :
      (Manifold.Orientation.euclidean 3).Preserves o (π ∘ twistedChart (angleMatrix p i j)) :=
    fun v => (ho _).comp (twistedChart_preserves hA v) (hloc.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_twistedChart _).mdifferentiableAt (by simp))
  have hval : ∀ v, (π ∘ twistedChart (angleMatrix p i j)) v = (π ∘ complexCoordinates)
      (latitudePoint (cliffordAngle (v 2)) (Circle.exp (twistedAngle (angleMatrix p i j) 0 v))
        (Circle.exp (twistedAngle (angleMatrix p i j) 1 v))) := fun v =>
    congrArg π (complexCoordinates_latitudePoint _ v).symm
  have hmem := fun v : EuclideanSpace ℝ (Fin 3) => latitudePoint_mem_iff hπ
    ⟨cos_cliffordAngle_pos (v 2), sin_cliffordAngle_pos _⟩ (Circle.exp (twistedAngle
      (angleMatrix p i j) 0 v), Circle.exp (twistedAngle (angleMatrix p i j) 1 v))
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hsm.continuous (fun v v' h => ?_)
    (hor.isLocalDiffeomorph hsm).isOpenMap, fun v => ?_, fun v => ?_, fun v _ => ⟨hsm v, hor v⟩⟩
  · rw [hval, hval] at h
    obtain ⟨h2, -, h01⟩ := (latitudePoint_eq_iff hπ
      ⟨cos_cliffordAngle_pos _, sin_cliffordAngle_pos _⟩
      ⟨cos_cliffordAngle_pos _, sin_cliffordAngle_pos _⟩ (_, _) (_, _)).1 h
    have hm := (monomials_eq_iff hp hdet hij (_, _) (_, _)).2 h01
    rw [monomials_exp_twistedAngle hp hdet, monomials_exp_twistedAngle hp hdet] at hm
    refine PiLp.ext fun k => ?_
    fin_cases k
    · exact ofTan_injective (congrArg Prod.fst hm)
    · exact ofTan_injective (congrArg Prod.snd hm)
    · exact eq_of_cos_cliffordAngle h2
  · rw [hval, ← cos_le_sin_cliffordAngle_iff]
    exact (hmem v).1
  · rw [hval, ← sin_le_cos_cliffordAngle_iff]
    exact (hmem v).2

omit [T2Space M] in
/-- The torus between the two pieces of a lens space by the values of two monomials. -/
theorem exists_torus_lens (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (hdet : i 0 * j 1 - i 1 * j 0 = p) (hij : ∀ k, (p : ℤ) ∣ i k + q * j k) :
    ∃ Θ : C(Circle × Circle, M), Injective Θ ∧
      range Θ = lensLower (π ∘ complexCoordinates) ∩ lensUpper (π ∘ complexCoordinates) ∧
      ∀ w, Θ (monomials i j w) =
        (π ∘ complexCoordinates) (latitudePoint (Real.pi / 4) w.1 w.2) := by
  have hφ := cos_pi_div_four_pos
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  let g : C(Circle × Circle, M) :=
    ⟨fun w => (π ∘ complexCoordinates) (latitudePoint (Real.pi / 4) w.1 w.2),
      hπ.continuous.comp (continuous_latitudePoint _)⟩
  have hκ : Surjective (monomials i j) := surjective_monomials hp hdet
  have hfib : ∀ w w', monomials i j w = monomials i j w' ↔ g w = g w' := fun w w' => by
    rw [monomials_eq_iff hp hdet hij]
    exact ⟨fun h => (latitudePoint_eq_iff hπ hφ hφ w w').2 ⟨rfl, rfl, h⟩,
      fun h => ((latitudePoint_eq_iff hπ hφ hφ w w').1 h).2.2⟩
  have hκq : IsQuotientMap (monomials i j) :=
    (monomials i j).continuous.isClosedMap.isQuotientMap (monomials i j).continuous hκ
  let Θ : C(Circle × Circle, M) := hκq.lift g fun w w' h => (hfib w w').1 h
  have hΘ : ∀ w, Θ (monomials i j w) = g w := fun w =>
    DFunLike.congr_fun (hκq.lift_comp g fun w w' h => (hfib w w').1 h) w
  refine ⟨Θ, fun x y h => ?_, ?_, hΘ⟩
  · obtain ⟨w, rfl⟩ := hκ x
    obtain ⟨w', rfl⟩ := hκ y
    rw [hΘ, hΘ] at h
    exact (hfib w w').2 h
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨w, rfl⟩ := hκ x
      rw [hΘ]
      exact ⟨(latitudePoint_mem_iff hπ hφ w).1.2 hcs.le, (latitudePoint_mem_iff hπ hφ w).2.2 hcs.ge⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hπ.image_inter_image.subset hy.symm
      obtain ⟨a, b, rfl⟩ := exists_latitudePoint_eq hx
      exact ⟨monomials i j (a, b), hΘ (a, b)⟩

/-- A basis of the group of the punctured torus between the two pieces of a lens space gives
standard generators of the group of the torus. -/
theorem isStandardGenerators_lens (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates)) {W₁ W₂ : Set M}
    (hW₁ : lensLower (π ∘ complexCoordinates) = W₁) (hW₂ : lensUpper (π ∘ complexCoordinates) = W₂)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hd : IsDiscChart o W₁ W₂ ψ) {x₀ : M} (hx₀ : x₀ ∈ W₁ ∩ W₂)
    (hP : x₀ ∈ puncturedSurface W₁ W₂ ψ)
    (c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hP⟩)) :
    SU2Rep.IsStandardGenerators
      (fun i => FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface W₁ W₂ ψ), ↥(W₁ ∩ W₂))) ⟨x₀, hP⟩ (evenTerms c i))
      (fun i => FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface W₁ W₂ ψ), ↥(W₁ ∩ W₂))) ⟨x₀, hP⟩ (oddTerms c i)) := by
  obtain ⟨Θ, hΘ, hr, -⟩ := exists_torus_lens hp hπ (i := ![p, -q]) (j := ![0, 1]) (by simp)
    (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  exact isStandardGenerators_of_torus hd hΘ (hr.trans (by rw [hW₁, hW₂])) hx₀ hP c

/-- The winding number of a map to the circle that is the second coordinate on a solid torus. -/
theorem bijective_windingHom_of_solidTorus {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ closedBall (0 : ℂ) 1 × Circle) (x : X) :
    Bijective (windingHom ⟨fun y => (e y).2, continuous_snd.comp e.continuous⟩ x) := by
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  exact Casson.CliffordSplitting.bijective_winding_comp ContinuousMap.fst
    (e.trans (Homeomorph.prodComm _ _)) x (Casson.CliffordSplitting.bijective_winding_fst _)

/-- The standard splitting of a lens space has a marking with given words at one base point. -/
theorem exists_isMarking_lens_latitudePoint (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (hdet : i 0 * j 1 - i 1 * j 0 = p)
    (hij : ∀ k, (p : ℤ) ∣ i k + q * j k) {W₁ W₂ : Set M}
    (hW₁ : lensLower (π ∘ complexCoordinates) = W₁) (hW₂ : lensUpper (π ∘ complexCoordinates) = W₂)
    {w₀ : Circle × Circle} (hw₀ : monomials i j w₀ = torusBase) {x₀ : M}
    (h₀ : (π ∘ complexCoordinates) (latitudePoint (Real.pi / 4) w₀.1 w₀.2) = x₀)
    (hx₀ : x₀ ∈ W₁ ∩ W₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hP : x₀ ∈ puncturedSurface W₁ W₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hP⟩))
      (x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o W₁ W₂ x₀ hx₀ ψ hP ℓ c x₁ x₂ ∧
      (∀ k, FundamentalGroup.map
        ⟨inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hP⟩ (c k) =
          x₁ 0 ^ i k) ∧
      ∀ k, FundamentalGroup.map
        ⟨inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hP⟩ (c k) =
          x₂ 0 ^ j k := by
  subst hW₁ hW₂
  have hφ := cos_pi_div_four_pos
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hκ : Surjective (monomials i j) := surjective_monomials hp hdet
  obtain ⟨Θ, hinj, hr, hΘ⟩ := exists_torus_lens hp hπ hdet hij
  set f := π ∘ complexCoordinates with hf
  have hψ : ∀ v, v 2 = 0 → (π ∘ twistedChart (angleMatrix p i j)) v =
      Θ (Circle.ofTan (v 0), Circle.ofTan (v 1)) := fun v hv => by
    rw [← monomials_exp_twistedAngle hp hdet, hΘ]
    refine (congrArg π (complexCoordinates_latitudePoint _ v).symm).trans ?_
    rw [hv, show cliffordAngle 0 = Real.pi / 4 by simp [cliffordAngle]]
    rfl
  obtain ⟨a, r, har⟩ := hπ.isCoprime hp
  have hmod : q * r ≡ 1 [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a, by linarith⟩
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  obtain ⟨e₁, he₁⟩ := ComplexSphere.exists_homeomorph_solidTorus_apply hπ.isQuotientMap hζ hp.ne'
    hmod hπ.eq_iff_exists_zpow
  obtain ⟨e₂, he₂⟩ := ComplexSphere.exists_homeomorph_solidTorus_swap_apply hπ.isQuotientMap hζ
    hp.ne' hmod hπ.eq_iff_exists_zpow
  -- on the torus the circle coordinates of the two solid tori are the powers of the directions
  have hle : ∀ w : Circle × Circle, ‖(latitudePoint (Real.pi / 4) w.1 w.2).1 0‖ =
      ‖(latitudePoint (Real.pi / 4) w.1 w.2).1 1‖ := fun w => by
    rw [(norm_latitudePoint hφ w.1 w.2).1, (norm_latitudePoint hφ w.1 w.2).2, hcs]
  have h₁ : ∀ (P) (hP : Θ P ∈ lensLower f), (e₁ ⟨Θ P, hP⟩).2 = P.1 ^ (-i 1) * P.2 ^ i 0 := by
    intro P hP
    obtain ⟨w, rfl⟩ := hκ P
    refine (congrArg (fun y => (e₁ y).2) (Subtype.ext (hΘ w) : _ =
      (⟨f _, mem_image_of_mem f (hle w).le⟩ : ↥(lensLower f)))).trans ?_
    exact (congrArg Prod.snd (he₁ _ (hle w).le)).trans
      ((congrArg (· ^ p) (direction_latitudePoint.1 hφ.2 (hle w).le)).trans
        (pow_eq_monomials hdet w).2)
  have h₂ : ∀ (P) (hP : Θ P ∈ lensUpper f), (e₂ ⟨Θ P, hP⟩).2 = P.1 ^ j 1 * P.2 ^ (-j 0) := by
    intro P hP
    obtain ⟨w, rfl⟩ := hκ P
    refine (congrArg (fun y => (e₂ y).2) (Subtype.ext (hΘ w) : _ =
      (⟨f _, mem_image_of_mem f (hle w).ge⟩ : ↥(lensUpper f)))).trans ?_
    exact (congrArg Prod.snd (he₂ _ (hle w).ge)).trans
      ((congrArg (· ^ p) (direction_latitudePoint.2 hφ.1 (hle w).ge)).trans
        (pow_eq_monomials hdet w).1)
  obtain rfl : Θ torusBase = x₀ := ((congrArg Θ hw₀.symm).trans (hΘ w₀)).trans h₀
  obtain ⟨_, hP, ℓ, c, x₁, x₂, hm, ⟨h10, h11⟩, h20, h21⟩ :=
    exists_isMarking_of_torus (isDiscChart_lens hp hπ ho hdet hij) hinj hr hψ
      ⟨fun y => (e₁ y).2, continuous_snd.comp e₁.continuous⟩
      ⟨fun y => (e₂ y).2, continuous_snd.comp e₂.continuous⟩ (-i 1) (i 0) (j 1) (-j 0)
      (bijective_windingHom_of_solidTorus e₁) (bijective_windingHom_of_solidTorus e₂) h₁ h₂
      (by linarith [(Nat.cast_pos (α := ℤ)).2 hp])
  exact ⟨_, hP, ℓ, c, x₁, x₂, hm, Fin.forall_fin_two.2 ⟨h10, h11.trans (by rw [neg_neg])⟩,
    Fin.forall_fin_two.2 ⟨h20.trans (by rw [neg_neg]), h21⟩⟩

omit [T2Space M] in
/-- A projection of the sphere onto a lens space, after a rotation of the sphere that multiplies the
coordinates by numbers of norm one, is a projection with the same two pieces. -/
theorem exists_rotated_projection (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (u v : Circle) :
    ∃ π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      IsLensSpaceProjection (𝓡 3) p q (π' ∘ complexCoordinates) ∧
      (Manifold.sphereOrientation 3).Preserves o π' ∧
      lensLower (π' ∘ complexCoordinates) = lensLower (π ∘ complexCoordinates) ∧
      lensUpper (π' ∘ complexCoordinates) = lensUpper (π ∘ complexCoordinates) ∧
      ∀ φ a b, (π' ∘ complexCoordinates) (latitudePoint φ a b) =
        (π ∘ complexCoordinates) (latitudePoint φ (u * a) (v * b)) := by
  have hrot : (π ∘ Manifold.sphereEquiv (realRot u v)) ∘ complexCoordinates =
      (π ∘ complexCoordinates) ∘ ComplexSphere.rot u v := funext fun x =>
    congrArg π (Subtype.ext (congrArg coordIsometry (congrArg (ComplexSphere.rotLinear u v)
      (coordIsometry.symm_apply_apply x.1))))
  have himage : ∀ s : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      (∀ x, ComplexSphere.rot u v x ∈ s ↔ x ∈ s) →
        ((π ∘ complexCoordinates) ∘ ComplexSphere.rot u v) '' s =
          (π ∘ complexCoordinates) '' s := by
    intro s hs
    rw [image_comp]
    congr 1
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ (hs x).2 hx, fun hy =>
      ⟨(ComplexSphere.rot u v).symm y, (hs _).1 (by simpa using hy), by simp⟩⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨π ∘ Manifold.sphereEquiv (realRot u v), hrot ▸ hπ.comp_rot u v,
    fun x => (ho _).comp (preserves_realRot u v x)
      ((isLocalDiffeomorph_of_projection hπ).contMDiff.mdifferentiableAt (by simp))
      ((Manifold.contMDiff_sphereEquiv (realRot u v)).mdifferentiableAt (by simp)),
    hrot ▸ himage _ fun x => by simp [Circle.norm_coe],
    hrot ▸ himage _ fun x => by simp [Circle.norm_coe], fun φ a b => (congrFun hrot _).trans
      (congrArg (π ∘ complexCoordinates) (ComplexSphere.ext ?_ ?_))⟩
  · rw [ComplexSphere.rot_zero, latitudePoint, latitudePoint, ComplexSphere.mk_zero,
      ComplexSphere.mk_zero, mul_left_comm, ← Circle.coe_mul]
  · rw [ComplexSphere.rot_one, latitudePoint, latitudePoint, ComplexSphere.mk_one,
      ComplexSphere.mk_one, mul_left_comm, ← Circle.coe_mul]

omit [T2Space M] in
/-- Every point of the torus between the two pieces of a lens space lies in an adapted chart. -/
theorem exists_isDiscChart_lens (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) {x₀ : M}
    (hx₀ : x₀ ∈ lensLower (π ∘ complexCoordinates) ∩ lensUpper (π ∘ complexCoordinates)) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
      IsDiscChart o (lensLower (π ∘ complexCoordinates)) (lensUpper (π ∘ complexCoordinates)) χ ∧
        x₀ ∈ range χ := by
  obtain ⟨x, hx, rfl⟩ := hπ.image_inter_image.subset hx₀.symm
  obtain ⟨a, b, rfl⟩ := exists_latitudePoint_eq hx
  obtain ⟨π', hπ', ho', h₁, h₂, h⟩ := exists_rotated_projection hπ ho a b
  rw [← h₁, ← h₂]
  refine ⟨_, isDiscChart_lens hp hπ' ho' (i := ![p, -q]) (j := ![0, 1]) (by simp)
    (Fin.forall_fin_two.2 ⟨by simp, by simp⟩), 0,
    (congrArg π' (complexCoordinates_latitudePoint _ 0).symm).trans ?_⟩
  simpa [twistedAngle, cliffordAngle] using h (Real.pi / 4) 1 1

/-- **The standard splitting of a lens space has a marking with given words** at every base point:
the exponents of two monomials that do not change under the rotation and have determinant `p`. -/
theorem exists_isMarking_lens (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (hdet : i 0 * j 1 - i 1 * j 0 = p)
    (hij : ∀ k, (p : ℤ) ∣ i k + q * j k) {W₁ W₂ : Set M}
    (hW₁ : lensLower (π ∘ complexCoordinates) = W₁) (hW₂ : lensUpper (π ∘ complexCoordinates) = W₂)
    {x₀ : M} (hx₀ : x₀ ∈ W₁ ∩ W₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hP : x₀ ∈ puncturedSurface W₁ W₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hP⟩))
      (x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o W₁ W₂ x₀ hx₀ ψ hP ℓ c x₁ x₂ ∧
      (∀ k, FundamentalGroup.map
        ⟨inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hP⟩ (c k) =
          x₁ 0 ^ i k) ∧
      ∀ k, FundamentalGroup.map
        ⟨inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hP⟩ (c k) =
          x₂ 0 ^ j k := by
  subst hW₁ hW₂
  obtain ⟨w₀, hw₀⟩ := surjective_monomials hp hdet torusBase
  obtain ⟨x, hx, rfl⟩ := hπ.image_inter_image.subset hx₀.symm
  obtain ⟨a, b, rfl⟩ := exists_latitudePoint_eq hx
  -- a rotation of the sphere carries the base point to the given one
  obtain ⟨π', hπ', ho', h₁, h₂, h⟩ := exists_rotated_projection hπ ho (a * w₀.1⁻¹) (b * w₀.2⁻¹)
  exact exists_isMarking_lens_latitudePoint hp hπ' ho' hdet hij h₁ h₂ hw₀
    ((h _ _ _).trans (by rw [inv_mul_cancel_right, inv_mul_cancel_right])) hx₀

end ComparisonTheorems.Walker
