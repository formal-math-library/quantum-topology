/-
Complements of circles in cyclic quotients of the three-sphere.
-/
import Canon.Lemmas.Manifold3.SphereCircleComplement
import Canon.Lemmas.Topology.CirclePower
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Complements of circles in cyclic quotients of the three-sphere

Let `f` be a quotient map of the unit sphere of `ℂ²` with the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)` as fibres.  The complement of the image of the circle `z = 0` is an
open solid torus, with coordinates `(w u ^ (-m), u ^ n)`, `u = z / ‖z‖`.  A circle on which
`w u ^ (-m)` has a constant value `a`, `‖a‖ < 1`, is carried onto the circle `w = 0` by an
equivariant homeomorphism of the sphere, so its complement is an open solid torus.

## Main definitions and results

* `Manifold3.ComplexSphere.levelCircle m a`: the circle on which `w u ^ (-m)` is `a`.
* `Manifold3.ComplexSphere.exists_homeomorph_compl_image_circle`: the coordinates.
* `Manifold3.ComplexSphere.nonempty_homeomorph_compl_levelCircle`: the complement of such a
  circle.
-/

open Metric Set Topology

namespace Manifold3.ComplexSphere

/-- The circle of the points `(√(1 - ‖a‖²) u, a u ^ m)`, `u` on the unit circle. -/
def levelCircle (m : ℤ) (a : ℂ) : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
  {x | ∃ u : Circle, (x : EuclideanSpace ℂ (Fin 2)) 0 = (√(1 - ‖a‖ ^ 2) : ℝ) * u ∧
    (x : EuclideanSpace ℂ (Fin 2)) 1 = a * ((u ^ m : Circle) : ℂ)}

/-- On the open disc times the circle, `(a, u) ↦ (a u ^ (-m), u ^ n)` is an open quotient map. -/
theorem isOpenQuotientMap_solidTorus_power {n : ℕ} (hn : 0 < n) (m : ℤ) :
    IsOpenQuotientMap fun P : ball (0 : ℂ) 1 × Circle =>
      ((⟨P.1 * ((P.2 ^ (-m) : Circle) : ℂ), mem_ball_zero_iff.2 (by rw [norm_mul, Circle.norm_coe, mul_one]; exact mem_ball_zero_iff.1 P.1.2)⟩ : ball (0 : ℂ) 1),
        P.2 ^ (n : ℤ)) := by
  let shear : ball (0 : ℂ) 1 × Circle ≃ₜ ball (0 : ℂ) 1 × Circle :=
    { toFun := fun P => (⟨P.1 * ((P.2 ^ (-m) : Circle) : ℂ),
        mem_ball_zero_iff.2 (by rw [norm_mul, Circle.norm_coe, mul_one]; exact mem_ball_zero_iff.1 P.1.2)⟩, P.2)
      invFun := fun P => (⟨P.1 * ((P.2 ^ m : Circle) : ℂ),
        mem_ball_zero_iff.2 (by rw [norm_mul, Circle.norm_coe, mul_one]; exact mem_ball_zero_iff.1 P.1.2)⟩, P.2)
      left_inv := fun P => by
        refine Prod.ext (Subtype.ext ?_) rfl
        simp only [mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Circle.coe_one, mul_one]
      right_inv := fun P => by
        refine Prod.ext (Subtype.ext ?_) rfl
        simp only [mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Circle.coe_one, mul_one]
      continuous_toFun := (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((continuous_zpow (G := Circle) (-m)).comp continuous_snd))).subtype_mk
          _).prodMk continuous_snd
      continuous_invFun := (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((continuous_zpow (G := Circle) m).comp continuous_snd))).subtype_mk
          _).prodMk continuous_snd }
  have hpow : IsOpenQuotientMap fun u : Circle => u ^ (n : ℤ) :=
    ⟨fun y => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective y
      refine ⟨Circle.exp (t / n), ?_⟩
      show Circle.exp (t / n) ^ (n : ℤ) = Circle.exp t
      rw [zpow_natCast, ← Circle.exp_nsmul, nsmul_eq_mul]
      congr 1
      field_simp, by fun_prop, (Circle.isCoveringMap_zpow_natCast hn).isOpenMap⟩
  exact (IsOpenQuotientMap.id.prodMap hpow).comp shear.isOpenQuotientMap

variable {X : Type*} [TopologicalSpace X] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {ζ : Circle} {n : ℕ} {m : ℤ}
  (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
  (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
    (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
      (y : EuclideanSpace ℂ (Fin 2)) 1 =
        (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)

omit [TopologicalSpace X] in
include hfib in
/-- A point lies over the image of the circle `z = 0` exactly when it lies on this circle. -/
theorem apply_mem_image_circle_iff (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    f x ∈ f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0} ↔
      (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, hxy⟩
  obtain ⟨k, h0, -⟩ := (hfib y x).1 hxy
  rw [h0, show (y : EuclideanSpace ℂ (Fin 2)) 0 = 0 from hy, mul_zero]

include hf hζ hn hfib in
/-- Off the image of the circle `z = 0`, the quotient is the product of the open disc and the
circle by `(z, w) ↦ (w u ^ (-m), u ^ n)`, `u = z / ‖z‖`. -/
theorem exists_homeomorph_compl_image_circle :
    ∃ e : ↥(f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ ≃ₜ ball (0 : ℂ) 1 × Circle,
      ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
        (hx : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0)
        (hfx : f x ∈ (f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ),
        ((e ⟨f x, hfx⟩).1 : ℂ) = (x : EuclideanSpace ℂ (Fin 2)) 1 *
            ((RevolutionTorus.direction _ hx ^ (-m) : Circle) : ℂ) ∧
          (e ⟨f x, hfx⟩).2 = RevolutionTorus.direction _ hx ^ (n : ℤ) := by
  have hoq : IsOpenQuotientMap f :=
    ⟨hf.surjective, hf.continuous, isOpenMap_of_cyclic hf hfib⟩
  let U : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    {x | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}
  have hU : f ⁻¹' (f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ = U :=
    Set.ext fun x => not_congr (apply_mem_image_circle_iff hfib x)
  let F : ↥U → ↥(f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ := fun x =>
    ⟨f x.1, fun h => x.2 ((apply_mem_image_circle_iff hfib x.1).1 h)⟩
  have hres : IsOpenQuotientMap ((f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ.restrictPreimage
      f) :=
    ⟨fun ⟨b, hb⟩ => by
      obtain ⟨x, rfl⟩ := hf.surjective b
      exact ⟨⟨x, hb⟩, rfl⟩, hf.continuous.restrictPreimage, IsOpenMap.restrictPreimage hoq.isOpenMap _⟩
  have hF : IsQuotientMap F :=
    (hres.comp (Homeomorph.setCongr hU.symm).isOpenQuotientMap).isQuotientMap
  let G := fun x : ↥U =>
    ((⟨(complCircleHomeomorph x).1 * (((complCircleHomeomorph x).2 ^ (-m) : Circle) : ℂ), by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one]
      exact mem_ball_zero_iff.1 (complCircleHomeomorph x).1.2⟩ : ball (0 : ℂ) 1),
      (complCircleHomeomorph x).2 ^ (n : ℤ))
  have hG : IsQuotientMap G :=
    ((isOpenQuotientMap_solidTorus_power hn m).comp
      complCircleHomeomorph.isOpenQuotientMap).isQuotientMap
  have hker : ∀ x y, F x = F y ↔ G x = G y := by
    intro x y
    rw [Subtype.ext_iff, Prod.ext_iff, Subtype.ext_iff]
    refine (hfib x.1 y.1).trans ⟨?_, ?_⟩
    · rintro ⟨k, h0, h1⟩
      have hu : (complCircleHomeomorph y).2 = ζ ^ k * (complCircleHomeomorph x).2 := by
        ext
        rw [Circle.coe_mul, coe_complCircleHomeomorph_snd, coe_complCircleHomeomorph_snd, h0,
          norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
      simp only [G, hu, coe_complCircleHomeomorph_fst, h1, mul_zpow, ← zpow_mul]
      refine ⟨?_, ?_⟩
      · rw [mul_neg, mul_comm k m, zpow_neg (ζ) (m * k), Circle.coe_mul, Circle.coe_inv]
        have := Circle.coe_ne_zero (ζ ^ (m * k))
        field_simp
      · rw [mul_comm k, zpow_mul, zpow_natCast ζ, hζ.pow_eq_one, one_zpow, one_mul]
    · rintro ⟨h1, h2⟩
      simp only [G] at h1 h2
      have hr : ((complCircleHomeomorph y).2 / (complCircleHomeomorph x).2) ^ (n : ℤ) = 1 := by
        rw [div_zpow, h2, div_self']
      rw [zpow_natCast] at hr
      have : NeZero n := ⟨hn.ne'⟩
      obtain ⟨k, -, hku⟩ := (hζ.map_of_injective (f := Circle.coeHom)
        fun a b h => Circle.ext h).eq_pow_of_pow_eq_one
          (by simpa using congrArg Circle.coeHom hr)
      have hu : (complCircleHomeomorph y).2 = ζ ^ (k : ℤ) * (complCircleHomeomorph x).2 := by
        rw [zpow_natCast, show ζ ^ k = (complCircleHomeomorph y).2 / (complCircleHomeomorph x).2 from
          Circle.ext ((Circle.coe_pow _ _).trans (hku.trans (Circle.coe_div _ _).symm)), div_mul_cancel]
      rw [hu, mul_zpow, Circle.coe_mul, coe_complCircleHomeomorph_fst,
        coe_complCircleHomeomorph_fst, mul_comm ((ζ ^ (k : ℤ)) ^ (-m) : Circle).1, ← mul_assoc]
        at h1
      have hw : (y.1 : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x.1 : EuclideanSpace ℂ (Fin 2)) 1 := by
        have h' : (x.1 : EuclideanSpace ℂ (Fin 2)) 1 = (y.1 : EuclideanSpace ℂ (Fin 2)) 1 *
            (((ζ ^ (k : ℤ)) ^ (-m) : Circle) : ℂ) :=
          mul_right_cancel₀ (Circle.coe_ne_zero _) (h1.trans (by ring))
        rw [h', ← zpow_mul, mul_comm (k : ℤ), neg_mul, zpow_neg, Circle.coe_inv, ← mul_assoc,
          mul_comm ((ζ ^ (m * k) : Circle) : ℂ), mul_assoc,
          mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one]
      have hz : ‖(y.1 : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ := by
        rw [norm_coord_zero_eq_sqrt, norm_coord_zero_eq_sqrt, hw, norm_mul, Circle.norm_coe,
          one_mul]
      refine ⟨k, ?_, hw⟩
      have hu' := congrArg Subtype.val hu
      rw [Circle.coe_mul, coe_complCircleHomeomorph_snd, coe_complCircleHomeomorph_snd, hz,
        ← mul_div_assoc] at hu'
      exact (div_left_inj' (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2))).1 hu'
  refine ⟨hF.homeomorphOfKerEq hG hker, fun x hx hfx => ?_⟩
  rw [show (⟨f x, hfx⟩ : ↥(f '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ) = F ⟨x, hx⟩ from rfl,
    hF.homeomorphOfKerEq_apply hG hker]
  exact ⟨rfl, rfl⟩

omit [TopologicalSpace X] in
include hfib in
/-- The exchange of the coordinates turns the exponent into its inverse modulo the order. -/
theorem cyclicFibres_comp_swap (hζn : ζ ^ n = 1) {k : ℤ} (hk : m * k ≡ 1 [ZMOD n])
    (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    f (swap x) = f (swap y) ↔ ∃ j : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ j : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (k * j) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [hfib]
  simp only [swap_zero, swap_one]
  constructor
  · rintro ⟨i, h₁, h₀⟩
    refine ⟨m * i, h₀, ?_⟩
    rw [h₁, zpow_eq_zpow_of_modEq hζn (a := k * (m * i)) (b := i)
      (by simpa [mul_comm, mul_assoc, mul_left_comm] using hk.mul_right i)]
  · rintro ⟨j, h₀, h₁⟩
    refine ⟨k * j, h₁, ?_⟩
    rw [h₀, zpow_eq_zpow_of_modEq hζn (a := m * (k * j)) (b := j)
      (by simpa [mul_assoc] using hk.mul_right j)]

/-- The map `v ↦ v + (1 - ‖v‖) a` of the plane is injective when `‖a‖ < 1`. -/
theorem discPush_injective {a : ℂ} (ha : ‖a‖ < 1) :
    Function.Injective fun v : ℂ => v + ((1 - ‖v‖ : ℝ) : ℂ) * a := by
  intro v w h
  have h1 : v - w = ((‖v‖ - ‖w‖ : ℝ) : ℂ) * a := by
    simp only at h
    push_cast at h ⊢
    linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 := abs_norm_sub_norm_le v w
  have h4 : ‖v - w‖ = 0 := by
    nlinarith [norm_nonneg (v - w), norm_nonneg a, abs_nonneg (‖v‖ - ‖w‖)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

/-- The map `v ↦ v + (1 - ‖v‖) a`, `‖a‖ < 1`, maps the open disc onto itself. -/
theorem exists_discPush_eq {a : ℂ} (ha : ‖a‖ < 1) {b : ℂ} (hb : ‖b‖ < 1) :
    ∃ v : ℂ, ‖v‖ < 1 ∧ v + ((1 - ‖v‖ : ℝ) : ℂ) * a = b := by
  have hc : ContractingWith ‖a‖₊ fun v : ℂ => b - ((1 - ‖v‖ : ℝ) : ℂ) * a :=
    ⟨by exact_mod_cast ha, LipschitzWith.of_dist_le_mul fun v w => by
      rw [dist_eq_norm, dist_eq_norm, coe_nnnorm,
        show b - ((1 - ‖v‖ : ℝ) : ℂ) * a - (b - ((1 - ‖w‖ : ℝ) : ℂ) * a) =
          ((‖v‖ - ‖w‖ : ℝ) : ℂ) * a by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v w) (norm_nonneg a)⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, b - ((1 - ‖v‖ : ℝ) : ℂ) * a = v :=
    ⟨_, hc.fixedPoint_isFixedPt⟩
  refine ⟨v, lt_of_not_ge fun h1 => ?_, by linear_combination -hv⟩
  have h2 : ‖v‖ ≤ ‖b‖ + (‖v‖ - 1) * ‖a‖ := by
    calc ‖v‖ = ‖b - ((1 - ‖v‖ : ℝ) : ℂ) * a‖ := by rw [hv]
      _ ≤ ‖b‖ + ‖((1 - ‖v‖ : ℝ) : ℂ) * a‖ := norm_sub_le _ _
      _ = ‖b‖ + (‖v‖ - 1) * ‖a‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  nlinarith [mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 h1)]

/-- For `‖a‖ < 1` an equivariant homeomorphism of the sphere carries the circle `w = 0` onto the
circle on which `w u ^ (-m)` is `a`. -/
theorem exists_homeomorph_levelCircle (m : ℤ) {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ P : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (∀ (b : Circle) x, P (rot b (b ^ m) x) = rot b (b ^ m) (P x)) ∧
        P '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} = levelCircle m a := by
  -- the direction of the first coordinate, zero on the circle `z = 0`
  let d : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → ℂ := fun x =>
    (x : EuclideanSpace ℂ (Fin 2)) 0 / (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ)
  have hd : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 → ‖d x‖ = 1 := fun x hx => by
    simp [d, norm_ne_zero_iff.2 hx]
  have hd' : ∀ x, ‖d x ^ m‖ ≤ 1 := fun x => by
    rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 0) 0 with hx | hx
    · rcases eq_or_ne m 0 with rfl | hm <;> simp [d, zero_zpow, *]
    · rw [norm_zpow, hd x hx, one_zpow]
  let g : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → ℂ := fun x =>
    (x : EuclideanSpace ℂ (Fin 2)) 1 +
      ((1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℝ) : ℂ) * (a * d x ^ m)
  have hg0 : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 →
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 ∧ g x = (x : EuclideanSpace ℂ (Fin 2)) 1 := by
    intro x hx
    have h := norm_sq_add x
    rw [hx, norm_zero] at h
    have h1 : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 := by
      nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1)]
    simp [g, h1]
  have hgv : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 → g x = d x ^ m *
      ((x : EuclideanSpace ℂ (Fin 2)) 1 / d x ^ m +
        ((1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 1 / d x ^ m‖ : ℝ) : ℂ) * a) := fun x hx => by
    have h0 : d x ^ m ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hd x hx]; norm_num))
    rw [norm_div, norm_zpow, hd x hx, one_zpow, div_one, mul_add, mul_div_cancel₀ _ h0]
    ring
  have hg1 : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 → ‖g x‖ < 1 := fun x hx => by
    rw [hgv x hx, norm_mul, norm_zpow, hd x hx, one_zpow, one_mul]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_div, norm_zpow, hd x hx, one_zpow, div_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (norm_coord_one_lt_one hx).le)]
    nlinarith [mul_lt_mul_of_pos_left ha (sub_pos.2 (norm_coord_one_lt_one hx))]
  have hgle : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 0) 0 with hx | hx
    · rw [(hg0 x hx).2, (hg0 x hx).1]
    · exact (hg1 x hx).le
  let P : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun x => mk ((√(1 - ‖g x‖ ^ 2) : ℝ) * d x) (g x) (by
      rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 0) 0 with hx | hx
      · rw [(hg0 x hx).2, (hg0 x hx).1]; simp [d, hx]
      · rw [norm_mul, hd x hx, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hgle x))), sub_add_cancel])
  have hdP : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 →
      (P x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ d (P x) = d x := by
    intro x hx
    have hs : 0 < √(1 - ‖g x‖ ^ 2) :=
      Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (hg1 x hx) two_ne_zero))
    have h0 : d x ≠ 0 := norm_ne_zero_iff.1 (by rw [hd x hx]; norm_num)
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') h0, ?_⟩
    show ((√(1 - ‖g x‖ ^ 2) : ℝ) * d x) / (‖(√(1 - ‖g x‖ ^ 2) : ℝ) * d x‖ : ℂ) = d x
    rw [norm_mul, hd x hx, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
  -- continuity
  have hdc : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 → ContinuousAt d x := fun x hx =>
    (continuous_coord 0).continuousAt.div₀
      (Complex.continuous_ofReal.comp (continuous_coord 0).norm).continuousAt (by simpa using hx)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 0) 0 with hx | hx
    · have h0 : Filter.Tendsto (fun y => g y - (y : EuclideanSpace ℂ (Fin 2)) 1) (𝓝 x) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => |1 - ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖| * ‖a‖)
          (fun y => ?_) ?_
        · simp only [g, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (norm_nonneg a) (hd' y)) (abs_nonneg _)
        · have hc : Continuous fun y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
              |1 - ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖| * ‖a‖ := by
            have := continuous_coord 1
            fun_prop
          simpa [(hg0 x hx).1] using hc.tendsto x
      have := h0.add ((continuous_coord 1).tendsto x)
      simp only [sub_add_cancel, zero_add] at this
      rwa [ContinuousAt, (hg0 x hx).2]
    · have h0 : d x ≠ 0 := norm_ne_zero_iff.1 (by rw [hd x hx]; norm_num)
      have := (continuous_coord 1).continuousAt (x := x)
      exact this.add ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.sub this.norm)).mul
          (continuousAt_const.mul ((hdc x hx).zpow₀ m (Or.inl h0))))
  have hPc : Continuous P := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · refine continuous_iff_continuousAt.2 fun x => ?_
      have hs : Continuous fun y => √(1 - ‖g y‖ ^ 2) := by fun_prop
      rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 0) 0 with hx | hx
      · have h0 : ((√(1 - ‖g x‖ ^ 2) : ℝ) : ℂ) * d x = 0 := by simp [d, hx]
        show ContinuousAt (fun y => ((√(1 - ‖g y‖ ^ 2) : ℝ) : ℂ) * d y) x
        rw [ContinuousAt, h0]
        refine squeeze_zero_norm (a := fun y => √(1 - ‖g y‖ ^ 2)) (fun y => ?_) ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
          rcases eq_or_ne ((y : EuclideanSpace ℂ (Fin 2)) 0) 0 with hy | hy
          · simp [d, hy]
          · exact (hd y hy).le
        · simpa [(hg0 x hx).2, (hg0 x hx).1] using hs.tendsto x
      · exact ((Complex.continuous_ofReal.comp hs).continuousAt).mul (hdc x hx)
    · exact hgc
  -- bijectivity
  have hPinj : Function.Injective P := by
    intro x y h
    have h1 : g x = g y := congrArg (fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (z : EuclideanSpace ℂ (Fin 2)) 1) h
    rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 0) 0 with hx | hx <;>
      rcases eq_or_ne ((y : EuclideanSpace ℂ (Fin 2)) 0) 0 with hy | hy
    · exact ext (hx.trans hy.symm) ((hg0 x hx).2.symm.trans (h1.trans (hg0 y hy).2))
    · have := hg1 y hy
      rw [← h1, (hg0 x hx).2, (hg0 x hx).1] at this
      exact absurd this (lt_irrefl 1)
    · have := hg1 x hx
      rw [h1, (hg0 y hy).2, (hg0 y hy).1] at this
      exact absurd this (lt_irrefl 1)
    · have hdd : d x = d y := (hdP x hx).2.symm.trans ((congrArg d h).trans (hdP y hy).2)
      have h0 : d y ^ m ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hd y hy]; norm_num))
      rw [hgv x hx, hgv y hy, hdd, mul_right_inj' h0] at h1
      have h2 := discPush_injective ha h1
      rw [div_left_inj' h0] at h2
      refine ext ?_ h2
      have hn : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ := by
        rw [norm_coord_zero_eq_sqrt, norm_coord_zero_eq_sqrt, h2]
      simp only [d, hn] at hdd
      exact (div_left_inj' (by simpa using hy)).1 hdd
  have hPsurj : Function.Surjective P := by
    intro y
    rcases eq_or_ne ((y : EuclideanSpace ℂ (Fin 2)) 0) 0 with hy | hy
    · refine ⟨y, ext ?_ (hg0 y hy).2⟩
      show ((√(1 - ‖g y‖ ^ 2) : ℝ) : ℂ) * d y = _
      simp [d, hy]
    · have h0 : d y ^ m ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hd y hy]; norm_num))
      obtain ⟨v, hv1, hv⟩ := exists_discPush_eq ha
        (b := (y : EuclideanSpace ℂ (Fin 2)) 1 / d y ^ m)
        (by rw [norm_div, norm_zpow, hd y hy, one_zpow, div_one]; exact norm_coord_one_lt_one hy)
      have hs : 0 < √(1 - ‖v‖ ^ 2) :=
        Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hv1 two_ne_zero))
      let x := mk ((√(1 - ‖v‖ ^ 2) : ℝ) * d y) (v * d y ^ m) (by
        rw [norm_mul, norm_mul, norm_zpow, hd y hy, one_zpow, mul_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hs.le, Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _)
          hv1.le)), sub_add_cancel])
      have hdy : d y ≠ 0 := norm_ne_zero_iff.1 (by rw [hd y hy]; norm_num)
      have hx : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') hdy
      have hdx : d x = d y := by
        show ((√(1 - ‖v‖ ^ 2) : ℝ) * d y) / (‖(√(1 - ‖v‖ ^ 2) : ℝ) * d y‖ : ℂ) = d y
        rw [norm_mul, hd y hy, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
      have hgx : g x = (y : EuclideanSpace ℂ (Fin 2)) 1 := by
        rw [hgv x hx, hdx, show (x : EuclideanSpace ℂ (Fin 2)) 1 = v * d y ^ m from rfl,
          mul_div_cancel_right₀ _ h0, hv, mul_div_cancel₀ _ h0]
      refine ⟨x, ext ?_ hgx⟩
      show ((√(1 - ‖g x‖ ^ 2) : ℝ) : ℂ) * d x = _
      rw [hgx, hdx, ← norm_coord_zero_eq_sqrt]
      exact mul_div_cancel₀ _ (by simpa using hy)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hPinj, hPsurj⟩) hPc,
    fun b x => ?_, ?_⟩
  · have hdr : d (rot b (b ^ m) x) = b * d x := by
      simp only [d, rot_zero, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
    have hgr : g (rot b (b ^ m) x) = ((b ^ m : Circle) : ℂ) * g x := by
      simp only [g, hdr, rot_one]
      rw [norm_mul, Circle.norm_coe, one_mul, mul_zpow, Circle.coe_zpow]
      ring
    refine ext ?_ hgr
    show ((√(1 - ‖g (rot b (b ^ m) x)‖ ^ 2) : ℝ) : ℂ) * d (rot b (b ^ m) x) =
      b * (((√(1 - ‖g x‖ ^ 2) : ℝ) : ℂ) * d x)
    rw [hgr, hdr, norm_mul, Circle.norm_coe, one_mul]
    ring
  · have hw : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 → (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
          d x = (x : EuclideanSpace ℂ (Fin 2)) 0 ∧ g x = a * d x ^ m := by
      intro x hx
      have h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by
        rw [norm_coord_zero_eq_sqrt, hx]; simp
      exact ⟨norm_ne_zero_iff.1 (by rw [h]; norm_num), by simp [d, h], by simp [g, hx]⟩
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hx0, hdx, hgx⟩ := hw x hx
      refine ⟨RevolutionTorus.direction _ hx0, ?_, ?_⟩
      · show ((√(1 - ‖g x‖ ^ 2) : ℝ) : ℂ) * d x = _
        rw [hgx, norm_mul, norm_zpow, hd x hx0, one_zpow, mul_one]
        rfl
      · show g x = _
        rw [hgx, Circle.coe_zpow]
        rfl
    · rintro y ⟨u, h0, h1⟩
      let x := mk (u : ℂ) 0 (by rw [Circle.norm_coe, norm_zero]; norm_num)
      obtain ⟨hx0, hdx, hgx⟩ := hw x rfl
      refine ⟨x, rfl, ext ?_ ?_⟩
      · show ((√(1 - ‖g x‖ ^ 2) : ℝ) : ℂ) * d x = _
        rw [hgx, hdx, norm_mul, norm_zpow, show (x : EuclideanSpace ℂ (Fin 2)) 0 = u from rfl,
          Circle.norm_coe, one_zpow, mul_one, h0]
      · show g x = _
        rw [hgx, hdx, h1, Circle.coe_zpow]
        rfl

include hf hζ hn hfib in
/-- The complement of the image of a circle `w u ^ (-m) = a`, `‖a‖ < 1`, in a cyclic quotient of
the sphere is the product of the circle and the open disc. -/
theorem nonempty_homeomorph_compl_levelCircle (hm : IsCoprime (n : ℤ) m) {a : ℂ}
    (ha : ‖a‖ < 1) :
    Nonempty (↥(f '' levelCircle m a)ᶜ ≃ₜ Circle × ball (0 : ℂ) 1) := by
  obtain ⟨P, hP, hPim⟩ := exists_homeomorph_levelCircle m ha
  have hPk : ∀ (k : ℤ) x,
      P (rot (ζ ^ k) (ζ ^ (m * k)) x) = rot (ζ ^ k) (ζ ^ (m * k)) (P x) := fun k x => by
    rw [mul_comm, zpow_mul]
    exact hP _ x
  have hfP : IsQuotientMap (f ∘ P) := hf.comp P.isQuotientMap
  have hker : ∀ x x', f x = f x' ↔ (f ∘ P) x = (f ∘ P) x' := fun x x' => by
    simp only [Function.comp_apply, hfib, ← rot_eq_iff, ← hPk, P.injective.eq_iff]
  let h : X ≃ₜ X := hf.homeomorphOfKerEq hfP hker
  have hh : ∀ x, h (f x) = f (P x) := hf.homeomorphOfKerEq_apply hfP hker
  have himage : h '' (f '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0}) = f '' levelCircle m a := by
    simp_rw [← hPim, Set.image_image, hh]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, m * k ≡ 1 [ZMOD n] := by
    obtain ⟨s, t, hst⟩ := hm
    exact ⟨t, (Int.modEq_iff_dvd.2 ⟨s, by linear_combination -hst⟩)⟩
  have hq : IsQuotientMap (f ∘ swap) := hf.comp swap.isQuotientMap
  obtain ⟨e, -⟩ := exists_homeomorph_compl_image_circle hq hζ hn
    (cyclicFibres_comp_swap hfib hζ.pow_eq_one hk)
  have hset : (f ∘ swap) '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} =
      f '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} := by
    rw [Set.image_comp]
    congr 1
    ext x
    exact ⟨fun ⟨z, hz, hzx⟩ => by rw [← hzx]; exact (swap_one z).trans hz,
      fun hx => ⟨swap x, (swap_zero x).trans hx, swap_swap x⟩⟩
  exact ⟨((Homeomorph.setCongr (by rw [← himage, ← h.image_compl, hset])).trans
    ((h.image _).symm.trans e)).trans (Homeomorph.prodComm _ _)⟩

end Manifold3.ComplexSphere
