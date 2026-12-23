import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.Topology.CliffordTorus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Seifert fibrations of the three-sphere

The three-sphere, as the unit sphere of `ℂ × ℂ`, is the union of the solid tori `‖u‖ ≤ ‖v‖` and
`‖v‖ ≤ ‖u‖`. For coprime non-zero integers `a` and `b` the orbits of the circle action
`θ • (u, v) = (θ ^ a * u, θ ^ b * v)` fibre the first as a fibred solid torus of type `(a, b)` and
the second as one of type `(b, a)`, and form a Seifert fibration of the sphere. The fibres on the
common boundary torus are torus knots, and the complement of one of them is Seifert fibred by the
others.

* `Manifold3.sphereSeifert`: the Seifert fibration of type `(a, b)` of the unit sphere of `ℂ × ℂ`.
* `Manifold3.exists_seifertFibration_sphere_solidTori`: the same on the unit sphere of
  `EuclideanSpace ℝ (Fin 4)`, with the two fibred solid tori of types `(a, b)` and `(b, a)`.
* `Manifold3.nonempty_seifertFibration_compl_torusKnot`: torus knot complements are Seifert
  fibred.
-/

open Set Metric
open scoped Topology

namespace Manifold3

/-- The unit sphere `{(u, v) | ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1}` of `ℂ × ℂ`, a model of the three-sphere. -/
def complexUnitSphere : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The defining equation of the unit sphere of `ℂ × ℂ`. -/
theorem complexUnitSphere.norm_sq_add (x : complexUnitSphere) :
    ‖(x : ℂ × ℂ).1‖ ^ 2 + ‖(x : ℂ × ℂ).2‖ ^ 2 = 1 := x.2

/-- The partition of the unit sphere of `ℂ × ℂ` into the orbits of the circle action
`θ • (u, v) = (θ ^ a * u, θ ^ b * v)`. -/
def sphereFibres (a b : ℤ) : Setoid complexUnitSphere where
  r x y := ∃ θ : Circle, (y : ℂ × ℂ).1 = (θ ^ a : Circle) * (x : ℂ × ℂ).1 ∧
    (y : ℂ × ℂ).2 = (θ ^ b : Circle) * (x : ℂ × ℂ).2
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := by
        rintro x y ⟨θ, h₁, h₂⟩
        refine ⟨θ⁻¹, ?_, ?_⟩
        · rw [h₁, ← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one,
            one_mul]
        · rw [h₂, ← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one,
            one_mul]
      trans := by
        rintro x y z ⟨θ, h₁, h₂⟩ ⟨η, h₃, h₄⟩
        refine ⟨η * θ, ?_, ?_⟩
        · rw [h₃, h₁, ← mul_assoc, ← Circle.coe_mul, mul_zpow]
        · rw [h₄, h₂, ← mul_assoc, ← Circle.coe_mul, mul_zpow] }

/-- Points on one fibre have first coordinates of the same norm. -/
theorem norm_fst_eq_of_sphereFibres {a b : ℤ} {x y : complexUnitSphere}
    (h : (sphereFibres a b).r x y) : ‖(y : ℂ × ℂ).1‖ = ‖(x : ℂ × ℂ).1‖ := by
  obtain ⟨θ, h₁, -⟩ := h
  rw [h₁, norm_mul, Circle.norm_coe, one_mul]

/-- Points on one fibre have second coordinates of the same norm. -/
theorem norm_snd_eq_of_sphereFibres {a b : ℤ} {x y : complexUnitSphere}
    (h : (sphereFibres a b).r x y) : ‖(y : ℂ × ℂ).2‖ = ‖(x : ℂ × ℂ).2‖ := by
  obtain ⟨θ, -, h₂⟩ := h
  rw [h₂, norm_mul, Circle.norm_coe, one_mul]

/-- On the part `‖u‖ ≤ 4/5` of the unit sphere of `ℂ × ℂ` the second coordinate does not
vanish: its norm is at least `3/5`. -/
theorem three_fifths_le_norm_snd {x : complexUnitSphere} (hx : ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5) :
    3 / 5 ≤ ‖(x : ℂ × ℂ).2‖ := by
  have h := complexUnitSphere.norm_sq_add x
  have h0 := norm_nonneg (x : ℂ × ℂ).1
  have h1 := norm_nonneg (x : ℂ × ℂ).2
  nlinarith

/-- The part `‖u‖ ≤ 4/5` of the unit sphere of `ℂ × ℂ` is a solid torus: it is homeomorphic to
`D² × S¹` by `(u, v) ↦ (5/4 u, v / ‖v‖)`. -/
noncomputable def sphereChart :
    {x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5} ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun x :=
    (⟨(5 / 4 : ℂ) * (x.1 : ℂ × ℂ).1, by
        have hx : ‖(x.1 : ℂ × ℂ).1‖ ≤ 4 / 5 := x.2
        rw [mem_closedBall_zero_iff, norm_mul]
        have : ‖(5 / 4 : ℂ)‖ = 5 / 4 := by
          rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
          norm_num
        rw [this]
        linarith⟩,
      ⟨(x.1 : ℂ × ℂ).2 / ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ), by
        have h := three_fifths_le_norm_snd x.2
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]⟩)
  invFun y :=
    ⟨⟨((4 / 5 : ℂ) * (y.1 : ℂ), ((√(1 - 16 / 25 * ‖(y.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (y.2 : ℂ)), by
        have hy : ‖(y.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.1.2
        have hy2 : ‖(y.1 : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
        have h45 : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by
          rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
          norm_num
        change ‖(4 / 5 : ℂ) * (y.1 : ℂ)‖ ^ 2 +
          ‖((√(1 - 16 / 25 * ‖(y.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (y.2 : ℂ)‖ ^ 2 = 1
        rw [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, h45,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
        ring⟩, by
      have hy : ‖(y.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.1.2
      have h45 : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by
        rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
        norm_num
      change ‖(4 / 5 : ℂ) * (y.1 : ℂ)‖ ≤ 4 / 5
      rw [norm_mul, h45]
      nlinarith⟩
  left_inv x := by
    have h := three_fifths_le_norm_snd x.2
    have hs := complexUnitSphere.norm_sq_add x.1
    have h54 : ‖(5 / 4 : ℂ)‖ = 5 / 4 := by
      rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
      norm_num
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change (4 / 5 : ℂ) * ((5 / 4 : ℂ) * (x.1 : ℂ × ℂ).1) = (x.1 : ℂ × ℂ).1
      rw [← mul_assoc]
      norm_num
    · change ((√(1 - 16 / 25 * ‖(5 / 4 : ℂ) * (x.1 : ℂ × ℂ).1‖ ^ 2) : ℝ) : ℂ) *
        ((x.1 : ℂ × ℂ).2 / ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ)) = (x.1 : ℂ × ℂ).2
      have hsq : √(1 - 16 / 25 * ‖(5 / 4 : ℂ) * (x.1 : ℂ × ℂ).1‖ ^ 2) = ‖(x.1 : ℂ × ℂ).2‖ := by
        rw [norm_mul, h54]
        have : 1 - 16 / 25 * (5 / 4 * ‖(x.1 : ℂ × ℂ).1‖) ^ 2 = ‖(x.1 : ℂ × ℂ).2‖ ^ 2 := by
          linear_combination (-1 : ℝ) * hs
        rw [this]
        exact Real.sqrt_sq (norm_nonneg _)
      rw [hsq, mul_div_cancel₀]
      have : (‖(x.1 : ℂ × ℂ).2‖ : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
  right_inv y := by
    have hy : ‖(y.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.1.2
    have hy2 : ‖(y.1 : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    have hc : 0 < √(1 - 16 / 25 * ‖(y.1 : ℂ)‖ ^ 2) := Real.sqrt_pos.2 (by linarith)
    refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
    · change (5 / 4 : ℂ) * ((4 / 5 : ℂ) * (y.1 : ℂ)) = (y.1 : ℂ)
      rw [← mul_assoc]
      norm_num
    · change ((√(1 - 16 / 25 * ‖(y.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (y.2 : ℂ) /
        ((‖((√(1 - 16 / 25 * ‖(y.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (y.2 : ℂ)‖ : ℝ) : ℂ) = (y.2 : ℂ)
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le,
        mul_div_assoc, mul_comm, div_mul_cancel₀]
      exact_mod_cast hc.ne'
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · fun_prop
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).div
        (Complex.continuous_ofReal.comp (continuous_norm.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))
        (fun x => by
          have h := three_fifths_le_norm_snd x.2
          have : (‖(x.1 : ℂ × ℂ).2‖ : ℝ) ≠ 0 := by linarith
          exact_mod_cast this)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    · refine (Complex.continuous_ofReal.comp ?_).mul (continuous_subtype_val.comp continuous_snd)
      fun_prop

/-- The first coordinate of the chart of the part `‖u‖ ≤ 4/5` of the sphere. -/
theorem sphereChart_fst (x : {x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5}) :
    ((sphereChart x).1 : ℂ) = (5 / 4 : ℂ) * (x.1 : ℂ × ℂ).1 := rfl

/-- The second coordinate of the chart of the part `‖u‖ ≤ 4/5` of the sphere. -/
theorem sphereChart_snd (x : {x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5}) :
    ((sphereChart x).2 : ℂ) = (x.1 : ℂ × ℂ).2 / ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ) := rfl

/-- In the chart of the part `‖u‖ ≤ 4/5` of the sphere, the orbits of the circle action
`θ • (u, v) = (θ ^ a * u, θ ^ b * v)` are the fibres of the fibred solid torus of type
`(a, b)`. -/
theorem sphereFibres_rel_iff_sphereChart (a b : ℤ)
    (x y : {x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5}) :
    (sphereFibres a b).r x.1 y.1 ↔ (fibredSolidTorus a b).r (sphereChart x) (sphereChart y) := by
  have hx := three_fifths_le_norm_snd x.2
  have hy := three_fifths_le_norm_snd y.2
  have hx0 : ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ) ≠ 0 := by
    have : (‖(x.1 : ℂ × ℂ).2‖ : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  constructor
  · intro h
    have hn := norm_snd_eq_of_sphereFibres h
    obtain ⟨θ, h₁, h₂⟩ := h
    refine ⟨θ, ?_, Circle.ext ?_⟩
    · rw [sphereChart_fst, sphereChart_fst, h₁]
      ring
    · rw [Circle.coe_mul, sphereChart_snd, sphereChart_snd, hn, h₂]
      ring
  · rintro ⟨θ, h₁, h₂⟩
    have h₂' : ((sphereChart y).2 : ℂ) = (θ ^ b : Circle) * ((sphereChart x).2 : ℂ) := by
      rw [h₂, Circle.coe_mul]
    rw [sphereChart_fst, sphereChart_fst] at h₁
    rw [sphereChart_snd, sphereChart_snd] at h₂'
    have e₁ : (y.1 : ℂ × ℂ).1 = (θ ^ a : Circle) * (x.1 : ℂ × ℂ).1 := by
      have h54 : (5 / 4 : ℂ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h54
      rw [h₁]
      ring
    have hn1 : ‖(y.1 : ℂ × ℂ).1‖ = ‖(x.1 : ℂ × ℂ).1‖ := by
      rw [e₁, norm_mul, Circle.norm_coe, one_mul]
    have hn : ‖(y.1 : ℂ × ℂ).2‖ = ‖(x.1 : ℂ × ℂ).2‖ := by
      have hsx := complexUnitSphere.norm_sq_add x.1
      have hsy := complexUnitSphere.norm_sq_add y.1
      rw [hn1] at hsy
      have h3 : ‖(y.1 : ℂ × ℂ).2‖ ^ 2 = ‖(x.1 : ℂ × ℂ).2‖ ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
    refine ⟨θ, e₁, ?_⟩
    rw [hn] at h₂'
    have h4 : (y.1 : ℂ × ℂ).2 / ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ) * ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ) =
        (θ ^ b : Circle) * ((x.1 : ℂ × ℂ).2 / ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ)) *
          ((‖(x.1 : ℂ × ℂ).2‖ : ℝ) : ℂ) := by
      rw [h₂']
    rw [div_mul_cancel₀ _ hx0, mul_assoc, div_mul_cancel₀ _ hx0] at h4
    exact h4

/-- A fibre of the partition of type `(a, b)` of the sphere through a point with `‖u‖ < 4/5` has
a neighbourhood that is a union of fibres and a fibred solid torus of type `(a, b)`. -/
theorem exists_nhds_sphereFibres {a b : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0)
    {x : complexUnitSphere} (hx : ‖(x : ℂ × ℂ).1‖ < 4 / 5) :
    ∃ (N : Set complexUnitSphere) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (sphereFibres a b).r y x} ∧
        (∀ u ∈ N, ∀ v, (sphereFibres a b).r u v → v ∈ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
        ∀ u v : N, (sphereFibres a b).r u v ↔ (fibredSolidTorus p q).r (e u) (e v) := by
  refine ⟨{x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5}, a, b, sphereChart, ?_, ?_, hab, hb,
    fun u v => sphereFibres_rel_iff_sphereChart a b u v⟩
  · rw [mem_nhdsSet_iff_exists]
    refine ⟨{x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ < 4 / 5}, ?_, ?_, ?_⟩
    · exact isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const
    · intro y hy
      change ‖(y : ℂ × ℂ).1‖ < 4 / 5
      rw [norm_fst_eq_of_sphereFibres hy] at hx
      exact hx
    · intro y hy
      exact le_of_lt (show ‖(y : ℂ × ℂ).1‖ < 4 / 5 from hy)
  · intro u hu v huv
    change ‖(v : ℂ × ℂ).1‖ ≤ 4 / 5
    rw [norm_fst_eq_of_sphereFibres huv]
    exact hu

/-- The exchange of the two coordinates, as a homeomorphism of the unit sphere of `ℂ × ℂ`. -/
def complexUnitSphereSwap : complexUnitSphere ≃ₜ complexUnitSphere where
  toFun x := ⟨(x : ℂ × ℂ).swap, by
    have h := complexUnitSphere.norm_sq_add x
    change ‖(x : ℂ × ℂ).2‖ ^ 2 + ‖(x : ℂ × ℂ).1‖ ^ 2 = 1
    rw [add_comm]
    exact h⟩
  invFun x := ⟨(x : ℂ × ℂ).swap, by
    have h := complexUnitSphere.norm_sq_add x
    change ‖(x : ℂ × ℂ).2‖ ^ 2 + ‖(x : ℂ × ℂ).1‖ ^ 2 = 1
    rw [add_comm]
    exact h⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_swap.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_swap.comp continuous_subtype_val

/-- The exchange of the two coordinates carries the partition of type `(a, b)` of the sphere to
the partition of type `(b, a)`. -/
theorem comap_swap_sphereFibres (a b : ℤ) :
    Setoid.comap complexUnitSphereSwap (sphereFibres b a) = sphereFibres a b := by
  ext x y
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨θ, h₂, h₁⟩
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨θ, h₂, h₁⟩

/-- Every fibre of the partition of type `(a, b)` of the sphere, for coprime non-zero `a` and
`b`, has a neighbourhood that is a union of fibres and a fibred solid torus: of type `(a, b)`
around the fibres with `‖u‖ < 4/5`, of type `(b, a)` around the others. -/
theorem exists_nhds_sphereFibres' {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (x : complexUnitSphere) :
    ∃ (N : Set complexUnitSphere) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (sphereFibres a b).r y x} ∧
        (∀ u ∈ N, ∀ v, (sphereFibres a b).r u v → v ∈ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
        ∀ u v : N, (sphereFibres a b).r u v ↔ (fibredSolidTorus p q).r (e u) (e v) := by
  by_cases hx : ‖(x : ℂ × ℂ).1‖ < 4 / 5
  · exact exists_nhds_sphereFibres hab hb hx
  · have hx' : ‖((complexUnitSphereSwap x : complexUnitSphere) : ℂ × ℂ).1‖ < 4 / 5 := by
      change ‖(x : ℂ × ℂ).2‖ < 4 / 5
      have h := complexUnitSphere.norm_sq_add x
      have h0 := norm_nonneg (x : ℂ × ℂ).2
      push Not at hx
      nlinarith
    have h := exists_nhds_comap complexUnitSphereSwap (exists_nhds_sphereFibres hab.symm ha hx')
    rwa [comap_swap_sphereFibres] at h

/-- The unit sphere of `ℂ × ℂ` is an orientable 3-manifold. -/
theorem isOrientableManifold_complexUnitSphere : IsOrientableManifold complexUnitSphere := by
  obtain ⟨e, -⟩ := exists_homeomorph_sphere_complexSphere
  exact isOrientableManifold_sphere.of_homeomorph e

/-- The **Seifert fibration of type `(a, b)` of the three-sphere**, for coprime non-zero `a` and
`b`: the fibres are the orbits of the circle action `θ • (u, v) = (θ ^ a * u, θ ^ b * v)` on the
unit sphere of `ℂ × ℂ`. The sphere is the union of the solid tori `‖u‖ ≤ ‖v‖` and `‖v‖ ≤ ‖u‖`,
fibred of types `(a, b)` and `(b, a)`. For `a = b = 1` this is the Hopf fibration. -/
noncomputable def sphereSeifert (a b : ℤ) (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    SeifertFibration complexUnitSphere :=
  SeifertFibration.ofLocalModels isOrientableManifold_complexUnitSphere (sphereFibres a b)
    (exists_nhds_sphereFibres' hab ha hb)

/-- The unit sphere of `ℂ × ℂ` is the union of the solid tori `‖u‖ ≤ 4/5` and `‖v‖ ≤ 4/5`, which
contain the two halves `‖u‖ ≤ ‖v‖` and `‖v‖ ≤ ‖u‖` of the sphere; the partition of type `(a, b)`
of the sphere makes the first a fibred solid torus of type `(a, b)` and the second a fibred solid
torus of type `(b, a)`. -/
theorem exists_solidTori_sphereFibres (a b : ℤ) :
    ∃ (V W : Set complexUnitSphere) (eV : V ≃ₜ closedBall (0 : ℂ) 1 × Circle)
      (eW : W ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      V ∪ W = univ ∧
        (∀ x y : V, (sphereFibres a b).r x y ↔ (fibredSolidTorus a b).r (eV x) (eV y)) ∧
        ∀ x y : W, (sphereFibres a b).r x y ↔ (fibredSolidTorus b a).r (eW x) (eW y) := by
  let eW : (complexUnitSphereSwap ⁻¹' {x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5} :
      Set complexUnitSphere) ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    (complexUnitSphereSwap.subtype fun _ => Iff.rfl).trans sphereChart
  refine ⟨{x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5},
    complexUnitSphereSwap ⁻¹' {x : complexUnitSphere | ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5},
    sphereChart, eW, ?_, fun x y => sphereFibres_rel_iff_sphereChart a b x y, fun x y => ?_⟩
  · ext x
    simp only [mem_union, mem_univ, iff_true]
    by_cases hx : ‖(x : ℂ × ℂ).1‖ ≤ 4 / 5
    · exact Or.inl hx
    · right
      change ‖(x : ℂ × ℂ).2‖ ≤ 4 / 5
      have h := complexUnitSphere.norm_sq_add x
      have h0 := norm_nonneg (x : ℂ × ℂ).2
      push Not at hx
      nlinarith
  · have h1 : (sphereFibres a b).r x.1 y.1 ↔
        (sphereFibres b a).r (complexUnitSphereSwap x.1) (complexUnitSphereSwap y.1) := by
      rw [← comap_swap_sphereFibres a b]
      exact Iff.rfl
    rw [h1]
    exact sphereFibres_rel_iff_sphereChart b a
      (complexUnitSphereSwap.subtype (fun _ => Iff.rfl) x)
      (complexUnitSphereSwap.subtype (fun _ => Iff.rfl) y)

/-- The unit sphere of `EuclideanSpace ℝ (Fin 4)`, with its Seifert fibration of type `(a, b)`,
is the union of two solid tori, the first a fibred solid torus of type `(a, b)` and the second
one of type `(b, a)`. -/
theorem exists_seifertFibration_sphere_solidTori {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ∃ S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, S.fibres.r x y ↔ ∃ θ : Circle,
        (⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
            (θ ^ a : Circle) *
              (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) ∧
          (⟨(y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
            (θ ^ b : Circle) *
              (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)) ∧
      ∃ (V W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (eV : V ≃ₜ closedBall (0 : ℂ) 1 × Circle) (eW : W ≃ₜ closedBall (0 : ℂ) 1 × Circle),
        V ∪ W = univ ∧
          (∀ x y : V, S.fibres.r x y ↔ (fibredSolidTorus a b).r (eV x) (eV y)) ∧
          ∀ x y : W, S.fibres.r x y ↔ (fibredSolidTorus b a).r (eW x) (eW y) := by
  obtain ⟨e, he⟩ := exists_homeomorph_sphere_complexSphere
  let e' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ complexUnitSphere := e
  obtain ⟨V, W, eV, eW, hVW, hV, hW⟩ := exists_solidTori_sphereFibres a b
  refine ⟨(sphereSeifert a b hab ha hb).map e'.symm, fun x y => ?_, e' ⁻¹' V, e' ⁻¹' W,
    (e'.subtype fun _ => Iff.rfl).trans eV, (e'.subtype fun _ => Iff.rfl).trans eW, ?_,
    fun x y => ?_, fun x y => ?_⟩
  · have hx : ((e' x : complexUnitSphere) : ℂ × ℂ) = _ := he x
    have hy : ((e' y : complexUnitSphere) : ℂ × ℂ) = _ := he y
    change (∃ θ : Circle, ((e' y : complexUnitSphere) : ℂ × ℂ).1 =
      (θ ^ a : Circle) * ((e' x : complexUnitSphere) : ℂ × ℂ).1 ∧
        ((e' y : complexUnitSphere) : ℂ × ℂ).2 =
          (θ ^ b : Circle) * ((e' x : complexUnitSphere) : ℂ × ℂ).2) ↔ _
    rw [hx, hy]
  · rw [← preimage_union, hVW, preimage_univ]
  · exact hV (e'.subtype (fun _ => Iff.rfl) x) (e'.subtype (fun _ => Iff.rfl) y)
  · exact hW (e'.subtype (fun _ => Iff.rfl) x) (e'.subtype (fun _ => Iff.rfl) y)

/-- The unit sphere of `EuclideanSpace ℝ (Fin 4)` admits, for coprime non-zero integers `a` and
`b`, a Seifert fibration whose fibres are the orbits of the circle action
`θ • (u, v) = (θ ^ a * u, θ ^ b * v)` in the complex coordinates `u = x 0 + x 1 * I`,
`v = x 2 + x 3 * I`. -/
theorem exists_seifertFibration_sphere {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ∃ S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, S.fibres.r x y ↔ ∃ θ : Circle,
        (⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
            (θ ^ a : Circle) *
              (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) ∧
          (⟨(y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
            (θ ^ b : Circle) *
              (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) := by
  obtain ⟨S, hS, -⟩ := exists_seifertFibration_sphere_solidTori hab ha hb
  exact ⟨S, hS⟩

/-- The three-sphere admits a Seifert fibration. -/
theorem nonempty_seifertFibration_sphere :
    Nonempty (SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨S, -⟩ := exists_seifertFibration_sphere (a := 1) (b := 1) isCoprime_one_left
    one_ne_zero one_ne_zero
  exact ⟨S⟩

/-- **Torus knot complements are Seifert fibred**: for coprime non-zero integers `a` and `b`, the
complement in the three-sphere of the torus knot `{(θ ^ a, θ ^ b) / √2 | θ ∈ S¹}`, which lies on
the torus `‖u‖ = ‖v‖` in the complex coordinates `u = x 0 + x 1 * I`, `v = x 2 + x 3 * I`, admits
a Seifert fibration. The knot is a fibre of the Seifert fibration of type `(a, b)` of the sphere,
and the complement is fibred by the other fibres. -/
theorem nonempty_seifertFibration_compl_torusKnot {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    Nonempty (SeifertFibration ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ θ : Circle,
      (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
          (θ ^ a : Circle) * (((√2)⁻¹ : ℝ) : ℂ) ∧
        (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
          (θ ^ b : Circle) * (((√2)⁻¹ : ℝ) : ℂ)}ᶜ)) := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_sphere hab ha hb
  have h2 : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt two_pos.le]
    norm_num
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨!₂[(√2)⁻¹, 0, (√2)⁻¹, 0], by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [h2]
      norm_num⟩
  have hu : (⟨(x₀ : EuclideanSpace ℝ (Fin 4)) 0, (x₀ : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
      (((√2)⁻¹ : ℝ) : ℂ) := rfl
  have hv : (⟨(x₀ : EuclideanSpace ℝ (Fin 4)) 2, (x₀ : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
      (((√2)⁻¹ : ℝ) : ℂ) := rfl
  have hset : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ θ : Circle,
      (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
          (θ ^ a : Circle) * (((√2)⁻¹ : ℝ) : ℂ) ∧
        (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
          (θ ^ b : Circle) * (((√2)⁻¹ : ℝ) : ℂ)} = {y | S.fibres.r y x₀} := by
    ext y
    change _ ↔ S.fibres.r y x₀
    rw [show S.fibres.r y x₀ ↔ S.fibres.r x₀ y from ⟨S.fibres.symm, S.fibres.symm⟩, hS x₀ y, hu,
      hv]
    rfl
  rw [hset]
  exact S.nonempty_compl_fibre x₀

end Manifold3
