/-
The half turn about the midpoint of two points of the plane acts non-trivially on the first
homology of the plane without the two points.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Analysis.Convex.Contractible

/-!
# The half turn exchanging two punctures of the plane

Let `p ≠ q` be two points of the plane `ℂ`.  The half turn `z ↦ p + q - z` exchanges them, so it
restricts to a self-map of the twice punctured plane `ℂ ∖ {p, q}`.  It carries a small circle
around `p` to a small circle around `q`; the first circle winds once around `p` and the second
does not, so the two circles are not homologous in the twice punctured plane and the half turn
does not act as the identity on its first homology group.

## Main results

* `Surface.Plane.direction`: the direction `x / ‖x‖` of a non-zero complex number, a point of the
  unit circle.
* `Surface.Plane.map_halfTurn_ne_id`: a self-map of `ℂ ∖ {p, q}` given by `z ↦ p + q - z` does
  not induce the identity on the first integral singular homology.
-/

open CategoryTheory AlgebraicTopology

namespace Surface.Plane

/-- The direction `x / ‖x‖` of a non-zero complex number, as a point of the unit circle. -/
noncomputable def direction (x : ℂ) (hx : x ≠ 0) : Circle :=
  ⟨x / (‖x‖ : ℂ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hx)]⟩

/-- The direction of a non-zero complex number `x`, as a complex number, is `x / ‖x‖`. -/
theorem coe_direction (x : ℂ) (hx : x ≠ 0) : (direction x hx : ℂ) = x / (‖x‖ : ℂ) := rfl

/-- The direction depends continuously on the number. -/
theorem continuous_direction {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : Continuous fun x => direction (f x) (h0 x) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun x => f x / (‖f x‖ : ℂ)
  exact hf.div (Complex.continuous_ofReal.comp hf.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))

/-- The direction of a positive multiple of a point of the unit circle is that point. -/
theorem direction_smul_circle {r : ℝ} (hr : 0 < r) (z : Circle) (h : (r : ℂ) * (z : ℂ) ≠ 0) :
    direction ((r : ℂ) * (z : ℂ)) h = z := by
  apply Circle.ext
  rw [coe_direction, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe,
    mul_one]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')

/-- **The half turn exchanging two punctures acts non-trivially on homology.**  Let `p ≠ q` be
points of the plane and let `g` be the self-map `z ↦ p + q - z` of the plane without `p` and
`q`.  Then `g` does not induce the identity on the first integral singular homology of the twice
punctured plane. -/
theorem map_halfTurn_ne_id {B₀ : ModuleCat.{0} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) {p q : ℂ} (hpq : p ≠ q)
    (g : C(↥({p, q} : Set ℂ)ᶜ, ↥({p, q} : Set ℂ)ᶜ)) (hg : ∀ z, (g z : ℂ) = p + q - z) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map (TopCat.ofHom g) ≠ 𝟙 _ := by
  intro hid
  set F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀ with hF
  set R : ℝ := ‖q - p‖ with hR
  have hR0 : 0 < R := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  have hR2 : (0 : ℝ) < R / 2 := by positivity
  have hc0 : ∀ z : Circle, ((R / 2 : ℝ) : ℂ) * (z : ℂ) ≠ 0 := fun z =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hR2.ne') z.coe_ne_zero
  have hnorm : ∀ z : Circle, ‖((R / 2 : ℝ) : ℂ) * (z : ℂ)‖ = R / 2 := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR2.le, Circle.norm_coe, mul_one]
  -- the small circle around `p`
  have hmem : ∀ z : Circle, p + ((R / 2 : ℝ) : ℂ) * (z : ℂ) ∈ ({p, q} : Set ℂ)ᶜ := by
    intro z hz
    rcases hz with hz | hz
    · exact hc0 z (by simpa using hz)
    · have h1 : ((R / 2 : ℝ) : ℂ) * (z : ℂ) = q - p := by rw [← hz]; ring
      have h2 := hnorm z
      rw [h1, ← hR] at h2
      linarith
  let c : C(Circle, ↥({p, q} : Set ℂ)ᶜ) :=
    ⟨fun z => ⟨p + ((R / 2 : ℝ) : ℂ) * (z : ℂ), hmem z⟩, by fun_prop⟩
  -- the direction seen from `p`
  have hu0 : ∀ y : ↥({p, q} : Set ℂ)ᶜ, (y : ℂ) - p ≠ 0 := fun y =>
    sub_ne_zero.2 fun h => y.2 (Or.inl h)
  let u : C(↥({p, q} : Set ℂ)ᶜ, Circle) :=
    ⟨fun y => direction ((y : ℂ) - p) (hu0 y),
      continuous_direction (continuous_subtype_val.sub continuous_const) hu0⟩
  -- a disc around `q - p` that misses the origin
  have hB0 : ∀ b : ↥(Metric.ball (q - p) R), (b : ℂ) ≠ 0 := by
    intro b hb
    have h1 := b.2
    rw [hb, Metric.mem_ball, dist_zero_left, ← hR] at h1
    exact lt_irrefl _ h1
  let ρ : C(↥(Metric.ball (q - p) R), Circle) :=
    ⟨fun b => direction (b : ℂ) (hB0 b), continuous_direction continuous_subtype_val hB0⟩
  have hgB : ∀ z : Circle, q - p - ((R / 2 : ℝ) : ℂ) * (z : ℂ) ∈ Metric.ball (q - p) R := by
    intro z
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm z]
    linarith
  let gB : C(Circle, ↥(Metric.ball (q - p) R)) :=
    ⟨fun z => ⟨q - p - ((R / 2 : ℝ) : ℂ) * (z : ℂ), hgB z⟩, by fun_prop⟩
  -- the two composites
  have h1 : u.comp c = ContinuousMap.id Circle := by
    ext z : 1
    show direction ((c z : ℂ) - p) (hu0 (c z)) = z
    have e : (c z : ℂ) - p = ((R / 2 : ℝ) : ℂ) * (z : ℂ) := by
      show p + ((R / 2 : ℝ) : ℂ) * (z : ℂ) - p = ((R / 2 : ℝ) : ℂ) * (z : ℂ)
      ring
    have e2 : direction ((c z : ℂ) - p) (hu0 (c z)) =
        direction (((R / 2 : ℝ) : ℂ) * (z : ℂ)) (hc0 z) := by
      apply Circle.ext
      rw [coe_direction, coe_direction, e]
    exact e2.trans (direction_smul_circle hR2 z _)
  have h2 : u.comp (g.comp c) = ρ.comp gB := by
    ext z : 1
    apply Circle.ext
    show (direction ((g (c z) : ℂ) - p) (hu0 (g (c z))) : ℂ) =
      (direction (q - p - ((R / 2 : ℝ) : ℂ) * (z : ℂ)) (hB0 (gB z)) : ℂ)
    have e : (g (c z) : ℂ) - p = q - p - ((R / 2 : ℝ) : ℂ) * (z : ℂ) := by
      rw [hg]
      change p + q - (p + ((R / 2 : ℝ) : ℂ) * (z : ℂ)) - p = _
      ring
    rw [coe_direction, coe_direction, e]
  -- on homology the identity of the circle factors through the disc
  have h3 : F.map (TopCat.ofHom (u.comp (g.comp c))) = 𝟙 _ := by
    have e : TopCat.ofHom (u.comp (g.comp c)) =
        TopCat.ofHom c ≫ TopCat.ofHom g ≫ TopCat.ofHom u := rfl
    rw [e, Functor.map_comp, Functor.map_comp, hid, Category.id_comp, ← Functor.map_comp]
    have e' : TopCat.ofHom c ≫ TopCat.ofHom u = TopCat.ofHom (u.comp c) := rfl
    rw [e', h1]
    exact F.map_id _
  have h4 : F.map (TopCat.ofHom (u.comp (g.comp c))) =
      F.map (TopCat.ofHom gB) ≫ F.map (TopCat.ofHom ρ) := by
    rw [h2, ← Functor.map_comp]
    rfl
  have hcontr : ContractibleSpace ↥(Metric.ball (q - p) R) :=
    (convex_ball (q - p) R).contractibleSpace ⟨q - p, Metric.mem_ball_self hR0⟩
  have hsub : Subsingleton (F.obj (TopCat.of ↥(Metric.ball (q - p) R))) :=
    subsingleton_singularHomology_of_contractibleSpace B₀ one_ne_zero _
  have key : ∀ x : F.obj (TopCat.of Circle), x = 0 := by
    intro x
    have hx : (F.map (TopCat.ofHom (u.comp (g.comp c)))).hom x = x := by
      rw [h3]
      rfl
    rw [h4] at hx
    rw [← hx]
    change (F.map (TopCat.ofHom ρ)).hom ((F.map (TopCat.ofHom gB)).hom x) = 0
    rw [Subsingleton.elim ((F.map (TopCat.ofHom gB)).hom x) 0, map_zero]
  have h5 := key ((Hurewicz.circleHomologyOneEquiv ψ).symm 1)
  have h6 := congrArg (Hurewicz.circleHomologyOneEquiv ψ) h5
  rw [LinearEquiv.apply_symm_apply, map_zero] at h6
  exact one_ne_zero h6

end Surface.Plane
