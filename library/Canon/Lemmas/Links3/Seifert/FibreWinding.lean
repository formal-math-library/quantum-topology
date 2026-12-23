/-
Loops in the complement of a regular fibre of the 3-sphere.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereTubes
import Canon.Published3.Seifert.Group
import Mathlib.Data.Fin.VecNotation

/-!
# The complement of a regular fibre of the 3-sphere

The circle `v = 0` is a regular fibre of the fibration of type `(1, 2)` of the 3-sphere.  A loop in
its complement is determined, up to homotopy, by the winding number of the second complex coordinate
`x₂ + x₃ i`, the conjugate of `v`, along it.

## Main definitions and results

* `Published3.SphereFibre.tube`: a fibred solid torus round the circle `v = 0`.
* `Published3.SphereFibre.winding`: the winding number of `x₂ + x₃ i`, an injective homomorphism.
* `Published3.SphereFibre.winding_boundary`: its values on the loops of the boundary torus.
* `Published3.SphereFibre.homotopic_singular`: the other fibres are homotopic to the negative
  meridian of the exceptional fibre in its complement.
* `Published3.SphereFibre.subsingleton_seifertGroup`: the invariants of the fibration present the
  trivial group.
-/

open Manifold3 Manifold3.SphereOneTwo
open scoped ComplexConjugate unitInterval

noncomputable section

namespace Published3.SphereFibre

/-- The fibred solid torus round the regular fibre `v = 0` of the fibration of type `(1, 2)` of the
3-sphere. -/
def tube : fibration.FibredTube := regularTube 0 (1 / 2) one_half_pos

/-- The core of the tube is the great circle `v = 0`. -/
theorem core_tube : tube.core = Sphere3.greatCircle := by
  ext x
  constructor
  · rintro ⟨y, hy : (y.1 : ℂ) = 0, rfl⟩
    have h : v (regularMap 0 (1 / 2) y) = 0 := by simp [regularMap, hy]
    exact ⟨congrArg Complex.re h, neg_eq_zero.1 (congrArg Complex.im h)⟩
  · rintro ⟨h2, h3⟩
    have hv : v x = 0 := Complex.ext h2 (neg_eq_zero.2 h3)
    have hu : u x ≠ 0 := fun hu => by simpa [hu, hv] using norm_sq_add x
    have hs : SphereOneTwo.slope x = 0 := by simp [SphereOneTwo.slope, hv]
    have hx : x ∈ Set.range (regularMap 0 (1 / 2)) := by
      rw [range_regularMap 0 one_half_pos]
      exact ⟨hu, by simp [hs]⟩
    obtain ⟨y, rfl⟩ := hx
    refine ⟨y, ?_, rfl⟩
    rw [slope_regularMap] at hs
    simpa using hs

/-- The complement of the core of the tube, as the complement of a great circle. -/
def complHomeo : ↥tube.coreᶜ ≃ₜ ↥Sphere3.greatCircleᶜ :=
  Homeomorph.setCongr (congrArg compl core_tube)

/-- The direction of the second coordinate in the complement of the fibre `v = 0`. -/
def direction : C(↥tube.coreᶜ, Circle) :=
  Sphere3.toCircle.comp (complHomeo : C(↥tube.coreᶜ, ↥Sphere3.greatCircleᶜ))

/-- The winding number of the second coordinate along the loops in the complement of the fibre
`v = 0`. -/
def winding (x : ↥tube.coreᶜ) : FundamentalGroup ↥tube.coreᶜ x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (direction x)).toMonoidHom.comp (FundamentalGroup.map direction x)

/-- Loops in the complement of the fibre `v = 0` with the same winding number are homotopic. -/
theorem winding_injective (x : ↥tube.coreᶜ) : Function.Injective (winding x) := by
  let e : C(↥tube.coreᶜ, ↥Sphere3.greatCircleᶜ) := complHomeo
  let e' : C(↥Sphere3.greatCircleᶜ, ↥tube.coreᶜ) := complHomeo.symm
  have h : ((e'.comp Sphere3.ofCircle).comp direction).Homotopic (ContinuousMap.id _) := by
    have h2 := ((ContinuousMap.Homotopic.refl e').comp
      Sphere3.greatCircleComplHomotopyEquiv.left_inv).comp (ContinuousMap.Homotopic.refl e)
    have h3 : (e'.comp (ContinuousMap.id _)).comp e = ContinuousMap.id _ :=
      ContinuousMap.ext complHomeo.symm_apply_apply
    exact h3 ▸ h2
  exact (Circle.fundamentalGroupEquiv _).injective.comp
    (FundamentalGroup.map_injective_of_homotopic_id h x)

/-- Where `v` is a positive multiple of a point of the circle, the direction is the conjugate
point. -/
theorem direction_eq {x : ↥tube.coreᶜ} {c : ℝ} (hc : 0 < c) {z : Circle} (h : v x = c * z) :
    direction x = z⁻¹ := by
  have hn : ‖v x‖ = c := by rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hc.le]
  have hs : √((x.1 : E4) 2 ^ 2 + (x.1 : E4) 3 ^ 2) = ‖v x‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
    exact congrArg (fun t => √((x.1 : E4) 2 ^ 2 + t)) (neg_sq _).symm
  have hv : (⟨(x.1 : E4) 2, (x.1 : E4) 3⟩ : ℂ) = conj (v x) :=
    Complex.ext rfl (neg_neg _).symm
  refine Circle.ext ?_
  show ((√((x.1 : E4) 2 ^ 2 + (x.1 : E4) 3 ^ 2))⁻¹ : ℝ) * (⟨(x.1 : E4) 2, (x.1 : E4) 3⟩ : ℂ) = _
  rw [hv, hs, hn, h, map_mul, Complex.conj_ofReal, Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hc.ne'), Circle.coe_inv_eq_conj]

/-- The direction of the second coordinate on the boundary torus of the tube. -/
theorem direction_boundaryPoint (a b : ℝ)
    (h : tube.boundaryPoint (Circle.exp a, Circle.exp b) ∈ tube.coreᶜ) :
    direction ⟨_, h⟩ = Circle.exp (a - 2 * b) := by
  let y : D2 × Circle := (⟨Circle.exp a, by simp⟩, Circle.exp b)
  have hv : v (regularMap 0 (1 / 2) y) = _ := v_point _ _ (regular_pos 0 (1 / 2) y)
  rw [← neg_sub, Circle.exp_neg]
  refine direction_eq (mul_pos (factor_pos (regular_pos 0 (1 / 2) y)) one_half_pos) (hv.trans ?_)
  simp only [y, Circle.exp_sub, Circle.exp_add, two_mul, div_eq_mul_inv]
  rw [← Circle.coe_inv_eq_conj]
  push_cast
  ring

/-- The winding number of a loop on the boundary torus, whose angles are `a` and `b`. -/
theorem winding_boundary {x : ↥tube.coreᶜ} (γ : Path x x) (a b : C(I, ℝ))
    (h : ∀ t, (γ t : S3) = tube.boundaryPoint (Circle.exp (a t), Circle.exp (b t))) (k : ℤ)
    (hk : a 1 - 2 * b 1 = a 0 - 2 * b 0 + k * (2 * Real.pi)) :
    winding x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map direction.continuous)
    ⟨fun t => a t - 2 * b t, by fun_prop⟩ (fun t => ?_) k).2 hk
  have h1 : γ t = ⟨tube.boundaryPoint (Circle.exp (a t), Circle.exp (b t)), h t ▸ (γ t).2⟩ :=
    Subtype.ext (h t)
  show _ = direction (γ t)
  rw [h1, direction_boundaryPoint]
  rfl

/-! ### The exceptional fibre -/

/-- Equal pairs have the same normalisation. -/
theorem point_congr {a b a' b' : ℂ} (h : 0 < Complex.normSq a + Complex.normSq b)
    (h' : 0 < Complex.normSq a' + Complex.normSq b') (ha : a = a') (hb : b = b') :
    point a b h = point a' b' h' := by
  subst ha hb
  rfl

/-- In the complement of the exceptional fibre `u = 0` a fibre on the boundary torus of its tube is
homotopic to the negative meridian. -/
theorem homotopic_singular {x : ↥singularTube.coreᶜ} (γ δ : Path x x)
    (hγ : ∀ t : I, (γ t : S3) = singularTube.boundaryPoint
      (Circle.exp (-(2 * Real.pi * t)), Circle.exp (2 * (2 * Real.pi * t))))
    (hδ : ∀ t : I, (δ t : S3) = singularTube.boundaryPoint (Circle.exp (-(2 * Real.pi * t)), 1)) :
    γ.Homotopic δ := by
  have hp : ∀ p : I × I, 0 < Complex.normSq (conj (Circle.exp (-(2 * Real.pi * p.2)) : ℂ) / 2) +
      Complex.normSq ((1 - (p.1 : ℂ)) * Circle.exp (2 * (2 * Real.pi * p.2)) + (p.1 : ℂ)) :=
    fun p => add_pos_of_pos_of_nonneg (by simp) (Complex.normSq_nonneg _)
  have hm : ∀ p, point _ _ (hp p) ∈ singularTube.coreᶜ := fun p h => by
    have h1 := mem_core_singularMap.1 h
    rw [u_point, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    exact h1.elim (factor_pos (hp p)).ne' (by simp)
  have h0 : ∀ t : I, γ t = ⟨_, hm (0, t)⟩ := fun t =>
    Subtype.ext ((hγ t).trans (point_congr (singular_pos (⟨_, _⟩, _)) (hp (0, t)) rfl (by simp)))
  have h1 : ∀ t : I, δ t = ⟨_, hm (1, t)⟩ := fun t =>
    Subtype.ext ((hδ t).trans (point_congr (singular_pos (⟨_, _⟩, _)) (hp (1, t)) rfl (by simp)))
  have he : ∀ s t : I, t = 0 ∨ t = 1 → point _ _ (hp (s, t)) = point _ _ (hp (0, t)) := by
    have h2 : Circle.exp (2 * (2 * Real.pi)) = 1 := by exact_mod_cast Circle.exp_int_mul_two_pi 2
    rintro s t (rfl | rfl) <;> exact point_congr _ _ rfl (by simp [h2])
  refine ⟨⟨⟨⟨fun p => ⟨_, hm p⟩, ?_⟩, fun t => (h0 t).symm, fun t => (h1 t).symm⟩, ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_point ?_ ?_ hp) _ <;> fun_prop
  · exact fun s t ht => (Subtype.ext (he s t ht)).trans (h0 t).symm

/-! ### The group of the 3-sphere -/

open Seifert

/-- The invariants of the fibration of type `(1, 2)` of the 3-sphere present the trivial group. -/
theorem subsingleton_seifertGroup : Subsingleton (SeifertGroup true 0 (-1) ![(2, 1)]) := by
  have hl := PresentedGroup.one_of_mem (rels := seifertRelators true 0 (-1) ![(2, 1)])
    (Set.mem_insert _ _)
  have hc := PresentedGroup.one_of_mem (rels := seifertRelators true 0 (-1) ![(2, 1)])
    (Set.mem_insert_of_mem _ (Or.inr ⟨0, rfl⟩))
  have ha : (PresentedGroup.of (some (.a 0)) : SeifertGroup true 0 (-1) ![(2, 1)]) *
      PresentedGroup.of none = 1 := by
    simpa [orbifoldWord, PresentedGroup.of] using hl
  have hb : (PresentedGroup.of (some (.a 0)) : SeifertGroup true 0 (-1) ![(2, 1)]) ^ 2 *
      PresentedGroup.of none = 1 := by
    simpa [PresentedGroup.of] using hc
  have h1 : (PresentedGroup.of (some (.a 0)) : SeifertGroup true 0 (-1) ![(2, 1)]) = 1 := by
    rwa [sq, mul_assoc, ha, mul_one] at hb
  have h2 : (PresentedGroup.of none : SeifertGroup true 0 (-1) ![(2, 1)]) = 1 := by
    rwa [h1, one_mul] at ha
  have h3 : (⊤ : Subgroup (SeifertGroup true 0 (-1) ![(2, 1)])) = ⊥ := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨_ | (i | i | i), rfl⟩
    · exact h2
    · rw [Subsingleton.elim i 0]
      exact h1
    · exact i.elim0
    · exact i.elim0
  exact Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top h3.symm)

/-- Without exceptional fibres the number `b = -1` presents the trivial group. -/
theorem subsingleton_seifertGroup_nil : Subsingleton (SeifertGroup true 0 (-1) (r := 0) ![]) := by
  have hl := PresentedGroup.one_of_mem (rels := seifertRelators true 0 (-1) (r := 0) ![])
    (Set.mem_insert _ _)
  have h2 : (PresentedGroup.of none : SeifertGroup true 0 (-1) (r := 0) ![]) = 1 := by
    simpa [orbifoldWord, PresentedGroup.of] using hl
  have h3 : (⊤ : Subgroup (SeifertGroup true 0 (-1) (r := 0) ![])) = ⊥ := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨_ | (i | i | i), rfl⟩
    · exact h2
    all_goals exact i.elim0
  exact Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top h3.symm)

end Published3.SphereFibre
