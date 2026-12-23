/-
The lens space `L(3, 1)` as a double covering of the 3-sphere branched along a trefoil.
-/
import Canon.Manifold3.LensSpace
import Canon.Lemmas.BranchedCover.Involution
import Canon.Lemmas.BranchedCover.Sphere
import Canon.Lemmas.Manifold3.LensSpace.TrefoilInvariants
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Knot.OpenBook
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The lens space `L(3, 1)` doubly covers the 3-sphere, branched along a trefoil

The symmetric group on three letters acts on the unit sphere `S³` of `ℂ²` through the maps
`(z, w) ↦ (ζ z, ζ w)`, `ζ³ = 1`, and the involution `(z, w) ↦ (conj w, conj z)`.  The quotient by
the rotations is the lens space `L(3, 1)`; the quotient by the whole group is again a 3-sphere,
through the invariants `P = z conj w` and `Q = z³ + conj w³`, normalised to the unit sphere of
`ℂ² = ℝ⁴`:

`(z, w) ↦ (2 √|P| P, conj Q) / √(4 |P|³ + |Q|²)`.

So `L(3, 1)` maps onto the 3-sphere with the orbits of an involution as fibres.  The involution
fixes one circle, the image of `{(a, conj a)}`, it is a half turn about this circle in a tubular
neighbourhood, and the image of the circle is the curve `t ↦ (e^{2it}, e^{-3it}) / √2` on the
Clifford torus, a trefoil.

## Main definitions and results

* `Manifold3.TrefoilCover.trefoilMap`: the map of the unit sphere of `ℂ²` onto the unit sphere of
  `ℝ⁴`.
* `Manifold3.TrefoilCover.lensTrefoilMap`: the induced map `L(3, 1) → S³`.
* `Manifold3.TrefoilCover.isEvenlyCovered_lensTrefoilMap`,
  `Manifold3.TrefoilCover.exists_charts_sq_lensTrefoilMap`: it is a double covering branched
  along the image of the fixed circle, in the two halves of that statement: it evenly covers,
  with two sheets, every point off that image, and near every point of the image it is the map
  `(z, t) ↦ (z², t)` in suitable charts.
* `Manifold3.TrefoilCover.image_lensTrefoilMap_fixed`: the image of the fixed circle is the set
  of points `(√2 a², 2 conj a³)`, `|a|² = 1/2`.

This file contains lemmas only, and does not use the definition of double branched coverings.
-/

open Metric Set Topology Knot.OpenBook
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.TrefoilCover

/-! ### The map of the sphere -/

/-- The invariant `P = z conj w` of a point `(z, w)` of the unit sphere of `ℂ²`. -/
def invP (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ :=
  (x : EuclideanSpace ℂ (Fin 2)) 0 * conj ((x : EuclideanSpace ℂ (Fin 2)) 1)

/-- The invariant `Q = z³ + conj w³` of a point `(z, w)` of the unit sphere of `ℂ²`. -/
def invQ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ :=
  (x : EuclideanSpace ℂ (Fin 2)) 0 ^ 3 + conj ((x : EuclideanSpace ℂ (Fin 2)) 1) ^ 3

/-- For a point `(z, w)` of the unit sphere of `ℂ²`, the vector `(z, conj w)` is a unit vector. -/
theorem norm_sq_add_conj (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + ‖conj ((x : EuclideanSpace ℂ (Fin 2)) 1)‖ ^ 2 = 1 := by
  rw [RCLike.norm_conj]
  exact ComplexSphere.norm_sq_add x

/-- The two invariants do not vanish together on the unit sphere. -/
theorem invariants_ne_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    invP x ≠ 0 ∨ invQ x ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  obtain ⟨h1, h2⟩ := eq_zero_of_invariants_eq_zero h.1 h.2
  have h3 := norm_sq_add_conj x
  rw [h1, h2] at h3
  simp at h3

/-- The invariant `P` is a continuous function on the sphere. -/
theorem continuous_invP : Continuous invP :=
  (ComplexSphere.continuous_coord 0).mul
    (Complex.continuous_conj.comp (ComplexSphere.continuous_coord 1))

/-- The invariant `Q` is a continuous function on the sphere. -/
theorem continuous_invQ : Continuous invQ :=
  ((ComplexSphere.continuous_coord 0).pow 3).add
    ((Complex.continuous_conj.comp (ComplexSphere.continuous_coord 1)).pow 3)

/-- The map `(z, w) ↦ (2 √|P| P, conj Q) / √(4 |P|³ + |Q|²)`, with `P = z conj w` and
`Q = z³ + conj w³`, of the unit sphere of `ℂ²` to the unit sphere of `ℝ⁴ = ℂ²`. -/
def trefoilMap (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt (nu (invP x) (invQ x)) (nv (invP x) (invQ x)),
    pt_mem_sphere (norm_nu_sq_add_norm_nv_sq (invariants_ne_zero x))⟩

/-- The first complex coordinate of `trefoilMap x`. -/
@[simp] theorem z₁_trefoilMap (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    z₁ (trefoilMap x : EuclideanSpace ℝ (Fin 4)) = nu (invP x) (invQ x) :=
  z₁_pt _ _

/-- The second complex coordinate of `trefoilMap x`. -/
@[simp] theorem z₂_trefoilMap (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    z₂ (trefoilMap x : EuclideanSpace ℝ (Fin 4)) = nv (invP x) (invQ x) :=
  z₂_pt _ _

/-- The map `trefoilMap` is continuous. -/
theorem continuous_trefoilMap : Continuous trefoilMap := by
  have hw : Continuous fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      wnorm (invP x) (invQ x) := by
    unfold wnorm
    exact ((continuous_const.mul (continuous_invP.norm.pow 3)).add
      (continuous_invQ.norm.pow 2)).sqrt
  have hw0 : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, wnorm (invP x) (invQ x) ≠ 0 :=
    fun x => (wnorm_pos (invariants_ne_zero x)).ne'
  refine Continuous.subtype_mk (continuous_pt.comp (Continuous.prodMk ?_ ?_)) _
  · exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_invP.norm.sqrt).div hw hw0)).mul continuous_invP
  · exact (Complex.continuous_ofReal.comp (hw.inv₀ hw0)).mul
      (Complex.continuous_conj.comp continuous_invQ)

/-- The map `trefoilMap` is onto. -/
theorem trefoilMap_surjective : Function.Surjective trefoilMap := by
  intro y
  obtain ⟨a, c, hn, hu, hv⟩ := exists_normalized_eq (sq_add_sq_of_mem_sphere y)
  have hn' : ‖a‖ ^ 2 + ‖conj c‖ ^ 2 = 1 := by rw [RCLike.norm_conj]; exact hn
  refine ⟨ComplexSphere.mk a (conj c) hn', BranchedCover.sphere_ext ?_ ?_⟩
  · rw [z₁_trefoilMap]
    simp only [invP, invQ, ComplexSphere.mk_zero, ComplexSphere.mk_one, Complex.conj_conj]
    exact hu
  · rw [z₂_trefoilMap]
    simp only [invP, invQ, ComplexSphere.mk_zero, ComplexSphere.mk_one, Complex.conj_conj]
    exact hv

/-! ### The involution -/

/-- The involution `(z, w) ↦ (conj w, conj z)` of the unit sphere of `ℂ²`. -/
def involution (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.conjSnd (ComplexSphere.swap (ComplexSphere.conjSnd x))

/-- The first coordinate of the image of `(z, w)` under the involution is `conj w`. -/
@[simp] theorem involution_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (involution x : EuclideanSpace ℂ (Fin 2)) 0 = conj ((x : EuclideanSpace ℂ (Fin 2)) 1) :=
  rfl

/-- The second coordinate of the image of `(z, w)` under the involution is `conj z`. -/
@[simp] theorem involution_one (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (involution x : EuclideanSpace ℂ (Fin 2)) 1 = conj ((x : EuclideanSpace ℂ (Fin 2)) 0) :=
  rfl

/-- The map `involution` is an involution. -/
theorem involution_involution (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    involution (involution x) = x := by
  apply ComplexSphere.ext <;> simp

/-- The involution is continuous. -/
theorem continuous_involution : Continuous involution :=
  ComplexSphere.conjSnd.continuous.comp
    (ComplexSphere.swap.continuous.comp ComplexSphere.conjSnd.continuous)

/-- The invariant `P` does not change under the involution. -/
theorem invP_involution (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    invP (involution x) = invP x := by
  simp only [invP, involution_zero, involution_one, Complex.conj_conj]
  ring

/-- The invariant `Q` does not change under the involution. -/
theorem invQ_involution (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    invQ (involution x) = invQ x := by
  simp only [invQ, involution_zero, involution_one, Complex.conj_conj]
  ring

/-- The map `trefoilMap` does not change under the involution. -/
theorem trefoilMap_involution (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    trefoilMap (involution x) = trefoilMap x := by
  apply BranchedCover.sphere_ext <;> simp [invP_involution, invQ_involution]

/-! ### The maps of the lens space -/

/-- The invariant `P` does not change under `(z, w) ↦ (ξ z, ξ w)`, for `ξ` on the unit circle. -/
theorem invP_eq_of_rot {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} {ξ : Circle}
    (h₀ : (y : EuclideanSpace ℂ (Fin 2)) 0 = ξ * (x : EuclideanSpace ℂ (Fin 2)) 0)
    (h₁ : (y : EuclideanSpace ℂ (Fin 2)) 1 = ξ * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    invP y = invP x := by
  have hξ : (ξ : ℂ) * conj (ξ : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  unfold invP
  rw [h₀, h₁, map_mul]
  linear_combination
    ((x : EuclideanSpace ℂ (Fin 2)) 0 * conj ((x : EuclideanSpace ℂ (Fin 2)) 1)) * hξ

/-- The invariant `Q` does not change under `(z, w) ↦ (ξ z, ξ w)`, for a cube root of unity
`ξ`. -/
theorem invQ_eq_of_rot {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} {ξ : Circle}
    (hξ : ξ ^ 3 = 1)
    (h₀ : (y : EuclideanSpace ℂ (Fin 2)) 0 = ξ * (x : EuclideanSpace ℂ (Fin 2)) 0)
    (h₁ : (y : EuclideanSpace ℂ (Fin 2)) 1 = ξ * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    invQ y = invQ x := by
  have h3 : (ξ : ℂ) ^ 3 = 1 := by rw [← Circle.coe_pow, hξ, Circle.coe_one]
  have h3' : conj (ξ : ℂ) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  unfold invQ
  rw [h₀, h₁, map_mul]
  linear_combination (x : EuclideanSpace ℂ (Fin 2)) 0 ^ 3 * h3
    + conj ((x : EuclideanSpace ℂ (Fin 2)) 1) ^ 3 * h3'

/-- The map `trefoilMap` is constant on the orbits of `(z, w) ↦ (ζ z, ζ w)`, `ζ = exp (2πi/3)`:
on the classes of the relation that defines the lens space `L(3, 1)`. -/
theorem trefoilMap_eq_of_rel {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : (lensSetoid 3 1).r x y) : trefoilMap x = trefoilMap y := by
  obtain ⟨k, h₀, h₁⟩ := h
  rw [one_mul] at h₁
  have hξ : (Circle.exp (2 * Real.pi / (3 : ℕ)) ^ k) ^ 3 = 1 := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, Circle.exp_two_pi_div_pow_self, one_zpow]
  apply BranchedCover.sphere_ext
  · rw [z₁_trefoilMap, z₁_trefoilMap, invP_eq_of_rot h₀ h₁, invQ_eq_of_rot hξ h₀ h₁]
  · rw [z₂_trefoilMap, z₂_trefoilMap, invP_eq_of_rot h₀ h₁, invQ_eq_of_rot hξ h₀ h₁]

/-- The involution `(z, w) ↦ (conj w, conj z)` carries orbits of `(z, w) ↦ (ζ z, ζ w)` to
orbits. -/
theorem involution_rel {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : (lensSetoid 3 1).r x y) : (lensSetoid 3 1).r (involution x) (involution y) := by
  obtain ⟨k, h₀, h₁⟩ := h
  rw [one_mul] at h₁
  refine ⟨-k, ?_, ?_⟩
  · rw [involution_zero, involution_zero, h₁, map_mul, ← Circle.coe_inv_eq_conj, zpow_neg]
  · rw [involution_one, involution_one, h₀, map_mul, ← Circle.coe_inv_eq_conj, one_mul, zpow_neg]

/-- The map of the lens space `L(3, 1)` onto the 3-sphere induced by `trefoilMap`. -/
def lensTrefoilMap : LensSpace 3 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quotient.lift trefoilMap fun _ _ h => trefoilMap_eq_of_rel h

/-- The involution of the lens space `L(3, 1)` induced by `(z, w) ↦ (conj w, conj z)`. -/
def lensInvolution : LensSpace 3 1 → LensSpace 3 1 :=
  Quotient.lift (fun x => LensSpace.mk 3 1 (involution x)) fun _ _ h =>
    Quotient.sound (involution_rel h)

/-- The map `lensTrefoilMap` on the class of a point of the sphere. -/
theorem lensTrefoilMap_mk (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensTrefoilMap (LensSpace.mk 3 1 x) = trefoilMap x :=
  rfl

/-- The involution of the lens space on the class of a point of the sphere. -/
theorem lensInvolution_mk (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensInvolution (LensSpace.mk 3 1 x) = LensSpace.mk 3 1 (involution x) :=
  rfl

/-- Every point of the lens space is the class of a point of the sphere. -/
theorem exists_mk_eq (e : LensSpace 3 1) : ∃ x, LensSpace.mk 3 1 x = e :=
  Quotient.exists_rep e

/-- Two points of the sphere have the same class in `L(3, 1)` exactly when the second is
`(ζ ^ k z, ζ ^ k w)` for an integer `k`, where `(z, w)` is the first. -/
theorem mk_eq_mk_iff (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk 3 1 x = LensSpace.mk 3 1 y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * Real.pi / (3 : ℕ)) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * Real.pi / (3 : ℕ)) ^ (1 * k) : Circle)
            * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
  Quotient.eq (r := lensSetoid 3 1)

/-- The projection of the sphere onto `L(3, 1)` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (LensSpace.mk 3 1) :=
  isQuotientMap_quotient_mk'

/-- The lens space `L(3, 1)` is compact. -/
theorem compactSpace_lens : CompactSpace (LensSpace 3 1) :=
  ComplexSphere.compactSpace_of_isQuotientMap isQuotientMap_mk

/-- The lens space `L(3, 1)` is a Hausdorff space. -/
theorem t2Space_lens : T2Space (LensSpace 3 1) :=
  ComplexSphere.t2Space_of_cyclic (n := 3) isQuotientMap_mk (Circle.exp_two_pi_div_pow_self 3)
    (by norm_num) mk_eq_mk_iff

/-- The involution of the lens space is an involution. -/
theorem lensInvolution_lensInvolution (e : LensSpace 3 1) :
    lensInvolution (lensInvolution e) = e := by
  obtain ⟨x, rfl⟩ := exists_mk_eq e
  rw [lensInvolution_mk, lensInvolution_mk, involution_involution]

/-- The involution of the lens space is continuous. -/
theorem continuous_lensInvolution : Continuous lensInvolution :=
  Continuous.quotient_lift (isQuotientMap_mk.continuous.comp continuous_involution) _

/-- The map `lensTrefoilMap` is continuous. -/
theorem continuous_lensTrefoilMap : Continuous lensTrefoilMap :=
  Continuous.quotient_lift continuous_trefoilMap _

/-- The map `lensTrefoilMap` is a quotient map. -/
theorem isQuotientMap_lensTrefoilMap : IsQuotientMap lensTrefoilMap := by
  have := compactSpace_lens
  refine continuous_lensTrefoilMap.isClosedMap.isQuotientMap continuous_lensTrefoilMap fun y => ?_
  obtain ⟨x, rfl⟩ := trefoilMap_surjective y
  exact ⟨LensSpace.mk 3 1 x, rfl⟩

/-- Two points of the sphere with the same image under `trefoilMap` lie in one orbit of the group
generated by `(z, w) ↦ (ζ z, ζ w)` and the involution. -/
theorem mk_eq_or_of_trefoilMap_eq {x x' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : trefoilMap x = trefoilMap x') :
    LensSpace.mk 3 1 x' = LensSpace.mk 3 1 x ∨
      LensSpace.mk 3 1 x' = LensSpace.mk 3 1 (involution x) := by
  have hu : nu (invP x) (invQ x) = nu (invP x') (invQ x') := by
    rw [← z₁_trefoilMap, ← z₁_trefoilMap, h]
  have hv : nv (invP x) (invQ x) = nv (invP x') (invQ x') := by
    rw [← z₂_trefoilMap, ← z₂_trefoilMap, h]
  obtain ⟨ω, hω, hcase⟩ :=
    exists_cubeRoot_of_normalized_eq (norm_sq_add_conj x) (norm_sq_add_conj x') hu hv
  have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (by norm_num)
  obtain ⟨ξ, rfl⟩ : ∃ ξ : Circle, (ξ : ℂ) = ω := ⟨⟨ω, mem_sphere_zero_iff_norm.2 hωn⟩, rfl⟩
  have hξ3 : ξ ^ 3 = 1 := Circle.ext (by rw [Circle.coe_pow, hω, Circle.coe_one])
  obtain ⟨k, hk⟩ := Circle.exists_zpow_exp_two_pi_div_eq (n := 3) (by norm_num) hξ3
  have hinv : conj ((ξ : ℂ)⁻¹) = ξ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ((mk_eq_mk_iff x x').2 ⟨k, ?_, ?_⟩).symm
    · rw [hk]
      exact h1
    · rw [one_mul, hk]
      have h3 := congrArg conj h2
      rw [Complex.conj_conj, map_mul, hinv, Complex.conj_conj] at h3
      exact h3
  · right
    refine ((mk_eq_mk_iff (involution x) x').2 ⟨k, ?_, ?_⟩).symm
    · rw [hk, involution_zero]
      exact h1
    · rw [one_mul, hk, involution_one]
      have h3 := congrArg conj h2
      rw [Complex.conj_conj, map_mul, hinv] at h3
      exact h3

/-- **The fibres of `lensTrefoilMap` are the orbits of the involution.** -/
theorem lensTrefoilMap_eq_iff (e e' : LensSpace 3 1) :
    lensTrefoilMap e = lensTrefoilMap e' ↔ e' = e ∨ e' = lensInvolution e := by
  obtain ⟨x, rfl⟩ := exists_mk_eq e
  obtain ⟨x', rfl⟩ := exists_mk_eq e'
  rw [lensTrefoilMap_mk, lensTrefoilMap_mk, lensInvolution_mk]
  constructor
  · exact mk_eq_or_of_trefoilMap_eq
  · rintro (h | h)
    · rw [← lensTrefoilMap_mk, ← lensTrefoilMap_mk, h]
    · rw [← lensTrefoilMap_mk x', h, lensTrefoilMap_mk, trefoilMap_involution]

/-! ### A tubular neighbourhood of the fixed circle -/

/-- A map into the unit sphere of `ℂ²` with continuous coordinates is continuous. -/
theorem continuous_mk {α : Type*} [TopologicalSpace α] {f g : α → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t, ‖f t‖ ^ 2 + ‖g t‖ ^ 2 = 1) :
    Continuous fun t => ComplexSphere.mk (f t) (g t) (h t) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact hf
  · exact hg

/-- The vector `((z + w) / √2, (z - w) / √2)` is a unit vector when `(z, w)` is. -/
theorem norm_sq_hadamard (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖((x : EuclideanSpace ℂ (Fin 2)) 0 + (x : EuclideanSpace ℂ (Fin 2)) 1) / (Real.sqrt 2 : ℂ)‖ ^ 2
      + ‖((x : EuclideanSpace ℂ (Fin 2)) 0 - (x : EuclideanSpace ℂ (Fin 2)) 1)
          / (Real.sqrt 2 : ℂ)‖ ^ 2 = 1 := by
  have h1 := parallelogram_law_with_norm ℝ ((x : EuclideanSpace ℂ (Fin 2)) 0)
    ((x : EuclideanSpace ℂ (Fin 2)) 1)
  have h2 := ComplexSphere.norm_sq_add x
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
    div_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-- The map `(z, w) ↦ ((z + w) / √2, (z - w) / √2)` of the unit sphere of `ℂ²`, an involution,
as a homeomorphism. -/
def hadamard : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 where
  toFun x := ComplexSphere.mk
    (((x : EuclideanSpace ℂ (Fin 2)) 0 + (x : EuclideanSpace ℂ (Fin 2)) 1) / (Real.sqrt 2 : ℂ))
    (((x : EuclideanSpace ℂ (Fin 2)) 0 - (x : EuclideanSpace ℂ (Fin 2)) 1) / (Real.sqrt 2 : ℂ))
    (norm_sq_hadamard x)
  invFun x := ComplexSphere.mk
    (((x : EuclideanSpace ℂ (Fin 2)) 0 + (x : EuclideanSpace ℂ (Fin 2)) 1) / (Real.sqrt 2 : ℂ))
    (((x : EuclideanSpace ℂ (Fin 2)) 0 - (x : EuclideanSpace ℂ (Fin 2)) 1) / (Real.sqrt 2 : ℂ))
    (norm_sq_hadamard x)
  left_inv x := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at h2
      norm_num at h2
    apply ComplexSphere.ext
    · simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one]
      field_simp
      linear_combination (-(x : EuclideanSpace ℂ (Fin 2)) 0) * h2
    · simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one]
      field_simp
      linear_combination (-(x : EuclideanSpace ℂ (Fin 2)) 1) * h2
  right_inv x := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at h2
      norm_num at h2
    apply ComplexSphere.ext
    · simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one]
      field_simp
      linear_combination (-(x : EuclideanSpace ℂ (Fin 2)) 0) * h2
    · simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one]
      field_simp
      linear_combination (-(x : EuclideanSpace ℂ (Fin 2)) 1) * h2
  continuous_toFun := continuous_mk
    (((ComplexSphere.continuous_coord 0).add (ComplexSphere.continuous_coord 1)).div_const _)
    (((ComplexSphere.continuous_coord 0).sub (ComplexSphere.continuous_coord 1)).div_const _) _
  continuous_invFun := continuous_mk
    (((ComplexSphere.continuous_coord 0).add (ComplexSphere.continuous_coord 1)).div_const _)
    (((ComplexSphere.continuous_coord 0).sub (ComplexSphere.continuous_coord 1)).div_const _) _

/-- The point `(√(1 - |v|²/4) φ, v / 2)`, for `φ` on the unit circle and `|v| < 1`, is a unit
vector of `ℂ²`. -/
theorem norm_sq_tube (φ : Circle) {v : ℂ} (hv : ‖v‖ < 1) :
    ‖(Real.sqrt (1 - ‖v‖ ^ 2 / 4) : ℂ) * φ‖ ^ 2 + ‖v / 2‖ ^ 2 = 1 := by
  have h0 : 0 ≤ 1 - ‖v‖ ^ 2 / 4 := by nlinarith [norm_nonneg v]
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0, norm_div, Complex.norm_ofNat]
  ring

/-- The first coordinate of a unit vector `(z, w)` of `ℂ²` with `|w| < 1/2` does not vanish. -/
theorem coord_zero_ne_zero_of_lt {w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hw : ‖(w : EuclideanSpace ℂ (Fin 2)) 1‖ < 1 / 2) : (w : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := by
  intro h
  have h1 := ComplexSphere.norm_sq_add w
  rw [h, norm_zero] at h1
  nlinarith [norm_nonneg ((w : EuclideanSpace ℂ (Fin 2)) 1)]

/-- The tube `|w| < 1/2` around the circle `w = 0` of the unit sphere of `ℂ²` is an open solid
torus: `(φ, v) ↦ (√(1 - |v|²/4) φ, v / 2)` is a homeomorphism of the product of the circle and
the open unit disc onto it. -/
def tube : Circle × ball (0 : ℂ) 1 ≃ₜ
    {w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(w : EuclideanSpace ℂ (Fin 2)) 1‖ < 1 / 2} where
  toFun q := ⟨ComplexSphere.mk ((Real.sqrt (1 - ‖(q.2 : ℂ)‖ ^ 2 / 4) : ℂ) * q.1) ((q.2 : ℂ) / 2)
      (norm_sq_tube q.1 (mem_ball_zero_iff.1 q.2.2)), by
    have h := mem_ball_zero_iff.1 q.2.2
    rw [ComplexSphere.mk_one, norm_div, Complex.norm_ofNat]
    linarith⟩
  invFun w := (⟨(w.1 : EuclideanSpace ℂ (Fin 2)) 0 / (‖(w.1 : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 (coord_zero_ne_zero_of_lt w.2))])⟩,
    ⟨2 * (w.1 : EuclideanSpace ℂ (Fin 2)) 1, mem_ball_zero_iff.2 (by
      have h := w.2
      rw [norm_mul, Complex.norm_ofNat]
      linarith)⟩)
  left_inv q := by
    have hv := mem_ball_zero_iff.1 q.2.2
    have h0 : 0 < 1 - ‖(q.2 : ℂ)‖ ^ 2 / 4 := by nlinarith [norm_nonneg (q.2 : ℂ)]
    have hρ : 0 < Real.sqrt (1 - ‖(q.2 : ℂ)‖ ^ 2 / 4) := Real.sqrt_pos.2 h0
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · simp only [ComplexSphere.mk_zero]
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.le,
        mul_div_assoc, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
    · simp only [ComplexSphere.mk_one]
      ring
  right_inv w := by
    have hw := w.2
    have h1 := ComplexSphere.norm_sq_add w.1
    have h0 := coord_zero_ne_zero_of_lt w.2
    have hn : Real.sqrt (1 - ‖2 * (w.1 : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 / 4)
        = ‖(w.1 : EuclideanSpace ℂ (Fin 2)) 0‖ := by
      rw [norm_mul, Complex.norm_ofNat,
        show 1 - (2 * ‖(w.1 : EuclideanSpace ℂ (Fin 2)) 1‖) ^ 2 / 4
          = ‖(w.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _)]
    refine Subtype.ext (ComplexSphere.ext ?_ ?_)
    · simp only [ComplexSphere.mk_zero]
      rw [hn, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]
    · simp only [ComplexSphere.mk_one]
      ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_mk ?_ ?_ _) _
    · refine (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)).mul
        (continuous_subtype_val.comp continuous_fst)
      exact continuous_const.sub
        (((continuous_subtype_val.comp continuous_snd).norm.pow 2).div_const _)
    · exact (continuous_subtype_val.comp continuous_snd).div_const _
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · refine Continuous.div ((ComplexSphere.continuous_coord 0).comp continuous_subtype_val)
        (Complex.continuous_ofReal.comp
          ((ComplexSphere.continuous_coord 0).comp continuous_subtype_val).norm) fun w => ?_
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (coord_zero_ne_zero_of_lt w.2))
    · exact continuous_const.mul ((ComplexSphere.continuous_coord 1).comp continuous_subtype_val)

/-- The open embedding of the solid torus `S¹ × ℂ` onto a tubular neighbourhood of the fixed
circle `{(a, conj a)}` of the involution: with `v = z / √(1 + |z|²)`, the point `(φ, z)` goes to
the point `(x, y)` of the sphere with `(x + conj y) / √2 = √(1 - |v|²/4) φ` and
`(x - conj y) / √2 = v / 2`. -/
def tubeMap (q : Circle × ℂ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.conjSnd (hadamard (tube (q.1, Homeomorph.unitBall q.2)).1)

/-- The first coordinate of `tubeMap (φ, z)`. -/
theorem tubeMap_zero (q : Circle × ℂ) : (tubeMap q : EuclideanSpace ℂ (Fin 2)) 0 =
    ((Real.sqrt (1 - ‖(Homeomorph.unitBall q.2 : ℂ)‖ ^ 2 / 4) : ℂ) * q.1
      + (Homeomorph.unitBall q.2 : ℂ) / 2) / (Real.sqrt 2 : ℂ) :=
  rfl

/-- The second coordinate of `tubeMap (φ, z)`. -/
theorem tubeMap_one (q : Circle × ℂ) : (tubeMap q : EuclideanSpace ℂ (Fin 2)) 1 =
    conj (((Real.sqrt (1 - ‖(Homeomorph.unitBall q.2 : ℂ)‖ ^ 2 / 4) : ℂ) * q.1
      - (Homeomorph.unitBall q.2 : ℂ) / 2) / (Real.sqrt 2 : ℂ)) :=
  rfl

/-- The map `tubeMap` is an open embedding of the solid torus `S¹ × ℂ` into the sphere. -/
theorem isOpenEmbedding_tubeMap : IsOpenEmbedding tubeMap := by
  have hopen : IsOpen {w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      ‖(w : EuclideanSpace ℂ (Fin 2)) 1‖ < 1 / 2} :=
    isOpen_lt (ComplexSphere.continuous_coord 1).norm continuous_const
  exact ComplexSphere.conjSnd.isOpenEmbedding.comp (hadamard.isOpenEmbedding.comp
    (hopen.isOpenEmbedding_subtypeVal.comp (tube.isOpenEmbedding.comp
      ((Homeomorph.refl Circle).prodCongr Homeomorph.unitBall).isOpenEmbedding)))

/-- The involution is the half turn `(φ, z) ↦ (φ, -z)` in the coordinates of the tube. -/
theorem involution_tubeMap (q : Circle × ℂ) : involution (tubeMap q) = tubeMap (q.1, -q.2) := by
  have hneg : (Homeomorph.unitBall (-q.2) : ℂ) = -(Homeomorph.unitBall q.2 : ℂ) := by
    rw [Homeomorph.unitBall_apply_coe, Homeomorph.unitBall_apply_coe,
      OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.univUnitBall_apply, norm_neg,
      smul_neg]
  apply ComplexSphere.ext
  · rw [involution_zero, tubeMap_one, tubeMap_zero, Complex.conj_conj, hneg, norm_neg]
    ring
  · rw [involution_one, tubeMap_zero, tubeMap_one, hneg, norm_neg]
    congr 1
    ring

/-- The real part of `((X + y) / √2) conj ((X - y) / √2)` is `(|X|² - |y|²) / 2`. -/
theorem re_mul_conj_hadamard (X y : ℂ) :
    (((X + y) / (Real.sqrt 2 : ℂ)) * conj ((X - y) / (Real.sqrt 2 : ℂ))).re
      = (‖X‖ ^ 2 - ‖y‖ ^ 2) / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    norm_num at h2
  have h : ((X + y) / (Real.sqrt 2 : ℂ)) * conj ((X - y) / (Real.sqrt 2 : ℂ))
      = ((X + y) * conj (X - y)) / 2 := by
    rw [map_div₀, Complex.conj_ofReal]
    field_simp
    rw [← h2]
    ring
  rw [h, Complex.div_ofNat_re, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, map_sub, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-- On the tube, the product of the two coordinates has real part greater than `1/4`. -/
theorem re_tubeMap_gt (q : Circle × ℂ) :
    1 / 4 <
      ((tubeMap q : EuclideanSpace ℂ (Fin 2)) 0 * (tubeMap q : EuclideanSpace ℂ (Fin 2)) 1).re := by
  have hv : ‖(Homeomorph.unitBall q.2 : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall q.2).2
  have h0 : 0 ≤ 1 - ‖(Homeomorph.unitBall q.2 : ℂ)‖ ^ 2 / 4 := by
    nlinarith [norm_nonneg (Homeomorph.unitBall q.2 : ℂ)]
  rw [tubeMap_zero, tubeMap_one, re_mul_conj_hadamard, norm_mul, Complex.norm_real,
    Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0, norm_div,
    Complex.norm_ofNat]
  nlinarith [norm_nonneg (Homeomorph.unitBall q.2 : ℂ)]

/-- Two points `(z, w)` and `(ξ z, ξ w)` of the sphere, for a cube root of unity `ξ`, at both of
which the product of the coordinates has real part greater than `1/4`, are equal: the three
translates of the tube are disjoint. -/
theorem eq_of_rot_of_re_gt {x x' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : 1 / 4 < ((x : EuclideanSpace ℂ (Fin 2)) 0 * (x : EuclideanSpace ℂ (Fin 2)) 1).re)
    (hx' : 1 / 4 < ((x' : EuclideanSpace ℂ (Fin 2)) 0 * (x' : EuclideanSpace ℂ (Fin 2)) 1).re)
    {ξ : Circle} (hξ : ξ ^ 3 = 1)
    (h₀ : (x' : EuclideanSpace ℂ (Fin 2)) 0 = ξ * (x : EuclideanSpace ℂ (Fin 2)) 0)
    (h₁ : (x' : EuclideanSpace ℂ (Fin 2)) 1 = ξ * (x : EuclideanSpace ℂ (Fin 2)) 1) : x' = x := by
  have h3 : (ξ : ℂ) ^ 3 = 1 := by rw [← Circle.coe_pow, hξ, Circle.coe_one]
  by_cases hξ1 : (ξ : ℂ) = 1
  · apply ComplexSphere.ext
    · rw [h₀, hξ1, one_mul]
    · rw [h₁, hξ1, one_mul]
  · exfalso
    set w := (x : EuclideanSpace ℂ (Fin 2)) 0 * (x : EuclideanSpace ℂ (Fin 2)) 1 with hw
    have hwn : ‖w‖ ≤ 1 / 2 := by
      have h1 := ComplexSphere.norm_sq_add x
      rw [hw, norm_mul]
      nlinarith [sq_nonneg
        (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ - ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖)]
    have hη1 : (ξ : ℂ) ^ 2 ≠ 1 := by
      intro h
      apply hξ1
      have h4 : (ξ : ℂ) ^ 3 = (ξ : ℂ) ^ 2 * ξ := by ring
      rw [h, one_mul] at h4
      rw [← h4, h3]
    have hη : ((ξ : ℂ) ^ 2) ^ 2 + (ξ : ℂ) ^ 2 + 1 = 0 := by
      have h5 : ((ξ : ℂ) ^ 2 - 1) * (((ξ : ℂ) ^ 2) ^ 2 + (ξ : ℂ) ^ 2 + 1) = 0 := by
        linear_combination ((ξ : ℂ) ^ 3 + 1) * h3
      exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hη1)
    have hx'' : 1 / 4 < ((ξ : ℂ) ^ 2 * w).re := by
      have h6 : (x' : EuclideanSpace ℂ (Fin 2)) 0 * (x' : EuclideanSpace ℂ (Fin 2)) 1
          = (ξ : ℂ) ^ 2 * w := by
        rw [h₀, h₁, hw]
        ring
      rw [← h6]
      exact hx'
    have hsum : w + (ξ : ℂ) ^ 2 * w + ((ξ : ℂ) ^ 2) ^ 2 * w = 0 := by
      linear_combination w * hη
    have hre := congrArg Complex.re hsum
    rw [Complex.add_re, Complex.add_re, Complex.zero_re] at hre
    have hb : |(((ξ : ℂ) ^ 2) ^ 2 * w).re| ≤ 1 / 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_pow, norm_pow, Circle.norm_coe, one_pow, one_pow, one_mul]
      exact hwn
    have hb' := (abs_le.1 hb).1
    linarith

/-- The embedding of the solid torus `S¹ × ℂ` into the lens space `L(3, 1)`: `tubeMap` followed
by the projection. -/
def lensTubeMap (q : Circle × ℂ) : LensSpace 3 1 :=
  LensSpace.mk 3 1 (tubeMap q)

/-- The map `lensTubeMap` is an open embedding: the three translates of the tube in the sphere
are disjoint. -/
theorem isOpenEmbedding_lensTubeMap : IsOpenEmbedding lensTubeMap := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (isQuotientMap_mk.continuous.comp isOpenEmbedding_tubeMap.continuous) ?_ ?_
  · intro q q' h
    obtain ⟨k, h₀, h₁⟩ := (mk_eq_mk_iff _ _).1 h
    rw [one_mul] at h₁
    have hξ : (Circle.exp (2 * Real.pi / (3 : ℕ)) ^ k) ^ 3 = 1 := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast, Circle.exp_two_pi_div_pow_self, one_zpow]
    exact (isOpenEmbedding_tubeMap.injective
      (eq_of_rot_of_re_gt (re_tubeMap_gt q) (re_tubeMap_gt q') hξ h₀ h₁)).symm
  · exact (ComplexSphere.isOpenMap_of_cyclic isQuotientMap_mk mk_eq_mk_iff).comp
      isOpenEmbedding_tubeMap.isOpenMap

/-- The involution of the lens space is the half turn `(φ, z) ↦ (φ, -z)` in the coordinates of
the tube. -/
theorem lensInvolution_lensTubeMap (q : Circle × ℂ) :
    lensInvolution (lensTubeMap q) = lensTubeMap (q.1, -q.2) := by
  unfold lensTubeMap
  rw [lensInvolution_mk, involution_tubeMap]

/-- A fixed point of the involution of the lens space is the class of a point `(a, conj a)` of
the sphere. -/
theorem exists_mk_eq_of_lensInvolution_eq {e : LensSpace 3 1} (h : lensInvolution e = e) :
    ∃ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, LensSpace.mk 3 1 x = e ∧
      (x : EuclideanSpace ℂ (Fin 2)) 0 = conj ((x : EuclideanSpace ℂ (Fin 2)) 1) := by
  obtain ⟨x, rfl⟩ := exists_mk_eq e
  rw [lensInvolution_mk] at h
  obtain ⟨k, h₀, h₁⟩ := (mk_eq_mk_iff _ _).1 h
  rw [involution_zero] at h₀
  set ξ : Circle := Circle.exp (2 * Real.pi / (3 : ℕ)) ^ k with hξdef
  have hξ : ξ ^ 3 = 1 := by
    rw [hξdef, ← zpow_natCast, zpow_comm, zpow_natCast, Circle.exp_two_pi_div_pow_self, one_zpow]
  have h3 : (ξ : ℂ) ^ 3 = 1 := by rw [← Circle.coe_pow, hξ, Circle.coe_one]
  have hc : conj (ξ : ℂ) * (ξ : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have hsq : (ξ : ℂ) ^ 2 = conj (ξ : ℂ) := by
    linear_combination conj (ξ : ℂ) * h3 - (ξ : ℂ) ^ 2 * hc
  refine ⟨ComplexSphere.rot ξ ξ x,
    ((mk_eq_mk_iff x (ComplexSphere.rot ξ ξ x)).2 ⟨k, rfl, ?_⟩).symm, ?_⟩
  · rw [one_mul]
    rfl
  · rw [ComplexSphere.rot_zero, ComplexSphere.rot_one, map_mul, h₀, ← hsq]
    ring

/-- The fixed points of the involution of the lens space lie in the tube. -/
theorem mem_range_lensTubeMap_of_lensInvolution_eq {e : LensSpace 3 1}
    (h : lensInvolution e = e) : e ∈ range lensTubeMap := by
  obtain ⟨x, rfl, hx⟩ := exists_mk_eq_of_lensInvolution_eq h
  have hn : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 = 1 / 2 := by
    have h1 := ComplexSphere.norm_sq_add x
    have h2 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      rw [hx, RCLike.norm_conj]
    rw [← h2] at h1
    linarith
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    norm_num at h2
  have hφ : ‖(Real.sqrt 2 : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have h3 : (Real.sqrt 2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hn]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h3
  refine ⟨(⟨(Real.sqrt 2 : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 0,
    mem_sphere_zero_iff_norm.2 hφ⟩, 0), ?_⟩
  unfold lensTubeMap
  congr 1
  apply ComplexSphere.ext
  · rw [tubeMap_zero]
    simp only [Homeomorph.coe_unitBall_apply_zero, norm_zero]
    norm_num
  · rw [tubeMap_one]
    simp only [Homeomorph.coe_unitBall_apply_zero, norm_zero]
    norm_num
    rw [hx, Complex.conj_conj]

/-! ### The branched covering -/

/-- The map `lensTrefoilMap` evenly covers, with two sheets, every point of the unit sphere of
`ℝ⁴` off the image of the fixed points of the involution of `L(3, 1)` induced by
`(z, w) ↦ (conj w, conj z)`. -/
theorem isEvenlyCovered_lensTrefoilMap {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ lensTrefoilMap '' {e | lensInvolution e = e}) :
    IsEvenlyCovered lensTrefoilMap x (Fin 2) :=
  have := t2Space_lens
  BranchedCover.isEvenlyCovered_of_involution isQuotientMap_lensTrefoilMap
    continuous_lensInvolution lensInvolution_lensInvolution lensTrefoilMap_eq_iff hx

/-- **The lens space `L(3, 1)` over the 3-sphere is branched along the image of the fixed
circle.**  Near every point `b` of the image of the fixed points of the involution of `L(3, 1)`
induced by `(z, w) ↦ (conj w, conj z)`, the map `lensTrefoilMap` is `(z, t) ↦ (z², t)` in
suitable charts, which carry the image of the fixed points to the axis `z = 0`. -/
theorem exists_charts_sq_lensTrefoilMap {b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : b ∈ lensTrefoilMap '' {e | lensInvolution e = e}) :
    ∃ (e : OpenPartialHomeomorph (LensSpace 3 1) (ℂ × ℝ))
      (e' : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = lensTrefoilMap ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (lensTrefoilMap y) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, x ∈ lensTrefoilMap '' {e | lensInvolution e = e} ↔ (e' x).1 = 0 :=
  BranchedCover.exists_charts_sq_of_involution isQuotientMap_lensTrefoilMap
    continuous_lensInvolution lensInvolution_lensInvolution lensTrefoilMap_eq_iff
    isOpenEmbedding_lensTubeMap lensInvolution_lensTubeMap
    (fun _ h => mem_range_lensTubeMap_of_lensInvolution_eq h) hb

/-- The image of the fixed circle: the points `(√2 a², 2 conj a³)` with `|a|² = 1/2`, that is,
the curve `t ↦ (e^{2it}, e^{-3it}) / √2` on the Clifford torus. -/
theorem image_lensTrefoilMap_fixed :
    lensTrefoilMap '' {e | lensInvolution e = e} =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ a : ℂ, ‖a‖ ^ 2 = 1 / 2 ∧
        z₁ (y : EuclideanSpace ℝ (Fin 4)) = (Real.sqrt 2 : ℂ) * a ^ 2 ∧
        z₂ (y : EuclideanSpace ℝ (Fin 4)) = 2 * conj a ^ 3} := by
  ext y
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨x, rfl, hx⟩ := exists_mk_eq_of_lensInvolution_eq he
    have hn : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 = 1 / 2 := by
      have h1 := ComplexSphere.norm_sq_add x
      have h2 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
        rw [hx, RCLike.norm_conj]
      rw [← h2] at h1
      linarith
    have hP : invP x = (x : EuclideanSpace ℂ (Fin 2)) 0 * (x : EuclideanSpace ℂ (Fin 2)) 0 := by
      unfold invP
      rw [← hx]
    have hQ : invQ x =
        (x : EuclideanSpace ℂ (Fin 2)) 0 ^ 3 + (x : EuclideanSpace ℂ (Fin 2)) 0 ^ 3 := by
      unfold invQ
      rw [← hx]
    refine ⟨(x : EuclideanSpace ℂ (Fin 2)) 0, hn, ?_, ?_⟩
    · rw [lensTrefoilMap_mk, z₁_trefoilMap, hP, hQ, nu_diag hn]
    · rw [lensTrefoilMap_mk, z₂_trefoilMap, hP, hQ, nv_diag hn]
  · rintro ⟨a, ha, h1, h2⟩
    have hn : ‖a‖ ^ 2 + ‖conj a‖ ^ 2 = 1 := by
      rw [RCLike.norm_conj, ha]
      norm_num
    refine ⟨LensSpace.mk 3 1 (ComplexSphere.mk a (conj a) hn), ?_,
      BranchedCover.sphere_ext ?_ ?_⟩
    · show lensInvolution (LensSpace.mk 3 1 (ComplexSphere.mk a (conj a) hn)) = _
      rw [lensInvolution_mk]
      congr 1
      apply ComplexSphere.ext <;> simp
    · rw [lensTrefoilMap_mk, z₁_trefoilMap, h1]
      simp only [invP, invQ, ComplexSphere.mk_zero, ComplexSphere.mk_one, Complex.conj_conj]
      exact nu_diag ha
    · rw [lensTrefoilMap_mk, z₂_trefoilMap, h2]
      simp only [invP, invQ, ComplexSphere.mk_zero, ComplexSphere.mk_one, Complex.conj_conj]
      exact nv_diag ha

end Manifold3.TrefoilCover
