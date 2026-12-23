import Canon.Lemmas.Combinatorics.BipartiteFlow
import Canon.Lemmas.Combinatorics.BipartiteFlowFibre
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.TietzeExtension

/-!
# The Bruschlinsky group and surfaces glued along circles

The *Bruschlinsky group* of a space `X` is the group of continuous maps from `X` to the circle
modulo the maps that have a continuous logarithm.  For a compact manifold it is the first
integral cohomology group.  This file develops the part of its theory that is needed to define
the genus of the components of a compact oriented surface with boundary and to prove that the
genus is additive under gluing along boundary circles, without homology.

## Main definitions

* `Bruschlinsky.H1 X`: the group of classes of maps to the circle, `Bruschlinsky.cls u` the
  class of a map, `Bruschlinsky.pullback f` the map induced by a continuous map and
  `Bruschlinsky.degree γ` the degree of a class along a circle `γ : Circle → X`.
* `Bruschlinsky.IsCircleGluing a b n n'`: the space `Y` is the union of the images of `P` and
  `Q`, glued along finitely many circles.
* `Bruschlinsky.kernel c`: the classes with degree zero along every circle of a family, and
  `Bruschlinsky.kernelAt κ c v`: those supported on one component.
* `Bruschlinsky.IsSurface κ c sgn`: the space behaves as a compact oriented surface whose
  boundary circles are the circles `c i`: the degrees of the classes along the boundary circles
  are exactly the families whose signed sum over each component vanishes, and the classes with
  degree zero along the boundary form a finitely generated group.

## Main results

* `Bruschlinsky.pullback_eq_of_homotopic`: homotopy invariance.
* `Bruschlinsky.IsCircleGluing.exists_pullback_eq`,
  `Bruschlinsky.IsCircleGluing.exists_isBoundary_of_pullback_eq_zero`,
  `Bruschlinsky.IsCircleGluing.isBoundary_zero_iff`: the Mayer–Vietoris sequence of a gluing
  along circles.
* `Bruschlinsky.IsCircleGluing.isSurface`: gluing two surfaces along boundary circles gives a
  surface.
* `Bruschlinsky.IsCircleGluing.finite_kernel_and_finrank`: the rank of the classes with degree
  zero along the boundary of the glued surface.
* `Bruschlinsky.IsCircleGluing.finrank_kernelAt`: the same rank for one component of the glued
  surface, in terms of the components of the two pieces and the circles of the seam in it.
* `Circle.degree_eq_one_of_norm_lt`, `Circle.degree_eq_zero_of_lt_norm`: the winding number of a
  round circle about the origin is `1` when the origin is inside and `0` when it is outside.
* `Bruschlinsky.eq_zero_of_range_eq_closedBall`: the closed disc has no non-zero class.
* `Bruschlinsky.eq_zero_of_degree_pants`, `Bruschlinsky.exists_degree_pants_iff`: on the planar
  pair of pants a class with degree zero along the two inner circles is zero, and the degrees
  along the three boundary circles are the triples with `d₁ + d₂ = d₀`.
-/

open Topology unitInterval

noncomputable section

namespace Bruschlinsky

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Maps to the circle with a continuous logarithm -/

/-- A continuous map to the circle is *null* when it has a continuous logarithm: it is the
exponential of a continuous real function. -/
def IsNull (u : C(X, Circle)) : Prop :=
  ∃ F : C(X, ℝ), ∀ x, u x = Circle.exp (F x)

/-- The constant map `1` is null. -/
theorem isNull_one : IsNull (1 : C(X, Circle)) :=
  ⟨0, fun x => by simp⟩

/-- The product of two null maps is null. -/
theorem IsNull.mul {u v : C(X, Circle)} (hu : IsNull u) (hv : IsNull v) : IsNull (u * v) := by
  obtain ⟨F, hF⟩ := hu
  obtain ⟨G, hG⟩ := hv
  exact ⟨F + G, fun x => by simp [hF, hG, Circle.exp_add]⟩

/-- The inverse of a null map is null. -/
theorem IsNull.inv {u : C(X, Circle)} (hu : IsNull u) : IsNull u⁻¹ := by
  obtain ⟨F, hF⟩ := hu
  exact ⟨-F, fun x => by simp [hF, Circle.exp_neg]⟩

/-- A null map composed with a continuous map is null. -/
theorem IsNull.comp {u : C(X, Circle)} (hu : IsNull u) (f : C(Y, X)) : IsNull (u.comp f) := by
  obtain ⟨F, hF⟩ := hu
  exact ⟨F.comp f, fun y => by simp [hF]⟩

/-- A map to the circle that is the end of a homotopy starting at a null map is null. -/
theorem IsNull.of_homotopy (H : C(I × X, Circle)) {u v : C(X, Circle)} (h0 : ∀ x, H (0, x) = u x)
    (h1 : ∀ x, H (1, x) = v x) (hu : IsNull u) : IsNull v := by
  obtain ⟨F, hF⟩ := hu
  have H0 : ∀ x, H (0, x) = Circle.exp (F x) := fun x => by rw [h0, hF]
  let L := Circle.isCoveringMap_exp.liftHomotopy H F H0
  have hL : ∀ p, Circle.exp (L p) = H p :=
    fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H F H0) p
  exact ⟨⟨fun x => L (1, x), by fun_prop⟩, fun x => by simp [hL, h1]⟩

/-- Homotopic maps to the circle are null together. -/
theorem isNull_iff_of_homotopic {u v : C(X, Circle)} (h : u.Homotopic v) : IsNull u ↔ IsNull v := by
  obtain ⟨H⟩ := h
  constructor
  · exact IsNull.of_homotopy ⟨fun p => H p, H.continuous⟩ (fun x => by simp) (fun x => by simp)
  · exact IsNull.of_homotopy ⟨fun p => H.symm p, H.symm.continuous⟩ (fun x => by simp)
      (fun x => by simp)

/-- A constant map to the circle is null. -/
theorem isNull_const (z : Circle) : IsNull (ContinuousMap.const X z) := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  exact ⟨ContinuousMap.const X t, fun x => by simp [ht]⟩

/-- Every map from a contractible space to the circle is null. -/
theorem isNull_of_contractibleSpace [ContractibleSpace X] (u : C(X, Circle)) : IsNull u := by
  obtain ⟨x₀, ⟨H⟩⟩ := (id_nullhomotopic X)
  have h : u.Homotopic (ContinuousMap.const X (u x₀)) := by
    have := (ContinuousMap.Homotopic.refl u).comp ⟨H⟩
    simpa using this
  exact (isNull_iff_of_homotopic h).2 (isNull_const _)

/-- A self-map of the circle is null exactly when its degree is zero. -/
theorem isNull_iff_degree_eq_zero {u : C(Circle, Circle)} : IsNull u ↔ Circle.degree u = 0 := by
  constructor
  · rintro ⟨F, hF⟩
    refine Circle.degree_eq_of_lift (F := fun t => F (Circle.exp t)) (by fun_prop)
      (fun t => (hF _).symm) (t := 0) ?_
    simp [Circle.exp_two_pi]
  · intro h
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h
    exact ⟨φ, hφ⟩

/-! ### The group of classes -/

variable (X) in
/-- The null maps form a subgroup of the group of continuous maps to the circle. -/
def nullSubgroup : Subgroup C(X, Circle) where
  carrier := {u | IsNull u}
  mul_mem' := IsNull.mul
  one_mem' := isNull_one
  inv_mem' := IsNull.inv

/-- Membership in the subgroup of null maps. -/
@[simp]
theorem mem_nullSubgroup {u : C(X, Circle)} : u ∈ nullSubgroup X ↔ IsNull u :=
  Iff.rfl

variable (X) in
/-- The **Bruschlinsky group** of a space: continuous maps to the circle up to maps with a
continuous logarithm, written additively.  For a compact manifold it is the first integral
cohomology group. -/
abbrev H1 : Type _ :=
  Additive C(X, Circle) ⧸ (nullSubgroup X).toAddSubgroup

/-- The class of a map to the circle. -/
def cls (u : C(X, Circle)) : H1 X :=
  QuotientAddGroup.mk (Additive.ofMul u)

/-- Every class is the class of a map to the circle. -/
theorem cls_surjective : Function.Surjective (cls : C(X, Circle) → H1 X) := by
  intro a
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
  exact ⟨Additive.toMul u, rfl⟩

/-- The class of a product is the sum of the classes. -/
@[simp]
theorem cls_mul (u v : C(X, Circle)) : cls (u * v) = cls u + cls v :=
  rfl

/-- The class of the constant map `1` is zero. -/
@[simp]
theorem cls_one : cls (1 : C(X, Circle)) = 0 :=
  rfl

/-- The class of the inverse is the opposite class. -/
@[simp]
theorem cls_inv (u : C(X, Circle)) : cls u⁻¹ = -cls u :=
  rfl

/-- The class of a quotient is the difference of the classes. -/
@[simp]
theorem cls_div (u v : C(X, Circle)) : cls (u / v) = cls u - cls v := by
  rw [div_eq_mul_inv, cls_mul, cls_inv, sub_eq_add_neg]

/-- A class vanishes exactly when the map is null. -/
theorem cls_eq_zero_iff {u : C(X, Circle)} : cls u = 0 ↔ IsNull u :=
  QuotientAddGroup.eq_zero_iff _

/-- Two maps have the same class exactly when their quotient is null. -/
theorem cls_eq_cls_iff {u v : C(X, Circle)} : cls u = cls v ↔ IsNull (u / v) := by
  rw [← sub_eq_zero, ← cls_div, cls_eq_zero_iff]

/-- The class of a power is the multiple of the class. -/
theorem cls_zsmul (n : ℤ) (u : C(X, Circle)) : cls (u ^ n) = n • cls u :=
  rfl

/-- The map induced on classes by a continuous map, in the opposite direction. -/
def pullback (f : C(X, Y)) : H1 Y →ₗ[ℤ] H1 X :=
  (QuotientAddGroup.map (nullSubgroup Y).toAddSubgroup (nullSubgroup X).toAddSubgroup
    (MonoidHom.toAdditive (ContinuousMap.compMonoidHom' f))
    (fun u (hu : IsNull (Additive.toMul u)) =>
      (IsNull.comp hu f : IsNull ((Additive.toMul u).comp f)))).toIntLinearMap

/-- The pullback of the class of `u` is the class of `u ∘ f`. -/
@[simp]
theorem pullback_cls (f : C(X, Y)) (u : C(Y, Circle)) : pullback f (cls u) = cls (u.comp f) :=
  rfl

/-- The pullback along the identity is the identity. -/
@[simp]
theorem pullback_id (a : H1 X) : pullback (ContinuousMap.id X) a = a := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  rfl

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem pullback_comp (f : C(X, Y)) (g : C(Y, Z)) (a : H1 Z) :
    pullback (g.comp f) a = pullback f (pullback g a) := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  rfl

/-- Homotopic maps induce the same map on classes. -/
theorem pullback_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (a : H1 Y) :
    pullback f a = pullback g a := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  obtain ⟨H⟩ := h
  rw [pullback_cls, pullback_cls, cls_eq_cls_iff]
  refine IsNull.of_homotopy (u := 1)
    ⟨fun p => u (f p.2) / u (H p),
      (u.continuous.comp (f.continuous.comp continuous_snd)).div'
        (u.continuous.comp H.continuous)⟩ (fun x => by simp)
    (fun x => by simp) isNull_one

/-- A homeomorphism induces an isomorphism on classes. -/
def pullbackEquiv (e : X ≃ₜ Y) : H1 Y ≃ₗ[ℤ] H1 X :=
  LinearEquiv.ofLinearMap (pullback (e : C(X, Y))) (pullback (e.symm : C(Y, X)))
    (LinearMap.ext fun a => by
      obtain ⟨u, rfl⟩ := cls_surjective a
      simp only [LinearMap.comp_apply, pullback_cls, LinearMap.id_apply]
      congr 1
      ext x
      simp)
    (LinearMap.ext fun a => by
      obtain ⟨u, rfl⟩ := cls_surjective a
      simp only [LinearMap.comp_apply, pullback_cls, LinearMap.id_apply]
      congr 1
      ext x
      simp)

/-- The isomorphism induced by a homeomorphism is the pullback along it. -/
@[simp]
theorem pullbackEquiv_apply (e : X ≃ₜ Y) (a : H1 Y) :
    pullbackEquiv e a = pullback (e : C(X, Y)) a :=
  rfl

/-! ### Degrees along circles -/

/-- The degree of a class along a circle `γ : Circle → X`: the degree of the self-map `u ∘ γ` of
the circle, for any map `u` in the class. -/
def degree (γ : C(Circle, X)) : H1 X →ₗ[ℤ] ℤ :=
  (QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun u : Additive C(X, Circle) => Circle.degree ((Additive.toMul u).comp γ))
      (fun u v => by
        have h := Circle.degree_zpow_mul_zpow ((Additive.toMul u).comp γ)
          ((Additive.toMul v).comp γ) 1 1
        simp only [zpow_one, one_mul] at h
        rw [← h]
        rfl))
    (fun u hu => isNull_iff_degree_eq_zero.1 (IsNull.comp hu γ))).toIntLinearMap

/-- The degree of the class of `u` along `γ` is the degree of `u ∘ γ`. -/
@[simp]
theorem degree_cls (γ : C(Circle, X)) (u : C(X, Circle)) :
    degree γ (cls u) = Circle.degree (u.comp γ) :=
  rfl

/-- The degree of a pulled back class along `γ` is the degree along `f ∘ γ`. -/
theorem degree_pullback (f : C(X, Y)) (γ : C(Circle, X)) (a : H1 Y) :
    degree γ (pullback f a) = degree (f.comp γ) a := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  rfl

/-- Homotopic circles give the same degrees. -/
theorem degree_eq_of_homotopic {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') (a : H1 X) :
    degree γ a = degree γ' a := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  exact Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl u).comp h)

/-- The degree on the circle itself identifies the classes of the circle with the integers. -/
theorem degree_id_injective :
    Function.Injective (degree (ContinuousMap.id Circle) : H1 Circle → ℤ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨u, rfl⟩ := cls_surjective a
  exact cls_eq_zero_iff.2 (isNull_iff_degree_eq_zero.2 ha)

/-! ### Gluing along circles -/

variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  {E : Type*}

/-- The space `Y` is obtained from the spaces `P` and `Q` by gluing them along finitely many
circles: `a : P → Y` and `b : Q → Y` are injective and cover `Y`, and a point of `P` and a point
of `Q` have the same image exactly when they are the same point `z` of one of the circles
`n e : Circle → P`, `n' e : Circle → Q`. -/
structure IsCircleGluing (a : C(P, Y)) (b : C(Q, Y)) (n : E → C(Circle, P))
    (n' : E → C(Circle, Q)) : Prop where
  injective_left : Function.Injective a
  injective_right : Function.Injective b
  cover : ∀ y, (∃ p, a p = y) ∨ ∃ q, b q = y
  comm : ∀ e z, a (n e z) = b (n' e z)
  eq_imp : ∀ p q, a p = b q → ∃ e z, n e z = p ∧ n' e z = q
  injective_seam : Function.Injective fun x : E × Circle => n' x.1 x.2

namespace IsCircleGluing

variable {a : C(P, Y)} {b : C(Q, Y)} {n : E → C(Circle, P)} {n' : E → C(Circle, Q)}

section Paste

variable [CompactSpace P] [CompactSpace Q] [T2Space Y] (h : IsCircleGluing a b n n')
include h

/-- The two pieces together map onto the glued space by a quotient map. -/
theorem isQuotientMap :
    IsQuotientMap (⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩ : C(P ⊕ Q, Y)) := by
  have hc : Continuous (Sum.elim a b : P ⊕ Q → Y) := a.continuous.sumElim b.continuous
  refine hc.isClosedMap.isQuotientMap hc ?_
  intro y
  rcases h.cover y with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨Sum.inl p, rfl⟩
  · exact ⟨Sum.inr q, rfl⟩

/-- Maps on the two pieces that agree along the circles paste to a map on the glued space. -/
theorem exists_paste {Z : Type*} [TopologicalSpace Z] (f : C(P, Z)) (g : C(Q, Z))
    (hfg : ∀ e z, f (n e z) = g (n' e z)) :
    ∃ w : C(Y, Z), (∀ p, w (a p) = f p) ∧ ∀ q, w (b q) = g q := by
  let π : C(P ⊕ Q, Y) := ⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩
  let G : C(P ⊕ Q, Z) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have hfac : Function.FactorsThrough G π := by
    rintro (p | q) (p' | q') hpq
    · change a p = a p' at hpq
      change f p = f p'
      rw [h.injective_left hpq]
    · change a p = b q' at hpq
      change f p = g q'
      obtain ⟨e, z, rfl, rfl⟩ := h.eq_imp p q' hpq
      exact hfg e z
    · change b q = a p' at hpq
      change g q = f p'
      obtain ⟨e, z, rfl, rfl⟩ := h.eq_imp p' q hpq.symm
      exact (hfg e z).symm
    · change b q = b q' at hpq
      change g q = g q'
      rw [h.injective_right hpq]
  refine ⟨h.isQuotientMap.lift G hfac, fun p => ?_, fun q => ?_⟩
  · exact congrArg (fun k : C(P ⊕ Q, Z) => k (Sum.inl p)) (h.isQuotientMap.lift_comp G hfac)
  · exact congrArg (fun k : C(P ⊕ Q, Z) => k (Sum.inr q)) (h.isQuotientMap.lift_comp G hfac)

omit [CompactSpace P] [CompactSpace Q] [T2Space Y] in
/-- A map on the glued space is determined by its restrictions to the two pieces. -/
theorem ext {Z : Type*} {w w' : Y → Z} (ha : ∀ p, w (a p) = w' (a p))
    (hb : ∀ q, w (b q) = w' (b q)) : w = w' := by
  funext y
  rcases h.cover y with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact ha p
  · exact hb q

end Paste

section MayerVietoris

variable [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E]
  (h : IsCircleGluing a b n n')
include h

omit [CompactSpace P] [T2Space Y] in
/-- Real functions on the circles of the seam extend to the second piece. -/
theorem exists_extension_seam (g : E → C(Circle, ℝ)) :
    ∃ G : C(Q, ℝ), ∀ e z, G (n' e z) = g e z := by
  let _ : TopologicalSpace E := ⊥
  have _ : DiscreteTopology E := ⟨rfl⟩
  have hcont : Continuous fun x : E × Circle => n' x.1 x.2 :=
    continuous_prod_of_discrete_left.2 fun e => (n' e).continuous
  have hemb : IsClosedEmbedding fun x : E × Circle => n' x.1 x.2 :=
    hcont.isClosedEmbedding h.injective_seam
  let g' : C(E × Circle, ℝ) :=
    ⟨fun x => g x.1 x.2, continuous_prod_of_discrete_left.2 fun e => (g e).continuous⟩
  obtain ⟨G, hG⟩ := g'.exists_extension' hemb
  exact ⟨G, fun e z => congrFun hG (e, z)⟩

/-- **Mayer–Vietoris, gluing of classes.**  Classes on the two pieces with the same degrees
along the circles of the seam come from a class on the glued space. -/
theorem exists_pullback_eq (α : H1 P) (β : H1 Q)
    (hαβ : ∀ e, degree (n e) α = degree (n' e) β) :
    ∃ γ : H1 Y, pullback a γ = α ∧ pullback b γ = β := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  obtain ⟨v, rfl⟩ := cls_surjective β
  have h1 : ∀ e, IsNull ((u.comp (n e)) / (v.comp (n' e))) := fun e => by
    rw [← cls_eq_cls_iff]
    refine degree_id_injective ?_
    have := hαβ e
    simpa [degree_cls] using this
  choose g hg using h1
  obtain ⟨G, hG⟩ := h.exists_extension_seam g
  let v' : C(Q, Circle) := v * Circle.exp.comp G
  obtain ⟨w, hwa, hwb⟩ := h.exists_paste u v' fun e z => by
    have := hg e z
    simp only [ContinuousMap.div_apply, ContinuousMap.comp_apply] at this
    simp only [v', ContinuousMap.mul_apply, ContinuousMap.comp_apply, hG, ← this]
    simp
  refine ⟨cls w, ?_, ?_⟩
  · rw [pullback_cls]
    congr 1
    ext p
    simp [hwa]
  · rw [pullback_cls]
    have : w.comp b = v' := by
      ext q
      simp [hwb]
    rw [this, cls_mul]
    have hnull : IsNull (Circle.exp.comp G) := ⟨G, fun x => rfl⟩
    rw [cls_eq_zero_iff.2 hnull, add_zero]

/-- The classes on the glued space which the integers `f e`, one for each circle of the seam,
determine: the class of a map that is `1` on the first piece and `exp ∘ F` on the second, for
a real function `F` with the constant value `f e * 2π` on the circle `e`. -/
def IsBoundary (_h : IsCircleGluing a b n n') (f : E → ℤ) (γ : H1 Y) : Prop :=
  ∃ (F : C(Q, ℝ)) (w : C(Y, Circle)), (∀ e z, F (n' e z) = f e * (2 * Real.pi)) ∧
    (∀ p, w (a p) = 1) ∧ (∀ q, w (b q) = Circle.exp (F q)) ∧ cls w = γ

/-- Every family of integers on the circles of the seam has a boundary class. -/
theorem exists_isBoundary (f : E → ℤ) : ∃ γ, h.IsBoundary f γ := by
  obtain ⟨F, hF⟩ := h.exists_extension_seam fun e =>
    ContinuousMap.const Circle (f e * (2 * Real.pi))
  obtain ⟨w, hwa, hwb⟩ := h.exists_paste (1 : C(P, Circle)) (Circle.exp.comp F) fun e z => by
    simp only [ContinuousMap.one_apply, ContinuousMap.comp_apply, hF, ContinuousMap.const_apply]
    rw [Circle.exp_int_mul_two_pi]
  exact ⟨cls w, F, w, fun e z => by simp [hF], fun p => by simp [hwa], fun q => by simp [hwb], rfl⟩

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E] in
/-- Boundary classes add up. -/
theorem IsBoundary.add {f g : E → ℤ} {γ γ' : H1 Y} (hf : h.IsBoundary f γ)
    (hg : h.IsBoundary g γ') : h.IsBoundary (f + g) (γ + γ') := by
  obtain ⟨F, w, hF, hwa, hwb, rfl⟩ := hf
  obtain ⟨G, w', hG, hwa', hwb', rfl⟩ := hg
  refine ⟨F + G, w * w', fun e z => ?_, fun p => ?_, fun q => ?_, by simp⟩
  · simp [hF, hG]
    ring
  · simp [hwa, hwa']
  · simp [hwb, hwb', Circle.exp_add]

omit [T2Space Q] [Finite E] in
/-- A family of integers on the circles of the seam has only one boundary class. -/
theorem IsBoundary.eq {f : E → ℤ} {γ γ' : H1 Y} (hf : h.IsBoundary f γ)
    (hg : h.IsBoundary f γ') : γ = γ' := by
  obtain ⟨F, w, hF, hwa, hwb, rfl⟩ := hf
  obtain ⟨G, w', hG, hwa', hwb', rfl⟩ := hg
  rw [cls_eq_cls_iff]
  obtain ⟨D, hDa, hDb⟩ := h.exists_paste (0 : C(P, ℝ)) (F - G) fun e z => by
    simp [hF, hG]
  refine ⟨D, fun y => ?_⟩
  rcases h.cover y with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · simp [hwa, hwa', hDa]
  · simp [hwb, hwb', hDb, Circle.exp_sub]

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E] in
/-- The boundary classes restrict to zero on both pieces. -/
theorem IsBoundary.pullback_eq_zero {f : E → ℤ} {γ : H1 Y} (hf : h.IsBoundary f γ) :
    pullback a γ = 0 ∧ pullback b γ = 0 := by
  obtain ⟨F, w, hF, hwa, hwb, rfl⟩ := hf
  constructor
  · rw [pullback_cls, cls_eq_zero_iff]
    exact ⟨0, fun p => by simp [hwa]⟩
  · rw [pullback_cls, cls_eq_zero_iff]
    exact ⟨F, fun q => by simp [hwb]⟩

/-- **Mayer–Vietoris, exactness at the glued space.**  A class on the glued space that
restricts to zero on both pieces is a boundary class. -/
theorem exists_isBoundary_of_pullback_eq_zero {γ : H1 Y} (ha : pullback a γ = 0)
    (hb : pullback b γ = 0) : ∃ f : E → ℤ, h.IsBoundary f γ := by
  obtain ⟨w, rfl⟩ := cls_surjective γ
  rw [pullback_cls, cls_eq_zero_iff] at ha hb
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  have h1 : ∀ e, ∃ m : ℤ, ∀ z, B (n' e z) = A (n e z) + m * (2 * Real.pi) := fun e =>
    Circle.exists_int_of_exp_eq (F := fun z => B (n' e z)) (G := fun z => A (n e z))
      (by fun_prop) (by fun_prop) fun z => by
        have h2 := hB (n' e z)
        have h3 := hA (n e z)
        simp only [ContinuousMap.comp_apply] at h2 h3
        rw [← h2, ← h3, h.comm]
  choose f hf using h1
  obtain ⟨A', hA'⟩ := h.exists_extension_seam fun e => A.comp (n e)
  obtain ⟨Â, hÂa, hÂb⟩ := h.exists_paste A A' fun e z => by simp [hA']
  refine ⟨f, B - A', w / Circle.exp.comp Â, fun e z => ?_, fun p => ?_, fun q => ?_, ?_⟩
  · simp [hA', hf]
  · have := hA p
    simp only [ContinuousMap.comp_apply] at this
    simp [hÂa, this]
  · have := hB q
    simp only [ContinuousMap.comp_apply] at this
    simp [hÂb, this, Circle.exp_sub]
  · have hnull : IsNull (Circle.exp.comp Â) := ⟨Â, fun x => rfl⟩
    rw [cls_div, cls_eq_zero_iff.2 hnull, sub_zero]

end MayerVietoris

end IsCircleGluing

end Bruschlinsky

open Module

/-- helper: rank of a submodule through a map, over the integers -/
theorem Submodule.finite_and_finrank_eq_of_map {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (S : Submodule ℤ M) (f : M →ₗ[ℤ] N)
    (h1 : Module.Finite ℤ ↥(S ⊓ LinearMap.ker f)) (h2 : Module.Finite ℤ ↥(S.map f)) :
    Module.Finite ℤ S ∧
      finrank ℤ S = finrank ℤ ↥(S ⊓ LinearMap.ker f) + finrank ℤ ↥(S.map f) := by
  let g : S →ₗ[ℤ] N := f.domRestrict S
  have hker : LinearMap.ker g = Submodule.comap S.subtype (S ⊓ LinearMap.ker f) := by
    ext x
    simp [g, LinearMap.mem_ker]
  have hrange : LinearMap.range g = S.map f := by
    ext y
    simp [g, Submodule.mem_map]
  let e1 : ↥(LinearMap.ker g) ≃ₗ[ℤ] ↥(S ⊓ LinearMap.ker f) :=
    (LinearEquiv.ofEq _ _ hker).trans (Submodule.comapSubtypeEquivOfLe inf_le_left)
  let e2 : (↥S ⧸ LinearMap.ker g) ≃ₗ[ℤ] ↥(S.map f) :=
    g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)
  have : Module.Finite ℤ ↥(LinearMap.ker g) := Module.Finite.equiv e1.symm
  have : Module.Finite ℤ (↥S ⧸ LinearMap.ker g) := Module.Finite.equiv e2.symm
  have hfin : Module.Finite ℤ S := Module.Finite.of_submodule_quotient (LinearMap.ker g)
  refine ⟨hfin, ?_⟩
  have h3 := (LinearMap.ker g).finrank_quotient_add_finrank
  rw [e2.finrank_eq, e1.finrank_eq] at h3
  omega

/-- A sum over the indices with a given image, summed over the images with a given property. -/
theorem Finset.sum_filter_sum_filter_eq {ι V K M : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    [DecidableEq K] [AddCommMonoid M] (g : ι → V) (q : V → K) (k : K) (f : ι → M) :
    ∑ v with q v = k, ∑ i with g i = v, f i = ∑ i with q (g i) = k, f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => q (g i) = k)
    (t := Finset.univ.filter fun v => q v = k) (g := g) (fun i hi => by simpa using hi)]
  refine Finset.sum_congr rfl fun v hv => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  constructor
  · rintro rfl
    exact ⟨hv, rfl⟩
  · exact fun h => h.2

/-- A filtered sum over a disjoint union of two index types splits. -/
theorem Finset.sum_filter_sum_type {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (p : α ⊕ β → Prop) [DecidablePred p] (f : α ⊕ β → M) :
    ∑ j with p j, f j =
      ∑ i with p (Sum.inl i), f (Sum.inl i) + ∑ o with p (Sum.inr o), f (Sum.inr o) := by
  simp only [Finset.sum_filter]
  exact Fintype.sum_sum_type _

/-- The product of two finitely generated subgroups is finitely generated, and its rank is the
sum of the ranks. -/
theorem Submodule.finite_prod_and_finrank_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : Submodule ℤ M) (q : Submodule ℤ N) [Module.Finite ℤ p] [Module.Finite ℤ q] :
    Module.Finite ℤ ↥(p.prod q) ∧ finrank ℤ ↥(p.prod q) = finrank ℤ p + finrank ℤ q := by
  have h1 : p.prod q ⊓ LinearMap.ker (LinearMap.fst ℤ M N) = q.map (LinearMap.inr ℤ M N) := by
    rw [Submodule.map_inr]
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_prod, LinearMap.mem_ker, LinearMap.fst_apply,
      Submodule.mem_bot]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨h3 ▸ p.zero_mem, h2⟩, h3⟩
  have h2 : (p.prod q).map (LinearMap.fst ℤ M N) = p := Submodule.prod_map_fst p q
  let e := Submodule.equivMapOfInjective (LinearMap.inr ℤ M N) LinearMap.inr_injective q
  obtain ⟨f, hf⟩ := Submodule.finite_and_finrank_eq_of_map (p.prod q) (LinearMap.fst ℤ M N)
    (by rw [h1]; exact Module.Finite.equiv e) (by rw [h2]; infer_instance)
  rw [h1, h2, ← e.finrank_eq] at hf
  exact ⟨f, by omega⟩

namespace Bruschlinsky

variable {X : Type*} [TopologicalSpace X]

/-! ### Labels of connected components -/

/-- The map `κ` names the connected components of the space: it is locally constant and its
fibres are connected (in particular not empty). -/
structure IsComponentMap {V : Type*} (κ : X → V) : Prop where
  isLocallyConstant : IsLocallyConstant κ
  isConnected_fiber : ∀ v, IsConnected (κ ⁻¹' {v})

namespace IsComponentMap

variable {V : Type*} {κ : X → V} (hκ : IsComponentMap κ)
include hκ

/-- A map naming the components takes every value. -/
theorem surjective : Function.Surjective κ := fun v =>
  let ⟨x, hx⟩ := (hκ.isConnected_fiber v).nonempty
  ⟨x, hx⟩

/-- A locally constant function is a function of the label. -/
theorem exists_eq_comp {A : Type*} {g : X → A} (hg : IsLocallyConstant g) :
    ∃ f : V → A, ∀ x, g x = f (κ x) := by
  choose pt hpt using hκ.surjective
  refine ⟨fun v => g (pt v), fun x => ?_⟩
  exact hg.apply_eq_of_isPreconnected (hκ.isConnected_fiber (κ x)).isPreconnected rfl (hpt (κ x))

/-- The label is constant along a map from a connected space. -/
theorem apply_eq_of_connectedSpace {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (γ : C(T, X)) (x y : T) : κ (γ x) = κ (γ y) :=
  (hκ.isLocallyConstant.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace x y

end IsComponentMap


/-- The quotient map onto the set of connected components of a locally connected space names
its components. -/
theorem isComponentMap_mk [LocallyConnectedSpace X] :
    IsComponentMap (ConnectedComponents.mk : X → ConnectedComponents X) where
  isLocallyConstant := fun s =>
    (isOpen_discrete s).preimage ConnectedComponents.continuous_coe
  isConnected_fiber := fun v => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent

section Union

variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  [CompactSpace P] [CompactSpace Q] [T2Space Y]

/-- **The components of a union.**  Let the space `Y` be covered by the images of two compact
spaces `P` and `Q` under injective continuous maps, and let `κ` send the components of `P` and
of `Q` to the components of `Y` that contain their images.  If `r` relates the component of `p`
to the component of `q` whenever `p` and `q` have the same image, then two components of the
pieces that lie in the same component of `Y` are joined by a chain of related components. -/
theorem eqvGen_of_componentMap_eq {V V' K : Type*} {κP : P → V} {κQ : Q → V'} {κY : Y → K}
    (hP : IsComponentMap κP) (hQ : IsComponentMap κQ) (hY : IsComponentMap κY) (a : C(P, Y))
    (b : C(Q, Y)) (ha : Function.Injective a) (hb : Function.Injective b)
    (hcover : ∀ y, (∃ p, a p = y) ∨ ∃ q, b q = y) (κ : V ⊕ V' → K)
    (hκa : ∀ p, κ (Sum.inl (κP p)) = κY (a p)) (hκb : ∀ q, κ (Sum.inr (κQ q)) = κY (b q))
    (r : V ⊕ V' → V ⊕ V' → Prop)
    (hseam : ∀ p q, a p = b q → r (Sum.inl (κP p)) (Sum.inr (κQ q))) (x y : V ⊕ V')
    (hxy : κ x = κ y) : Relation.EqvGen r x y := by
  -- the union of the pieces in a class of the relation, and of the other pieces
  let U : Set (V ⊕ V') → Set Y := fun C =>
    a '' (κP ⁻¹' (Sum.inl ⁻¹' C)) ∪ b '' (κQ ⁻¹' (Sum.inr ⁻¹' C))
  have hU : ∀ C, IsClosed (U C) := fun C => by
    refine IsClosed.union ?_ ?_
    · exact ((isOpen_compl_iff.1 (hP.isLocallyConstant (Sum.inl ⁻¹' C)ᶜ)).isCompact.image
        a.continuous).isClosed
    · exact ((isOpen_compl_iff.1 (hQ.isLocallyConstant (Sum.inr ⁻¹' C)ᶜ)).isCompact.image
        b.continuous).isClosed
  set C : Set (V ⊕ V') := {z | Relation.EqvGen r x z} with hC
  have hcov : (Set.univ : Set Y) ⊆ U C ∪ U Cᶜ := by
    intro y _
    rcases hcover y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · by_cases hp : Sum.inl (κP p) ∈ C
      · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
      · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
    · by_cases hq : Sum.inr (κQ q) ∈ C
      · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
      · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
  have hmem : ∀ y, y ∈ U C → ∀ z : V ⊕ V',
      (∃ p, a p = y ∧ Sum.inl (κP p) = z) ∨ (∃ q, b q = y ∧ Sum.inr (κQ q) = z) → z ∈ C := by
    rintro y (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩) z (⟨p', hp', rfl⟩ | ⟨q', hq', rfl⟩)
    · rw [ha hp']
      exact hp
    · exact Relation.EqvGen.trans _ _ _ hp (Relation.EqvGen.rel _ _ (hseam p q' hq'.symm))
    · exact Relation.EqvGen.trans _ _ _ hq
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hseam p' q hp')))
    · rw [hb hq']
      exact hq
  have hdisj : ∀ y, y ∈ U C → y ∉ U Cᶜ := by
    rintro y hy (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hp (hmem _ hy _ (Or.inl ⟨p, rfl, rfl⟩))
    · exact hq (hmem _ hy _ (Or.inr ⟨q, rfl, rfl⟩))
  -- a point of the piece `x` and a point of the piece `y`
  have hpt : ∀ z : V ⊕ V', ∃ y, κY y = κ z ∧
      ((∃ p, a p = y ∧ Sum.inl (κP p) = z) ∨ ∃ q, b q = y ∧ Sum.inr (κQ q) = z) := by
    rintro (v | v')
    · obtain ⟨p, rfl⟩ := hP.surjective v
      exact ⟨a p, (hκa p).symm, Or.inl ⟨p, rfl, rfl⟩⟩
    · obtain ⟨q, rfl⟩ := hQ.surjective v'
      exact ⟨b q, (hκb q).symm, Or.inr ⟨q, rfl, rfl⟩⟩
  obtain ⟨yx, hyx, hyx'⟩ := hpt x
  obtain ⟨yy, hyy, hyy'⟩ := hpt y
  have hxU : yx ∈ U C := by
    rcases hyx' with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq⟩
    · exact Or.inl ⟨p, by rw [Set.mem_preimage, Set.mem_preimage, hp]; exact Relation.EqvGen.refl x,
        rfl⟩
    · exact Or.inr ⟨q, by rw [Set.mem_preimage, Set.mem_preimage, hq]; exact Relation.EqvGen.refl x,
        rfl⟩
  have hfib := isPreconnected_iff_subset_of_disjoint_closed.1
    (hY.isConnected_fiber (κ x)).isPreconnected (U C) (U Cᶜ) (hU C) (hU Cᶜ)
    (fun y _ => hcov (Set.mem_univ y))
    (by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hy1, hy2⟩
      exact hdisj y hy1 hy2)
  have hsub : κY ⁻¹' {κ x} ⊆ U C := by
    rcases hfib with h1 | h1
    · exact h1
    · exact absurd (h1 hyx) (hdisj yx hxU)
  exact hmem yy (hsub (by rw [Set.mem_preimage, hyy, hxy]; rfl)) y hyy'

end Union

/-- A continuous real function whose values are integer multiples of `2π` is `2π` times a
locally constant integer function. -/
theorem exists_isLocallyConstant_of_exp_eq_one (G : C(X, ℝ)) (hG : ∀ x, Circle.exp (G x) = 1) :
    ∃ g : X → ℤ, IsLocallyConstant g ∧ ∀ x, G x = g x * (2 * Real.pi) := by
  have h1 : ∀ x, ∃ m : ℤ, G x = m * (2 * Real.pi) := fun x => by
    have := hG x
    rw [← Circle.exp_zero, Circle.exp_eq_exp] at this
    obtain ⟨m, hm⟩ := this
    exact ⟨m, by rw [hm, zero_add]⟩
  choose g hg using h1
  refine ⟨g, ?_, hg⟩
  rw [IsLocallyConstant.iff_continuous]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : (fun x => ((g x : ℤ) : ℝ)) = fun x => G x / (2 * Real.pi) := by
    funext x
    rw [hg x, mul_div_assoc, div_self hpi, mul_one]
  have h3 : Continuous fun x => ((g x : ℤ) : ℝ) := by
    rw [h2]
    exact G.continuous.div_const _
  exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h3

namespace IsCircleGluing

variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  {E : Type*} {a : C(P, Y)} {b : C(Q, Y)} {n : E → C(Circle, P)} {n' : E → C(Circle, Q)}
  [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E]
  (h : IsCircleGluing a b n n')
include h

/-- **Mayer–Vietoris, the kernel of the boundary.**  The boundary class of the integers `f e`
vanishes exactly when `f e` is the difference of the values, at the two sides of the circle
`e`, of integer functions of the components of the two pieces. -/
theorem isBoundary_zero_iff {V V' : Type*} {κP : P → V} {κQ : Q → V'}
    (hP : IsComponentMap κP) (hQ : IsComponentMap κQ) (f : E → ℤ) :
    h.IsBoundary f 0 ↔
      ∃ (g : V → ℤ) (g' : V' → ℤ), ∀ e, f e = g (κP (n e 1)) - g' (κQ (n' e 1)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · rintro ⟨F, w, hF, hwa, hwb, hw⟩
    obtain ⟨G, hG⟩ := cls_eq_zero_iff.1 hw
    obtain ⟨g₀, hg₀, hg₀'⟩ := exists_isLocallyConstant_of_exp_eq_one (G.comp a) fun p => by
      rw [ContinuousMap.comp_apply, ← hG, hwa]
    obtain ⟨g₁, hg₁, hg₁'⟩ := exists_isLocallyConstant_of_exp_eq_one (G.comp b - F) fun q => by
      rw [ContinuousMap.sub_apply, ContinuousMap.comp_apply, Circle.exp_sub, ← hG, hwb,
        div_self']
    obtain ⟨g, hg⟩ := hP.exists_eq_comp hg₀
    obtain ⟨g', hg'⟩ := hQ.exists_eq_comp hg₁
    refine ⟨g, g', fun e => ?_⟩
    have h1 := hg₀' (n e 1)
    have h2 := hg₁' (n' e 1)
    simp only [ContinuousMap.comp_apply, ContinuousMap.sub_apply] at h1 h2
    rw [h.comm] at h1
    rw [hF] at h2
    rw [← hg, ← hg']
    have h3 : ((f e : ℤ) : ℝ) * (2 * Real.pi) = ((g₀ (n e 1) - g₁ (n' e 1) : ℤ) : ℝ) *
        (2 * Real.pi) := by
      push_cast
      linarith
    exact_mod_cast mul_right_cancel₀ hpi h3
  · rintro ⟨g, g', hgg'⟩
    obtain ⟨γ, hγ⟩ := h.exists_isBoundary f
    obtain ⟨F, w, hF, hwa, hwb, rfl⟩ := id hγ
    suffices hnull : IsNull w by
      rw [cls_eq_zero_iff.2 hnull] at hγ
      exact hγ
    let GP : C(P, ℝ) := ⟨fun p => g (κP p) * (2 * Real.pi),
      (IsLocallyConstant.continuous
        (hP.isLocallyConstant.comp fun v => (g v : ℝ) * (2 * Real.pi)))⟩
    let GQ : C(Q, ℝ) := F + ⟨fun q => g' (κQ q) * (2 * Real.pi),
      (IsLocallyConstant.continuous
        (hQ.isLocallyConstant.comp fun v => (g' v : ℝ) * (2 * Real.pi)))⟩
    obtain ⟨G, hGa, hGb⟩ := h.exists_paste GP GQ fun e z => by
      simp only [GP, GQ, ContinuousMap.coe_mk, ContinuousMap.add_apply, hF]
      rw [hP.apply_eq_of_connectedSpace (n e) z 1, hQ.apply_eq_of_connectedSpace (n' e) z 1,
        hgg' e]
      push_cast
      ring
    refine ⟨G, fun y => ?_⟩
    rcases h.cover y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [hwa, hGa]
      simp only [GP, ContinuousMap.coe_mk]
      rw [Circle.exp_int_mul_two_pi]
    · rw [hwb, hGb]
      simp only [GQ, ContinuousMap.coe_mk, ContinuousMap.add_apply]
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The boundary class of a family of integers on the circles of the seam, as a linear map. -/
def boundary : (E → ℤ) →ₗ[ℤ] H1 Y :=
  (AddMonoidHom.mk' (fun f => Classical.choose (h.exists_isBoundary f)) fun f g =>
    IsBoundary.eq h (Classical.choose_spec (h.exists_isBoundary (f + g)))
      (IsBoundary.add h (Classical.choose_spec (h.exists_isBoundary f))
        (Classical.choose_spec (h.exists_isBoundary g)))).toIntLinearMap

/-- The value of the boundary map is a boundary class of the family. -/
theorem isBoundary_boundary (f : E → ℤ) : h.IsBoundary f (h.boundary f) :=
  Classical.choose_spec (h.exists_isBoundary f)

/-- The boundary classes are the classes that restrict to zero on both pieces. -/
theorem range_boundary :
    LinearMap.range h.boundary = LinearMap.ker (pullback a) ⊓ LinearMap.ker (pullback b) := by
  ext γ
  simp only [LinearMap.mem_range, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨f, rfl⟩
    exact IsBoundary.pullback_eq_zero h (h.isBoundary_boundary f)
  · rintro ⟨ha, hb⟩
    obtain ⟨f, hf⟩ := h.exists_isBoundary_of_pullback_eq_zero ha hb
    exact ⟨f, IsBoundary.eq h (h.isBoundary_boundary f) hf⟩

/-- The boundary class of the integers `f e` vanishes exactly when `f e` is the difference of
the values, at the two sides of the circle `e`, of integer functions of the components of the
two pieces. -/
theorem mem_ker_boundary_iff {V V' : Type*} {κP : P → V} {κQ : Q → V'}
    (hP : IsComponentMap κP) (hQ : IsComponentMap κQ) (f : E → ℤ) :
    f ∈ LinearMap.ker h.boundary ↔
      ∃ (g : V → ℤ) (g' : V' → ℤ), ∀ e, f e = g (κP (n e 1)) - g' (κQ (n' e 1)) := by
  rw [← h.isBoundary_zero_iff hP hQ, LinearMap.mem_ker]
  constructor
  · intro h0
    rw [← h0]
    exact h.isBoundary_boundary f
  · intro h0
    exact IsBoundary.eq h (h.isBoundary_boundary f) h0

/-! ### The components of a glued space -/

section Components

variable {V V' K : Type*} {κP : P → V} {κQ : Q → V'} {κY : Y → K}
  (hP : IsComponentMap κP) (hQ : IsComponentMap κQ) (hY : IsComponentMap κY)

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E] h in
/-- The component of the glued space that contains the image of a component of one of the two
pieces. -/
def pieceLabel (_h : IsCircleGluing a b n n') (hP : IsComponentMap κP) (hQ : IsComponentMap κQ)
    (κY : Y → K) : V ⊕ V' → K :=
  Sum.elim (fun v => κY (a (Classical.choose (hP.surjective v))))
    fun v' => κY (b (Classical.choose (hQ.surjective v')))

include hY

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E] in
/-- The label of a component of the first piece is the component of the images of its points. -/
theorem pieceLabel_inl (p : P) : h.pieceLabel hP hQ κY (Sum.inl (κP p)) = κY (a p) :=
  (hY.isLocallyConstant.comp_continuous a.continuous).apply_eq_of_isPreconnected
    (hP.isConnected_fiber (κP p)).isPreconnected
    (Classical.choose_spec (hP.surjective (κP p))) rfl

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E] in
/-- The label of a component of the second piece is the component of the images of its
points. -/
theorem pieceLabel_inr (q : Q) : h.pieceLabel hP hQ κY (Sum.inr (κQ q)) = κY (b q) :=
  (hY.isLocallyConstant.comp_continuous b.continuous).apply_eq_of_isPreconnected
    (hQ.isConnected_fiber (κQ q)).isPreconnected
    (Classical.choose_spec (hQ.surjective (κQ q))) rfl

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E] in
/-- The two components joined by a circle of the seam have the same label. -/
theorem pieceLabel_edge (e : E) :
    h.pieceLabel hP hQ κY (Sum.inl (κP (n e 1))) =
      h.pieceLabel hP hQ κY (Sum.inr (κQ (n' e 1))) := by
  rw [h.pieceLabel_inl hP hQ hY, h.pieceLabel_inr hP hQ hY, h.comm]

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Finite E] in
/-- Every component of the glued space contains a component of one of the pieces. -/
theorem pieceLabel_surjective : Function.Surjective (h.pieceLabel hP hQ κY) := by
  intro k
  obtain ⟨y, rfl⟩ := hY.surjective k
  rcases h.cover y with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨Sum.inl (κP p), h.pieceLabel_inl hP hQ hY p⟩
  · exact ⟨Sum.inr (κQ q), h.pieceLabel_inr hP hQ hY q⟩

omit [T2Space Q] [Finite E] in
/-- Components of the two pieces that lie in the same component of the glued space are joined
by a chain of circles of the seam. -/
theorem eqvGen_of_pieceLabel_eq (x y : V ⊕ V')
    (hxy : h.pieceLabel hP hQ κY x = h.pieceLabel hP hQ κY y) :
    Relation.EqvGen (fun x y => ∃ e, x = Sum.inl (κP (n e 1)) ∧ y = Sum.inr (κQ (n' e 1)))
      x y :=
  eqvGen_of_componentMap_eq hP hQ hY a b h.injective_left h.injective_right h.cover _
    (h.pieceLabel_inl hP hQ hY) (h.pieceLabel_inr hP hQ hY) _ (fun p q hpq => by
      obtain ⟨e, z, rfl, rfl⟩ := h.eq_imp p q hpq
      exact ⟨e, by rw [hP.apply_eq_of_connectedSpace (n e) z 1],
        by rw [hQ.apply_eq_of_connectedSpace (n' e) z 1]⟩) x y hxy

end Components

end IsCircleGluing

/-! ### Surfaces with boundary circles -/

/-- The classes with degree zero along every circle of a family. -/
def kernel {ι : Type*} (c : ι → C(Circle, X)) : Submodule ℤ (H1 X) :=
  ⨅ i, LinearMap.ker (degree (c i))

/-- A class lies in the kernel exactly when its degrees along all the circles vanish. -/
theorem mem_kernel {ι : Type*} {c : ι → C(Circle, X)} {α : H1 X} :
    α ∈ kernel c ↔ ∀ i, degree (c i) α = 0 := by
  simp [kernel]

/-- The space `X`, with the labels `κ` of its components, the circles `c i` and the signs
`sgn i`, behaves as a compact oriented surface with boundary circles `c i`, where `sgn i` is `1` or
`-1` according to the side of the boundary: the families of degrees of the classes of `X`
along the circles are the families whose signed sum over the circles of each component
vanishes, and the classes with degree zero along all the circles form a finitely generated
group. -/
structure IsSurface {V ι : Type*} [Fintype ι] [DecidableEq V] (κ : X → V)
    (c : ι → C(Circle, X)) (sgn : ι → ℤ) : Prop extends IsComponentMap κ where
  exists_degree_iff : ∀ d : ι → ℤ, (∃ α : H1 X, ∀ i, degree (c i) α = d i) ↔
    ∀ v, ∑ i with κ (c i 1) = v, sgn i * d i = 0
  finite_kernel : Module.Finite ℤ (kernel c)

end Bruschlinsky

/-- A subgroup of a finitely generated subgroup of an abelian group is finitely generated. -/
theorem Submodule.finite_of_le_of_finite {M : Type*} [AddCommGroup M] {S T : Submodule ℤ M}
    (h : S ≤ T) [Module.Finite ℤ T] : Module.Finite ℤ S := by
  have : IsNoetherian ℤ T := isNoetherian_of_isNoetherianRing_of_finite ℤ T
  exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe h)

namespace Bruschlinsky


variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Classes supported on a clopen set -/

/-- A map from a connected space meets a clopen set at all points or at none. -/
theorem mem_iff_of_isClopen {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {S : Set X}
    (hS : IsClopen S) (γ : C(T, X)) (z z' : T) : γ z ∈ S ↔ γ z' ∈ S := by
  rcases isClopen_iff.1 (hS.preimage γ.continuous) with h | h
  · have h1 : z ∉ γ ⁻¹' S := by rw [h]; exact Set.notMem_empty z
    have h2 : z' ∉ γ ⁻¹' S := by rw [h]; exact Set.notMem_empty z'
    exact ⟨fun hz => absurd hz h1, fun hz => absurd hz h2⟩
  · have h1 : z ∈ γ ⁻¹' S := by rw [h]; exact Set.mem_univ z
    have h2 : z' ∈ γ ⁻¹' S := by rw [h]; exact Set.mem_univ z'
    exact ⟨fun _ => h2, fun _ => h1⟩

open Classical in
/-- The map equal to `u` on the clopen set `S` and to `1` elsewhere, as a homomorphism. -/
def cutoffMap {S : Set X} (hS : IsClopen S) : C(X, Circle) →* C(X, Circle) where
  toFun u := ⟨S.piecewise u 1, Continuous.piecewise (by simp [hS.frontier_eq]) u.continuous
    continuous_one⟩
  map_one' := by
    ext x
    simp
  map_mul' u v := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]

/-- On the clopen set the cut off map is the map itself. -/
theorem cutoffMap_apply_of_mem {S : Set X} (hS : IsClopen S) (u : C(X, Circle)) {x : X}
    (hx : x ∈ S) : cutoffMap hS u x = u x := by
  simp [cutoffMap, hx]

/-- Off the clopen set the cut off map is `1`. -/
theorem cutoffMap_apply_of_notMem {S : Set X} (hS : IsClopen S) (u : C(X, Circle)) {x : X}
    (hx : x ∉ S) : cutoffMap hS u x = 1 := by
  simp [cutoffMap, hx]

/-- Cutting a null map off gives a null map. -/
theorem IsNull.cutoffMap {S : Set X} (hS : IsClopen S) {u : C(X, Circle)} (hu : IsNull u) :
    IsNull (cutoffMap hS u) := by
  classical
  obtain ⟨F, hF⟩ := hu
  refine ⟨⟨S.piecewise F 0, Continuous.piecewise (by simp [hS.frontier_eq]) F.continuous
    continuous_zero⟩, fun x => ?_⟩
  by_cases hx : x ∈ S
  · simp [cutoffMap_apply_of_mem hS u hx, hx, hF]
  · simp [cutoffMap_apply_of_notMem hS u hx, hx]

/-- The class equal to the given class on the clopen set `S` and trivial elsewhere. -/
def cutoff {S : Set X} (hS : IsClopen S) : H1 X →ₗ[ℤ] H1 X :=
  (QuotientAddGroup.map (nullSubgroup X).toAddSubgroup (nullSubgroup X).toAddSubgroup
    (MonoidHom.toAdditive (cutoffMap hS))
    (fun u (hu : IsNull (Additive.toMul u)) =>
      (IsNull.cutoffMap hS hu : IsNull (cutoffMap hS (Additive.toMul u))))).toIntLinearMap

/-- Cutting the class of `u` off gives the class of the cut off map. -/
@[simp]
theorem cutoff_cls {S : Set X} (hS : IsClopen S) (u : C(X, Circle)) :
    cutoff hS (cls u) = cls (cutoffMap hS u) :=
  rfl

/-- Cutting off at two clopen sets is cutting off at their intersection. -/
theorem cutoff_cutoff {S T : Set X} (hS : IsClopen S) (hT : IsClopen T) (α : H1 X) :
    cutoff hS (cutoff hT α) = cutoff (hS.inter hT) α := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  simp only [cutoff_cls]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> by_cases hx' : x ∈ T <;>
    simp [cutoffMap_apply_of_mem, cutoffMap_apply_of_notMem, hx, hx']

/-- Cutting off at a disjoint union is the sum of the two cut off classes. -/
theorem cutoff_union {S T : Set X} (hS : IsClopen S) (hT : IsClopen T) (hST : Disjoint S T)
    (α : H1 X) : cutoff (hS.union hT) α = cutoff hS α + cutoff hT α := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  simp only [cutoff_cls, ← cls_mul]
  congr 1
  ext x
  by_cases hx : x ∈ S
  · have hx' : x ∉ T := fun hx' => Set.disjoint_left.1 hST hx hx'
    simp [cutoffMap_apply_of_mem, cutoffMap_apply_of_notMem, hx, hx']
  · by_cases hx' : x ∈ T <;> simp [cutoffMap_apply_of_mem, cutoffMap_apply_of_notMem, hx, hx']

/-- Cutting off at two disjoint clopen sets gives zero. -/
theorem cutoff_of_disjoint {S T : Set X} (hS : IsClopen S) (hT : IsClopen T) (hST : Disjoint S T)
    (α : H1 X) : cutoff hS (cutoff hT α) = 0 := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  simp only [cutoff_cls]
  rw [cls_eq_zero_iff]
  refine ⟨0, fun x => ?_⟩
  by_cases hx : x ∈ S
  · have hx' : x ∉ T := fun hx' => Set.disjoint_left.1 hST hx hx'
    simp [cutoffMap_apply_of_mem, cutoffMap_apply_of_notMem, hx, hx']
  · simp [cutoffMap_apply_of_notMem, hx]

/-- Pulling back commutes with cutting off. -/
theorem pullback_cutoff (f : C(X, Y)) {S : Set Y} (hS : IsClopen S) (α : H1 Y) :
    pullback f (cutoff hS α) = cutoff (hS.preimage f.continuous) (pullback f α) := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  rfl

/-- Along a circle inside the clopen set the cut off class has the degree of the class. -/
theorem degree_cutoff_of_mem {S : Set X} (hS : IsClopen S) (γ : C(Circle, X)) (hγ : γ 1 ∈ S)
    (α : H1 X) : degree γ (cutoff hS α) = degree γ α := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  simp only [cutoff_cls, degree_cls]
  congr 1
  ext z
  rw [ContinuousMap.comp_apply, cutoffMap_apply_of_mem hS u
    ((mem_iff_of_isClopen hS γ z 1).2 hγ), ContinuousMap.comp_apply]

/-- Along a circle outside the clopen set the cut off class has degree zero. -/
theorem degree_cutoff_of_notMem {S : Set X} (hS : IsClopen S) (γ : C(Circle, X)) (hγ : γ 1 ∉ S)
    (α : H1 X) : degree γ (cutoff hS α) = 0 := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  simp only [cutoff_cls, degree_cls]
  rw [← isNull_iff_degree_eq_zero]
  refine ⟨0, fun z => ?_⟩
  rw [ContinuousMap.comp_apply, cutoffMap_apply_of_notMem hS u
    (fun hz => hγ ((mem_iff_of_isClopen hS γ z 1).1 hz))]
  simp

/-- The classes supported on a set: those of the maps equal to `1` off the set. -/
def supported (S : Set X) : Submodule ℤ (H1 X) where
  carrier := {α | ∃ u : C(X, Circle), cls u = α ∧ ∀ x, x ∉ S → u x = 1}
  add_mem' := by
    rintro _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    exact ⟨u * v, cls_mul u v, fun x hx => by simp [hu x hx, hv x hx]⟩
  zero_mem' := ⟨1, cls_one, fun _ _ => rfl⟩
  smul_mem' := by
    rintro n _ ⟨u, rfl, hu⟩
    exact ⟨u ^ n, cls_zsmul n u, fun x hx => by simp [hu x hx]⟩

/-- A class is supported on a set when it is the class of a map equal to `1` off the set. -/
theorem mem_supported {S : Set X} {α : H1 X} :
    α ∈ supported S ↔ ∃ u : C(X, Circle), cls u = α ∧ ∀ x, x ∉ S → u x = 1 :=
  Iff.rfl

/-- A class cut off at a clopen set is supported on the set. -/
theorem cutoff_mem_supported {S : Set X} (hS : IsClopen S) (α : H1 X) :
    cutoff hS α ∈ supported S := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  exact ⟨cutoffMap hS u, rfl, fun x hx => cutoffMap_apply_of_notMem hS u hx⟩

/-- The classes supported on a clopen set are those fixed by cutting off at the set. -/
theorem cutoff_eq_self_iff {S : Set X} (hS : IsClopen S) {α : H1 X} :
    cutoff hS α = α ↔ α ∈ supported S := by
  constructor
  · intro h
    rw [← h]
    exact cutoff_mem_supported hS α
  · rintro ⟨u, rfl, hu⟩
    rw [cutoff_cls]
    congr 1
    ext x
    by_cases hx : x ∈ S
    · rw [cutoffMap_apply_of_mem hS u hx]
    · rw [cutoffMap_apply_of_notMem hS u hx, hu x hx]

/-- A class supported on a set is supported on every larger set. -/
theorem supported_mono {S T : Set X} (h : S ⊆ T) : supported S ≤ supported T := by
  rintro _ ⟨u, rfl, hu⟩
  exact ⟨u, rfl, fun x hx => hu x fun hx' => hx (h hx')⟩

/-- Only the zero class is supported on the empty set. -/
theorem supported_empty : supported (∅ : Set X) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨u, rfl, hu⟩
  rw [Submodule.mem_bot, cls_eq_zero_iff]
  exact ⟨0, fun x => by simp [hu x (Set.notMem_empty x)]⟩

/-- Every class is supported on the whole space. -/
theorem supported_univ : supported (Set.univ : Set X) = ⊤ := by
  rw [eq_top_iff]
  intro α _
  obtain ⟨u, rfl⟩ := cls_surjective α
  exact ⟨u, rfl, fun x hx => absurd (Set.mem_univ x) hx⟩

/-- The classes with degree zero along the circles are stable under cutting off. -/
theorem cutoff_mem_kernel {ι : Type*} {c : ι → C(Circle, X)} {S : Set X} (hS : IsClopen S)
    {α : H1 X} (hα : α ∈ kernel c) : cutoff hS α ∈ kernel c := by
  rw [mem_kernel] at hα ⊢
  intro i
  by_cases hi : c i 1 ∈ S
  · rw [degree_cutoff_of_mem hS (c i) hi, hα i]
  · rw [degree_cutoff_of_notMem hS (c i) hi]

/-- The rank of the classes with degree zero along the circles is additive over disjoint
clopen sets. -/
theorem finrank_kernel_inf_supported_union {ι : Type*} (c : ι → C(Circle, X))
    [Module.Finite ℤ (kernel c)] {S T : Set X} (hS : IsClopen S) (hT : IsClopen T)
    (hST : Disjoint S T) :
    finrank ℤ ↥(kernel c ⊓ supported (S ∪ T)) =
      finrank ℤ ↥(kernel c ⊓ supported S) + finrank ℤ ↥(kernel c ⊓ supported T) := by
  have h1 : (kernel c ⊓ supported (S ∪ T)) ⊓ LinearMap.ker (cutoff hS) =
      kernel c ⊓ supported T := by
    ext α
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rw [← cutoff_eq_self_iff (hS.union hT), cutoff_union hS hT hST, h3, zero_add] at h2
      exact (cutoff_eq_self_iff hT).1 h2
    · rintro ⟨h1, h2⟩
      have h3 := (cutoff_eq_self_iff hT).2 h2
      refine ⟨⟨h1, supported_mono Set.subset_union_right h2⟩, ?_⟩
      rw [← h3, cutoff_of_disjoint hS hT hST]
  have h2 : (kernel c ⊓ supported (S ∪ T)).map (cutoff hS) = kernel c ⊓ supported S := by
    ext α
    simp only [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨β, ⟨h1, -⟩, rfl⟩
      exact ⟨cutoff_mem_kernel hS h1, cutoff_mem_supported hS β⟩
    · rintro ⟨h1, h2⟩
      exact ⟨α, ⟨h1, supported_mono Set.subset_union_left h2⟩, (cutoff_eq_self_iff hS).2 h2⟩
  have f1 : Module.Finite ℤ ↥(kernel c ⊓ supported T) :=
    Submodule.finite_of_le_of_finite (inf_le_left : _ ≤ kernel c)
  have f2 : Module.Finite ℤ ↥(kernel c ⊓ supported S) :=
    Submodule.finite_of_le_of_finite (inf_le_left : _ ≤ kernel c)
  obtain ⟨-, e⟩ := Submodule.finite_and_finrank_eq_of_map (kernel c ⊓ supported (S ∪ T))
    (cutoff hS) (by rw [h1]; exact f1) (by rw [h2]; exact f2)
  rw [h1, h2] at e
  omega

/-- The classes with degree zero along the circles that are supported on the fibre of `v` under
the map `κ`. -/
def kernelAt {ι V : Type*} (κ : X → V) (c : ι → C(Circle, X)) (v : V) : Submodule ℤ (H1 X) :=
  kernel c ⊓ supported (κ ⁻¹' {v})

/-- The rank of the classes with degree zero along the circles that are supported on the
preimage of a finite set of values of a locally constant map is the sum of the ranks over the
values. -/
theorem finrank_kernel_inf_supported_preimage {ι V : Type*} [DecidableEq V] {κ : X → V}
    (hκ : IsLocallyConstant κ) (c : ι → C(Circle, X)) [Module.Finite ℤ (kernel c)]
    (T : Finset V) :
    finrank ℤ ↥(kernel c ⊓ supported (κ ⁻¹' (T : Set V))) =
      ∑ v ∈ T, finrank ℤ (kernelAt κ c v) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.preimage_empty, supported_empty, inf_bot_eq, finrank_bot,
      Finset.sum_empty]
  | insert v T hv ih =>
    rw [Finset.sum_insert hv, ← ih, Finset.coe_insert, Set.insert_eq, Set.preimage_union]
    refine finrank_kernel_inf_supported_union c (hκ.isClopen_fiber v)
      ⟨⟨hκ (↑T : Set V)ᶜ⟩, hκ _⟩ ?_
    rw [Set.disjoint_left]
    rintro x hx hx'
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [Set.mem_preimage, hx] at hx'
    exact hv (Finset.mem_coe.1 hx')

namespace IsCircleGluing

variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  {E : Type*} {a : C(P, Y)} {b : C(Q, Y)} {n : E → C(Circle, P)} {n' : E → C(Circle, Q)}
  [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Fintype E]
  {V V' K ιP ιQ : Type*} [Fintype V] [Fintype V'] [Fintype K] [Fintype ιP] [Fintype ιQ]
  [DecidableEq V] [DecidableEq V'] [DecidableEq K]
  {κP : P → V} {κQ : Q → V'} {κY : Y → K}
  {m : ιP → C(Circle, P)} {l : ιQ → C(Circle, Q)} {sgn : ιP → ℤ} {sgn' : ιQ → ℤ}

/-- **Gluing surfaces along circles, the degrees.**  If `P` and `Q` behave as surfaces, the
circles of the seam being outgoing in `P` and incoming in `Q`, then the families of degrees of
the classes of the glued space along its remaining boundary circles are the families whose
signed sum over the circles of each component vanishes. -/
theorem exists_degree_iff (h : IsCircleGluing a b n n')
    (hP : IsSurface κP (Sum.elim m n) (Sum.elim sgn fun _ => -1))
    (hQ : IsSurface κQ (Sum.elim n' l) (Sum.elim (fun _ => 1) sgn')) (hY : IsComponentMap κY)
    (d : ιP ⊕ ιQ → ℤ) :
    (∃ γ : H1 Y, ∀ j, degree (Sum.elim (fun i => a.comp (m i)) (fun o => b.comp (l o)) j) γ =
        d j) ↔
      ∀ k, ∑ j with κY (Sum.elim (fun i => a.comp (m i)) (fun o => b.comp (l o)) j 1) = k,
        Sum.elim sgn sgn' j * d j = 0 := by
  have hcP := hP.toIsComponentMap
  have hcQ := hQ.toIsComponentMap
  set κ := h.pieceLabel hcP hcQ κY with hκdef
  have hκa : ∀ p, κ (Sum.inl (κP p)) = κY (a p) := h.pieceLabel_inl hcP hcQ hY
  have hκb : ∀ q, κ (Sum.inr (κQ q)) = κY (b q) := h.pieceLabel_inr hcP hcQ hY
  have hκe : ∀ e, κ (Sum.inl (κP (n e 1))) = κ (Sum.inr (κQ (n' e 1))) :=
    h.pieceLabel_edge hcP hcQ hY
  -- the two balance conditions in split form
  have hbalP : ∀ D : ιP ⊕ E → ℤ, (∃ α : H1 P, ∀ j, degree (Sum.elim m n j) α = D j) ↔
      ∀ v, ∑ i with κP (m i 1) = v, sgn i * D (Sum.inl i) =
        ∑ e with κP (n e 1) = v, D (Sum.inr e) := fun D => by
    rw [hP.exists_degree_iff]
    refine forall_congr' fun v => ?_
    rw [Finset.sum_filter_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, one_mul, Finset.sum_neg_distrib]
    rw [add_neg_eq_zero]
    exact Iff.rfl
  have hbalQ : ∀ D : E ⊕ ιQ → ℤ, (∃ β : H1 Q, ∀ j, degree (Sum.elim n' l j) β = D j) ↔
      ∀ v, ∑ e with κQ (n' e 1) = v, D (Sum.inl e) =
        -∑ o with κQ (l o 1) = v, sgn' o * D (Sum.inr o) := fun D => by
    rw [hQ.exists_degree_iff]
    refine forall_congr' fun v => ?_
    rw [Finset.sum_filter_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul]
    rw [add_eq_zero_iff_eq_neg]
    exact Iff.rfl
  have hgoal : ∀ k, (∑ j with κY (Sum.elim (fun i => a.comp (m i)) (fun o => b.comp (l o)) j 1)
        = k, Sum.elim sgn sgn' j * d j = 0) ↔
      ∑ i with κ (Sum.inl (κP (m i 1))) = k, sgn i * d (Sum.inl i) =
        -∑ o with κ (Sum.inr (κQ (l o 1))) = k, sgn' o * d (Sum.inr o) := fun k => by
    rw [Finset.sum_filter_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply, hκa, hκb]
    rw [add_eq_zero_iff_eq_neg]
    exact Iff.rfl
  constructor
  · rintro ⟨γ, hγ⟩ k
    rw [hgoal]
    have h1 := (hbalP (Sum.elim (fun i => d (Sum.inl i)) fun e => degree (n e) (pullback a γ))).1
      ⟨pullback a γ, by
        rintro (i | e)
        · simp only [Sum.elim_inl]
          rw [degree_pullback]
          exact hγ (Sum.inl i)
        · rfl⟩
    have h2 := (hbalQ (Sum.elim (fun e => degree (n e) (pullback a γ)) fun o => d (Sum.inr o))).1
      ⟨pullback b γ, by
        rintro (e | o)
        · simp only [Sum.elim_inl]
          rw [degree_pullback, degree_pullback,
            show a.comp (n e) = b.comp (n' e) from ContinuousMap.ext fun z => h.comm e z]
        · simp only [Sum.elim_inr]
          rw [degree_pullback]
          exact hγ (Sum.inr o)⟩
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    rw [← Finset.sum_filter_sum_filter_eq (fun i => κP (m i 1)) (fun v => κ (Sum.inl v)) k,
      ← Finset.sum_filter_sum_filter_eq (fun o => κQ (l o 1)) (fun v => κ (Sum.inr v)) k,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.sum_congr rfl fun v _ => h2 v,
      Finset.sum_filter_sum_filter_eq, Finset.sum_filter_sum_filter_eq]
    exact Finset.sum_congr (by ext e; simp [hκe]) fun _ _ => rfl
  · intro hd
    obtain ⟨dE, hdE, hdE'⟩ := BipartiteFlow.exists_flow (fun e => κP (n e 1)) (fun e => κQ (n' e 1))
      κ (h.eqvGen_of_pieceLabel_eq hcP hcQ hY)
      (fun v => ∑ i with κP (m i 1) = v, sgn i * d (Sum.inl i))
      (fun v => -∑ o with κQ (l o 1) = v, sgn' o * d (Sum.inr o)) (fun k => by
        rw [Finset.sum_filter_sum_filter_eq, Finset.sum_neg_distrib,
          Finset.sum_filter_sum_filter_eq]
        exact (hgoal k).1 (hd k))
    obtain ⟨α, hα⟩ := (hbalP (Sum.elim (fun i => d (Sum.inl i)) dE)).2 fun v => by
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact (hdE v).symm
    obtain ⟨β, hβ⟩ := (hbalQ (Sum.elim dE fun o => d (Sum.inr o))).2 fun v => by
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact hdE' v
    obtain ⟨γ, rfl, rfl⟩ := h.exists_pullback_eq α β fun e =>
      (hα (Sum.inr e)).trans (hβ (Sum.inl e)).symm
    refine ⟨γ, ?_⟩
    rintro (i | o)
    · have := hα (Sum.inl i)
      simp only [Sum.elim_inl] at this ⊢
      rw [← this, degree_pullback]
    · have := hβ (Sum.inr o)
      simp only [Sum.elim_inr] at this ⊢
      rw [← this, degree_pullback]

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Fintype E] in
variable (a b) in
/-- The restrictions of a class of the glued space to the two pieces. -/
def restrict : H1 Y →ₗ[ℤ] H1 P × H1 Q :=
  (pullback a).prod (pullback b)

variable (P Q n) in
/-- The degrees of a pair of classes of the two pieces along the circles of the seam, read in
the first piece. -/
def seamDegree : H1 P × H1 Q →ₗ[ℤ] (E → ℤ) :=
  LinearMap.pi fun e => (degree (n e)).comp (LinearMap.fst ℤ (H1 P) (H1 Q))

variable (n n' m l) in
/-- The pairs of classes of the two pieces that have degree zero along the free boundary
circles and the same degrees along the circles of the seam. -/
def matching : Submodule ℤ (H1 P × H1 Q) :=
  ((⨅ i, LinearMap.ker ((degree (m i)).comp (LinearMap.fst ℤ (H1 P) (H1 Q)))) ⊓
    ⨅ o, LinearMap.ker ((degree (l o)).comp (LinearMap.snd ℤ (H1 P) (H1 Q)))) ⊓
    ⨅ e, LinearMap.ker ((degree (n e)).comp (LinearMap.fst ℤ (H1 P) (H1 Q)) -
      (degree (n' e)).comp (LinearMap.snd ℤ (H1 P) (H1 Q)))

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Fintype E] [Fintype ιP]
  [Fintype ιQ] in
/-- Membership in the submodule of matching pairs. -/
theorem mem_matching {z : H1 P × H1 Q} : z ∈ matching n n' m l ↔ (∀ i, degree (m i) z.1 = 0) ∧
    (∀ o, degree (l o) z.2 = 0) ∧ ∀ e, degree (n e) z.1 = degree (n' e) z.2 := by
  simp only [matching, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.sub_apply,
    sub_eq_zero, and_assoc]

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Fintype E] [Fintype ιP]
  [Fintype ιQ] in
/-- The matching pairs with degree zero along the seam are the pairs of classes with degree
zero along all the boundary circles of the two pieces. -/
theorem matching_inf_ker_seamDegree :
    matching n n' m l ⊓ LinearMap.ker (seamDegree P Q n) =
      (kernel (Sum.elim m n)).prod (kernel (Sum.elim n' l)) := by
  ext z
  simp only [Submodule.mem_inf, mem_matching, LinearMap.mem_ker, Submodule.mem_prod, mem_kernel,
    seamDegree, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have h5 : ∀ e, degree (n e) z.1 = 0 := fun e => congrFun h4 e
    exact ⟨⟨h1, h5⟩, fun e => by rw [← h3, h5], h2⟩
  · rintro ⟨⟨h1, h5⟩, h6, h2⟩
    exact ⟨⟨h1, h2, fun e => by rw [h5, h6]⟩, funext h5⟩

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Fintype V] [Fintype V'] in
/-- The degrees along the seam of the matching pairs are the families of integers whose sum
over the circles of each component of each piece vanishes. -/
theorem mem_map_seamDegree_matching
    (hP : IsSurface κP (Sum.elim m n) (Sum.elim sgn fun _ => -1))
    (hQ : IsSurface κQ (Sum.elim n' l) (Sum.elim (fun _ => 1) sgn')) (d : E → ℤ) :
    d ∈ (matching n n' m l).map (seamDegree P Q n) ↔
      (∀ v, ∑ e with κP (n e 1) = v, d e = 0) ∧ ∀ v', ∑ e with κQ (n' e 1) = v', d e = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_matching.1 hz
    have hz1 := (hP.exists_degree_iff fun j => degree (Sum.elim m n j) z.1).1 ⟨z.1, fun _ => rfl⟩
    have hz2 := (hQ.exists_degree_iff fun j => degree (Sum.elim n' l j) z.2).1 ⟨z.2, fun _ => rfl⟩
    refine ⟨fun v => ?_, fun v' => ?_⟩
    · have := hz1 v
      rw [Finset.sum_filter_sum_type] at this
      simp only [Sum.elim_inl, Sum.elim_inr, h1, mul_zero, Finset.sum_const_zero, zero_add,
        neg_mul, one_mul, Finset.sum_neg_distrib, neg_eq_zero] at this
      exact this
    · have := hz2 v'
      rw [Finset.sum_filter_sum_type] at this
      simp only [Sum.elim_inl, Sum.elim_inr, h2, mul_zero, Finset.sum_const_zero, add_zero,
        one_mul] at this
      simp only [seamDegree, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.fst_apply, h3]
      exact this
  · rintro ⟨hd1, hd2⟩
    obtain ⟨α, hα⟩ := (hP.exists_degree_iff (Sum.elim (fun _ => 0) d)).2 fun v => by
      rw [Finset.sum_filter_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add,
        neg_mul, one_mul, Finset.sum_neg_distrib, neg_eq_zero]
      exact hd1 v
    obtain ⟨β, hβ⟩ := (hQ.exists_degree_iff (Sum.elim d fun _ => 0)).2 fun v' => by
      rw [Finset.sum_filter_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero,
        one_mul]
      exact hd2 v'
    exact ⟨(α, β), mem_matching.2 ⟨fun i => hα (Sum.inl i), fun o => hβ (Sum.inr o), fun e =>
      (hα (Sum.inr e)).trans (hβ (Sum.inl e)).symm⟩, funext fun e => hα (Sum.inr e)⟩

omit [Fintype ιP] [Fintype ιQ] in
/-- The classes of the glued space with degree zero along its boundary circles that restrict
to zero on both pieces are the boundary classes. -/
theorem kernel_inf_ker_restrict (h : IsCircleGluing a b n n') :
    kernel (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o)) ⊓
      LinearMap.ker (restrict a b) = LinearMap.range h.boundary := by
  rw [h.range_boundary, restrict, LinearMap.ker_prod]
  refine inf_eq_right.2 fun γ hγ => ?_
  obtain ⟨ha, hb⟩ := hγ
  rw [SetLike.mem_coe, LinearMap.mem_ker] at ha hb
  rw [mem_kernel]
  rintro (i | o)
  · simp only [Sum.elim_inl]
    rw [← degree_pullback, ha, map_zero]
  · simp only [Sum.elim_inr]
    rw [← degree_pullback, hb, map_zero]

omit [Fintype ιP] [Fintype ιQ] in
/-- The restrictions to the two pieces of the classes of the glued space with degree zero
along its boundary circles are the matching pairs. -/
theorem map_restrict_kernel (h : IsCircleGluing a b n n') :
    (kernel (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o))).map (restrict a b) =
      matching n n' m l := by
  ext z
  rw [mem_matching]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [SetLike.mem_coe, mem_kernel] at hγ
    refine ⟨fun i => ?_, fun o => ?_, fun e => ?_⟩
    · have := hγ (Sum.inl i)
      simp only [Sum.elim_inl] at this
      show degree (m i) (pullback a γ) = 0
      rw [degree_pullback]
      exact this
    · have := hγ (Sum.inr o)
      simp only [Sum.elim_inr] at this
      show degree (l o) (pullback b γ) = 0
      rw [degree_pullback]
      exact this
    · show degree (n e) (pullback a γ) = degree (n' e) (pullback b γ)
      rw [degree_pullback, degree_pullback,
        show a.comp (n e) = b.comp (n' e) from ContinuousMap.ext fun z => h.comm e z]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨γ, hγ1, hγ2⟩ := h.exists_pullback_eq z.1 z.2 h3
    refine ⟨γ, ?_, Prod.ext hγ1 hγ2⟩
    rw [SetLike.mem_coe, mem_kernel]
    rintro (i | o)
    · simp only [Sum.elim_inl]
      rw [← degree_pullback, hγ1]
      exact h1 i
    · simp only [Sum.elim_inr]
      rw [← degree_pullback, hγ2]
      exact h2 o

/-- **Gluing surfaces along circles, the rank.**  If `P` and `Q` behave as surfaces, the circles
of the seam being outgoing in `P` and incoming in `Q`, then the classes of the glued space with
degree zero along its remaining boundary circles form a finitely generated group, of rank the
sum of the ranks for the two pieces plus twice the number of circles of the seam, minus twice
the number of components of the pieces, plus twice the number of components of the glued
space. -/
theorem finite_kernel_and_finrank (h : IsCircleGluing a b n n')
    (hP : IsSurface κP (Sum.elim m n) (Sum.elim sgn fun _ => -1))
    (hQ : IsSurface κQ (Sum.elim n' l) (Sum.elim (fun _ => 1) sgn')) (hY : IsComponentMap κY) :
    Module.Finite ℤ (kernel (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o))) ∧
      finrank ℤ (kernel (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o))) +
          2 * (Fintype.card V + Fintype.card V') =
        finrank ℤ (kernel (Sum.elim m n)) + finrank ℤ (kernel (Sum.elim n' l)) +
          2 * (Fintype.card E + Fintype.card K) := by
  have hcP := hP.toIsComponentMap
  have hcQ := hQ.toIsComponentMap
  have hκe := h.pieceLabel_edge hcP hcQ hY
  have hκsurj := h.pieceLabel_surjective hcP hcQ hY
  have hconn := h.eqvGen_of_pieceLabel_eq hcP hcQ hY
  have hfP := hP.finite_kernel
  have hfQ := hQ.finite_kernel
  have e1 := BipartiteFlow.finrank_range_add (fun e => κP (n e 1)) (fun e => κQ (n' e 1))
    (h.pieceLabel hcP hcQ κY) hκe hκsurj hconn (LinearMap.ker h.boundary)
    (h.mem_ker_boundary_iff hcP hcQ)
  have e2 := BipartiteFlow.finrank_ker_add (fun e => κP (n e 1)) (fun e => κQ (n' e 1))
    (h.pieceLabel hcP hcQ κY) hκe hκsurj hconn ((matching n n' m l).map (seamDegree P Q n))
    (mem_map_seamDegree_matching hP hQ)
  have e3 := BipartiteFlow.finrank_range_add_finrank_ker h.boundary
  rw [Module.finrank_fintype_fun_eq_card] at e3
  obtain ⟨f4, e4⟩ := Submodule.finite_prod_and_finrank_eq (kernel (Sum.elim m n))
    (kernel (Sum.elim n' l))
  obtain ⟨f5, e5⟩ := Submodule.finite_and_finrank_eq_of_map (matching n n' m l)
    (seamDegree P Q n) (by rw [matching_inf_ker_seamDegree]; exact f4) inferInstance
  rw [matching_inf_ker_seamDegree, e4] at e5
  obtain ⟨f7, e7⟩ := Submodule.finite_and_finrank_eq_of_map
    (kernel (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o))) (restrict a b)
    (by rw [h.kernel_inf_ker_restrict]; infer_instance)
    (by rw [h.map_restrict_kernel]; exact f5)
  rw [h.kernel_inf_ker_restrict, h.map_restrict_kernel] at e7
  exact ⟨f7, by omega⟩

/-- **Gluing surfaces along circles.**  If `P` and `Q` behave as surfaces, the circles of the
seam being outgoing in `P` and incoming in `Q`, then the glued space behaves as a surface with
the remaining boundary circles of the two pieces. -/
theorem isSurface (h : IsCircleGluing a b n n')
    (hP : IsSurface κP (Sum.elim m n) (Sum.elim sgn fun _ => -1))
    (hQ : IsSurface κQ (Sum.elim n' l) (Sum.elim (fun _ => 1) sgn')) (hY : IsComponentMap κY) :
    IsSurface κY (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o)) (Sum.elim sgn sgn') :=
  { toIsComponentMap := hY
    exists_degree_iff := h.exists_degree_iff hP hQ hY
    finite_kernel := (h.finite_kernel_and_finrank hP hQ hY).1 }

omit [CompactSpace P] [CompactSpace Q] [T2Space Q] [T2Space Y] [Fintype E] [Fintype V] [Fintype V']
  [Fintype K] [Fintype ιP] [Fintype ιQ] [DecidableEq V] [DecidableEq V'] [DecidableEq K] in
/-- Cutting a boundary class off outside a clopen set gives the boundary class of the integers
of the circles inside the set. -/
theorem IsBoundary.cutoff (h : IsCircleGluing a b n n') {S : Set Y} (hS : IsClopen S)
    {f : E → ℤ} {γ : H1 Y} (hf : h.IsBoundary f γ) :
    h.IsBoundary (Set.indicator {e | a (n e 1) ∈ S} f) (Bruschlinsky.cutoff hS γ) := by
  classical
  obtain ⟨F, w, hF, hwa, hwb, rfl⟩ := hf
  refine ⟨⟨(b ⁻¹' S).piecewise F 0, Continuous.piecewise
    (by simp [(hS.preimage b.continuous).frontier_eq]) F.continuous continuous_zero⟩,
    cutoffMap hS w, fun e z => ?_, fun p => ?_, fun q => ?_, rfl⟩
  · have h1 : b (n' e z) ∈ S ↔ a (n e 1) ∈ S := by
      rw [← h.comm]
      exact mem_iff_of_isClopen hS (a.comp (n e)) z 1
    by_cases he : a (n e 1) ∈ S
    · have h2 : n' e z ∈ b ⁻¹' S := h1.2 he
      simp [h2, he, hF]
    · have h2 : n' e z ∉ b ⁻¹' S := fun h2 => he (h1.1 h2)
      simp [h2, he]
  · by_cases hp : a p ∈ S
    · rw [cutoffMap_apply_of_mem hS w hp, hwa]
    · rw [cutoffMap_apply_of_notMem hS w hp]
  · by_cases hq : b q ∈ S
    · have h2 : q ∈ b ⁻¹' S := hq
      rw [cutoffMap_apply_of_mem hS w hq, hwb]
      simp [h2]
    · have h2 : q ∉ b ⁻¹' S := hq
      rw [cutoffMap_apply_of_notMem hS w hq]
      simp [h2]

omit [Fintype V] [Fintype V'] [Fintype K] [Fintype ιP] [Fintype ιQ] [DecidableEq V]
  [DecidableEq V'] [DecidableEq K] in
/-- Cutting the boundary class of a family of integers off outside a clopen set. -/
theorem cutoff_boundary (h : IsCircleGluing a b n n') {S : Set Y} (hS : IsClopen S)
    (f : E → ℤ) :
    Bruschlinsky.cutoff hS (h.boundary f) = h.boundary (Set.indicator {e | a (n e 1) ∈ S} f) :=
  IsBoundary.eq h (IsBoundary.cutoff h hS (h.isBoundary_boundary f)) (h.isBoundary_boundary _)

omit [Fintype K] in
/-- **Gluing surfaces along circles, the rank of a component.**  If `P` and `Q` behave as
surfaces, the circles of the seam being outgoing in `P` and incoming in `Q`, then for every
component `k` of the glued space the rank of the classes supported on `k` with degree zero
along the boundary circles is the sum of the corresponding ranks over the components of the
two pieces that lie in `k`, plus twice the number of circles of the seam in `k`, minus twice
the number of these components of the pieces, plus two. -/
theorem finrank_kernelAt (h : IsCircleGluing a b n n')
    (hP : IsSurface κP (Sum.elim m n) (Sum.elim sgn fun _ => -1))
    (hQ : IsSurface κQ (Sum.elim n' l) (Sum.elim (fun _ => 1) sgn')) (hY : IsComponentMap κY)
    (κ : V ⊕ V' → K) (hκa : ∀ p, κ (Sum.inl (κP p)) = κY (a p))
    (hκb : ∀ q, κ (Sum.inr (κQ q)) = κY (b q)) (k : K) :
    finrank ℤ (kernelAt κY (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o)) k) +
        2 * (Fintype.card {v // κ (Sum.inl v) = k} + Fintype.card {v' // κ (Sum.inr v') = k}) =
      ∑ v with κ (Sum.inl v) = k, finrank ℤ (kernelAt κP (Sum.elim m n) v) +
        ∑ v' with κ (Sum.inr v') = k, finrank ℤ (kernelAt κQ (Sum.elim n' l) v') +
        2 * (Fintype.card {e // κ (Sum.inl (κP (n e 1))) = k} + 1) := by
  classical
  have hcP := hP.toIsComponentMap
  have hcQ := hQ.toIsComponentMap
  have hκ : κ = h.pieceLabel hcP hcQ κY := by
    funext x
    rcases x with v | v'
    · obtain ⟨p, rfl⟩ := hcP.surjective v
      rw [hκa, h.pieceLabel_inl hcP hcQ hY]
    · obtain ⟨q, rfl⟩ := hcQ.surjective v'
      rw [hκb, h.pieceLabel_inr hcP hcQ hY]
  have hκe : ∀ e, κ (Sum.inl (κP (n e 1))) = κ (Sum.inr (κQ (n' e 1))) := fun e => by
    rw [hκ]
    exact h.pieceLabel_edge hcP hcQ hY e
  have hκsurj : Function.Surjective κ := by
    rw [hκ]
    exact h.pieceLabel_surjective hcP hcQ hY
  have hconn : ∀ x y, κ x = κ y → Relation.EqvGen
      (fun x y => ∃ e, x = Sum.inl (κP (n e 1)) ∧ y = Sum.inr (κQ (n' e 1))) x y := by
    rw [hκ]
    exact h.eqvGen_of_pieceLabel_eq hcP hcQ hY
  have hfP : Module.Finite ℤ (kernel (Sum.elim m n)) := hP.finite_kernel
  have hfQ : Module.Finite ℤ (kernel (Sum.elim n' l)) := hQ.finite_kernel
  -- the clopen sets over `k`
  have hSY : IsClopen (κY ⁻¹' {k}) := hY.isLocallyConstant.isClopen_fiber k
  have hSP : IsClopen (a ⁻¹' (κY ⁻¹' {k})) := hSY.preimage a.continuous
  have hSQ : IsClopen (b ⁻¹' (κY ⁻¹' {k})) := hSY.preimage b.continuous
  have hmemP : ∀ p, p ∈ a ⁻¹' (κY ⁻¹' {k}) ↔ κ (Sum.inl (κP p)) = k := fun p => by
    rw [hκa]
    rfl
  have hmemQ : ∀ q, q ∈ b ⁻¹' (κY ⁻¹' {k}) ↔ κ (Sum.inr (κQ q)) = k := fun q => by
    rw [hκb]
    rfl
  have hedge : ∀ e, a (n e 1) ∈ κY ⁻¹' {k} ↔ κ (Sum.inl (κP (n e 1))) = k := fun e => hmemP _
  have hedge' : ∀ e, n' e 1 ∈ b ⁻¹' (κY ⁻¹' {k}) ↔ κ (Sum.inl (κP (n e 1))) = k := fun e => by
    rw [hmemQ, hκe]
  -- the weightings of the seam supported over `k`
  let SE : Submodule ℤ (E → ℤ) := ⨅ e : {e // ¬ κ (Sum.inl (κP (n e 1))) = k},
    LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ : E => ℤ) e.1)
  have hSE : ∀ d : E → ℤ, d ∈ SE ↔ ∀ e, ¬ κ (Sum.inl (κP (n e 1))) = k → d e = 0 := fun d => by
    simp only [SE, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply, Subtype.forall]
  have hind : ∀ d : E → ℤ, d ∈ SE → Set.indicator {e | a (n e 1) ∈ κY ⁻¹' {k}} d = d :=
    fun d hd => by
      funext e
      by_cases he : a (n e 1) ∈ κY ⁻¹' {k}
      · rw [Set.indicator_of_mem (by exact he)]
      · rw [Set.indicator_of_notMem (by exact he)]
        exact ((hSE d).1 hd e fun he' => he ((hedge e).2 he')).symm
  have hind' : ∀ d : E → ℤ, Set.indicator {e | a (n e 1) ∈ κY ⁻¹' {k}} d ∈ SE := fun d => by
    rw [hSE]
    intro e he
    have he2 : e ∉ {e | a (n e 1) ∈ κY ⁻¹' {k}} := fun he' => he ((hedge e).1 he')
    exact Set.indicator_of_notMem he2 d
  -- step 1: the boundary classes supported over `k`
  have s1 : SE ⊓ LinearMap.ker h.boundary ≤ SE := inf_le_left
  have hR : ∀ d : E → ℤ, d ∈ SE ⊓ LinearMap.ker h.boundary ↔
      (∀ e, κ (Sum.inl (κP (n e 1))) ≠ k → d e = 0) ∧
        ∃ (f : V → ℤ) (f' : V' → ℤ), ∀ e, d e = f (κP (n e 1)) - f' (κQ (n' e 1)) := fun d => by
    rw [Submodule.mem_inf, hSE, h.mem_ker_boundary_iff hcP hcQ]
  have hB : SE.map h.boundary = LinearMap.range h.boundary ⊓ supported (κY ⁻¹' {k}) := by
    ext γ
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨⟨d, rfl⟩, ?_⟩
      rw [← hind d hd, ← h.cutoff_boundary hSY]
      exact cutoff_mem_supported hSY _
    · rintro ⟨⟨d, rfl⟩, hγ⟩
      refine ⟨_, hind' d, ?_⟩
      rw [← h.cutoff_boundary hSY]
      exact (cutoff_eq_self_iff hSY).2 hγ
  have e1 := BipartiteFlow.finrank_range_add_of_fibre (fun e => κP (n e 1))
    (fun e => κQ (n' e 1)) κ hκe hconn k (hκsurj k) (SE ⊓ LinearMap.ker h.boundary) hR
  have e2 := BipartiteFlow.finrank_supported (fun e => κ (Sum.inl (κP (n e 1))) = k) SE hSE
  obtain ⟨-, e3⟩ := Submodule.finite_and_finrank_eq_of_map SE h.boundary inferInstance
    inferInstance
  -- step 2: the matching pairs supported over `k`
  let M₂ : Submodule ℤ (H1 P × H1 Q) := matching n n' m l ⊓
    (supported (a ⁻¹' (κY ⁻¹' {k}))).prod (supported (b ⁻¹' (κY ⁻¹' {k})))
  have hM₂ker : M₂ ⊓ LinearMap.ker (seamDegree P Q n) =
      (kernel (Sum.elim m n) ⊓ supported (a ⁻¹' (κY ⁻¹' {k}))).prod
        (kernel (Sum.elim n' l) ⊓ supported (b ⁻¹' (κY ⁻¹' {k}))) := by
    rw [← Submodule.prod_inf_prod, ← matching_inf_ker_seamDegree, inf_right_comm]
  have hD : ∀ d : E → ℤ, d ∈ M₂.map (seamDegree P Q n) ↔
      (∀ e, κ (Sum.inl (κP (n e 1))) ≠ k → d e = 0) ∧
        (∀ v, ∑ e with κP (n e 1) = v, d e = 0) ∧
          ∀ v', ∑ e with κQ (n' e 1) = v', d e = 0 := fun d => by
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨fun e he => ?_, (mem_map_seamDegree_matching hP hQ _).1 ⟨z, hz, rfl⟩⟩
      have h1 := (cutoff_eq_self_iff hSP).2 hz'.1
      show degree (n e) z.1 = 0
      rw [← h1, degree_cutoff_of_notMem hSP (n e) fun he' => he ((hmemP _).1 he')]
    · rintro ⟨hd, hd'⟩
      obtain ⟨z, hz, rfl⟩ := (mem_map_seamDegree_matching hP hQ d).2 hd'
      obtain ⟨h1, h2, h3⟩ := mem_matching.1 hz
      have hd2 : ∀ e, κ (Sum.inl (κP (n e 1))) ≠ k → degree (n e) z.1 = 0 := hd
      refine ⟨(cutoff hSP z.1, cutoff hSQ z.2), ⟨mem_matching.2 ⟨fun i => ?_, fun o => ?_,
        fun e => ?_⟩, cutoff_mem_supported hSP _, cutoff_mem_supported hSQ _⟩, funext fun e => ?_⟩
      · by_cases hi : m i 1 ∈ a ⁻¹' (κY ⁻¹' {k})
        · rw [degree_cutoff_of_mem hSP _ hi, h1]
        · rw [degree_cutoff_of_notMem hSP _ hi]
      · by_cases ho : l o 1 ∈ b ⁻¹' (κY ⁻¹' {k})
        · rw [degree_cutoff_of_mem hSQ _ ho, h2]
        · rw [degree_cutoff_of_notMem hSQ _ ho]
      · by_cases he : κ (Sum.inl (κP (n e 1))) = k
        · rw [degree_cutoff_of_mem hSP _ ((hmemP _).2 he),
            degree_cutoff_of_mem hSQ _ ((hedge' e).2 he), h3]
        · rw [degree_cutoff_of_notMem hSP _ fun he' => he ((hmemP _).1 he'),
            degree_cutoff_of_notMem hSQ _ fun he' => he ((hedge' e).1 he')]
      · show degree (n e) (cutoff hSP z.1) = degree (n e) z.1
        by_cases he : κ (Sum.inl (κP (n e 1))) = k
        · rw [degree_cutoff_of_mem hSP _ ((hmemP _).2 he)]
        · rw [degree_cutoff_of_notMem hSP _ fun he' => he ((hmemP _).1 he'), hd2 e he]
  have e4 := BipartiteFlow.finrank_ker_add_of_fibre (fun e => κP (n e 1))
    (fun e => κQ (n' e 1)) κ hκe hconn k (hκsurj k) (M₂.map (seamDegree P Q n)) hD
  have f5 : Module.Finite ℤ ↥(kernel (Sum.elim m n) ⊓ supported (a ⁻¹' (κY ⁻¹' {k}))) :=
    Submodule.finite_of_le_of_finite (inf_le_left : _ ≤ kernel (Sum.elim m n))
  have f5' : Module.Finite ℤ ↥(kernel (Sum.elim n' l) ⊓ supported (b ⁻¹' (κY ⁻¹' {k}))) :=
    Submodule.finite_of_le_of_finite (inf_le_left : _ ≤ kernel (Sum.elim n' l))
  obtain ⟨f6, e6⟩ := Submodule.finite_prod_and_finrank_eq
    (kernel (Sum.elim m n) ⊓ supported (a ⁻¹' (κY ⁻¹' {k})))
    (kernel (Sum.elim n' l) ⊓ supported (b ⁻¹' (κY ⁻¹' {k})))
  obtain ⟨f7, e7⟩ := Submodule.finite_and_finrank_eq_of_map M₂ (seamDegree P Q n)
    (by rw [hM₂ker]; exact f6) inferInstance
  rw [hM₂ker, e6] at e7
  -- step 3: the classes of the glued space supported over `k`
  have hker : kernelAt κY (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o)) k ⊓
      LinearMap.ker (restrict a b) = SE.map h.boundary := by
    rw [hB, ← h.kernel_inf_ker_restrict (m := m) (l := l), kernelAt, inf_right_comm]
  have hmap : (kernelAt κY (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o)) k).map
      (restrict a b) = M₂ := by
    ext z
    constructor
    · rintro ⟨γ, ⟨hγ, hγ'⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← h.map_restrict_kernel]
        exact ⟨γ, hγ, rfl⟩
      · have h1 := (cutoff_eq_self_iff hSY).2 hγ'
        show pullback a γ ∈ supported (a ⁻¹' (κY ⁻¹' {k}))
        rw [← h1, pullback_cutoff]
        exact cutoff_mem_supported _ _
      · have h1 := (cutoff_eq_self_iff hSY).2 hγ'
        show pullback b γ ∈ supported (b ⁻¹' (κY ⁻¹' {k}))
        rw [← h1, pullback_cutoff]
        exact cutoff_mem_supported _ _
    · rintro ⟨hz, hz1, hz2⟩
      rw [← h.map_restrict_kernel] at hz
      obtain ⟨γ, hγ, rfl⟩ := hz
      refine ⟨cutoff hSY γ, ⟨cutoff_mem_kernel hSY hγ, cutoff_mem_supported hSY γ⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · show pullback a (cutoff hSY γ) = pullback a γ
        rw [pullback_cutoff]
        exact (cutoff_eq_self_iff hSP).2 hz1
      · show pullback b (cutoff hSY γ) = pullback b γ
        rw [pullback_cutoff]
        exact (cutoff_eq_self_iff hSQ).2 hz2
  obtain ⟨-, e8⟩ := Submodule.finite_and_finrank_eq_of_map
    (kernelAt κY (Sum.elim (fun i => a.comp (m i)) fun o => b.comp (l o)) k) (restrict a b)
    (by rw [hker]; infer_instance) (by rw [hmap]; exact f7)
  rw [hker, hmap] at e8
  -- step 4: the two pieces, component by component
  have e9 := finrank_kernel_inf_supported_preimage hcP.isLocallyConstant (Sum.elim m n)
    (Finset.univ.filter fun v => κ (Sum.inl v) = k)
  have e10 := finrank_kernel_inf_supported_preimage hcQ.isLocallyConstant (Sum.elim n' l)
    (Finset.univ.filter fun v' => κ (Sum.inr v') = k)
  have hsetP : κP ⁻¹' ((Finset.univ.filter fun v => κ (Sum.inl v) = k : Finset V) : Set V) =
      a ⁻¹' (κY ⁻¹' {k}) := by
    ext p
    rw [hmemP]
    simp
  have hsetQ : κQ ⁻¹' ((Finset.univ.filter fun v' => κ (Sum.inr v') = k : Finset V') : Set V') =
      b ⁻¹' (κY ⁻¹' {k}) := by
    ext q
    rw [hmemQ]
    simp
  rw [hsetP] at e9
  rw [hsetQ] at e10
  rw [← e9, ← e10]
  omega

end IsCircleGluing

end Bruschlinsky

/-! ### Winding numbers of round circles -/

namespace Circle

/-- A nowhere vanishing continuous complex function has a continuous direction: the map to the
circle `x ↦ f x / ‖f x‖`. -/
theorem exists_direction {A : Type*} [TopologicalSpace A] (f : C(A, ℂ)) (hf : ∀ x, f x ≠ 0) :
    ∃ u : C(A, Circle), ∀ x, (u x : ℂ) = f x / ‖f x‖ := by
  have hmem : ∀ x, f x / ‖f x‖ ∈ Submonoid.unitSphere ℂ := fun x => by
    have : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 (hf x)
    simp [Submonoid.unitSphere, this]
  have hcont : Continuous fun x => f x / (‖f x‖ : ℂ) :=
    f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) fun x => by
      simpa using hf x
  exact ⟨⟨fun x => ⟨f x / ‖f x‖, hmem x⟩, hcont.subtype_mk _⟩, fun x => rfl⟩

/-- The pointwise product of two self-maps of the circle has the sum of their degrees. -/
theorem degree_mul (f g : C(Circle, Circle)) : degree (f * g) = degree f + degree g := by
  have h := degree_zpow_mul_zpow f g 1 1
  simp only [zpow_one, one_mul] at h
  rw [← h]
  rfl

/-- A loop on the circle formed by the directions of the points of a loop in an open half plane
bounded by a line through the origin has degree zero. -/
theorem degree_eq_zero_of_re_pos (u : C(Circle, Circle)) (p : C(Circle, ℂ)) (c : ℂ)
    (hre : ∀ z, 0 < (c * p z).re) (hu : ∀ z, (u z : ℂ) = p z / ‖p z‖) : degree u = 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    simpa using hre 1
  have hp : ∀ z, p z ≠ 0 := fun z hz => by
    have := hre z
    simp [hz] at this
  have hexp : ∀ w : ℂ, w ≠ 0 → Complex.exp (Complex.arg w * Complex.I) = w / ‖w‖ := fun w hw => by
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    have h2 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    rw [eq_div_iff h2, mul_comm]
    exact h1
  have hm : Continuous fun z => c * p z := continuous_const.mul p.continuous
  have hcont : Continuous fun z => Complex.arg (c * p z) - Complex.arg c := by
    refine Continuous.sub (continuous_iff_continuousAt.2 fun z => ?_) continuous_const
    exact ContinuousAt.comp (g := Complex.arg) (f := fun z => c * p z)
      (Complex.continuousAt_arg (Or.inl (hre z))) hm.continuousAt
  refine Bruschlinsky.isNull_iff_degree_eq_zero.1 ⟨⟨_, hcont⟩, fun z => Circle.ext ?_⟩
  rw [hu, Circle.coe_exp]
  simp only [ContinuousMap.coe_mk]
  push_cast
  rw [sub_mul, Complex.exp_sub, hexp _ (mul_ne_zero hc (hp z)), hexp _ hc, norm_mul]
  have h1 : (‖c‖ : ℂ) ≠ 0 := by simpa using hc
  have h2 : (‖p z‖ : ℂ) ≠ 0 := by simpa using hp z
  push_cast
  field_simp

/-- The winding number of a round circle about a point inside it: the directions of the points
`a + r z` of a circle that surrounds the origin form a loop of degree one. -/
theorem degree_eq_one_of_norm_lt (u : C(Circle, Circle)) (a : ℂ) (r : ℝ) (har : ‖a‖ < r)
    (hu : ∀ z : Circle, (u z : ℂ) = (a + r * z) / ‖a + r * z‖) : degree u = 1 := by
  let q : C(Circle, ℂ) := ⟨fun z => r + a * ((z⁻¹ : Circle) : ℂ), by fun_prop⟩
  have hre : ∀ z, 0 < ((1 : ℂ) * q z).re := fun z => by
    have h1 : ‖a * ((z⁻¹ : Circle) : ℂ)‖ = ‖a‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
    have h2 := Complex.abs_re_le_norm (a * ((z⁻¹ : Circle) : ℂ))
    have h3 := neg_abs_le (a * ((z⁻¹ : Circle) : ℂ)).re
    simp only [one_mul, q, ContinuousMap.coe_mk, Complex.add_re, Complex.ofReal_re]
    linarith
  have hq : ∀ z, q z ≠ 0 := fun z hz => by
    have := hre z
    simp [hz] at this
  obtain ⟨v, hv⟩ := exists_direction q hq
  have hv0 : degree v = 0 := degree_eq_zero_of_re_pos v q 1 hre hv
  have huv : u = ContinuousMap.id Circle * v := by
    ext z
    have h1 : a + r * (z : ℂ) = z * q z := by
      simp only [q, ContinuousMap.coe_mk, Circle.coe_inv]
      field_simp
      ring
    rw [hu, h1, ContinuousMap.mul_apply, ContinuousMap.id_apply, Circle.coe_mul, hv, norm_mul,
      Circle.norm_coe, one_mul, mul_div_assoc]
  rw [huv, degree_mul, degree_id, hv0, add_zero]

/-- The winding number of a round circle about a point outside it: the directions of the points
`a + r z` of a circle that does not surround the origin form a loop of degree zero. -/
theorem degree_eq_zero_of_lt_norm (u : C(Circle, Circle)) (a : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (har : r < ‖a‖) (hu : ∀ z : Circle, (u z : ℂ) = (a + r * z) / ‖a + r * z‖) :
    degree u = 0 := by
  have ha : a ≠ 0 := fun h => by
    rw [h, norm_zero] at har
    linarith
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine degree_eq_zero_of_re_pos u ⟨fun z => a + r * (z : ℂ), by fun_prop⟩ a⁻¹ (fun z => ?_) hu
  have h1 : a⁻¹ * (a + r * (z : ℂ)) = 1 + a⁻¹ * (r * z) := by
    field_simp
  have h2 : ‖a⁻¹ * (r * (z : ℂ))‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr, inv_mul_lt_iff₀ ha', mul_one]
    exact har
  have h3 := Complex.abs_re_le_norm (a⁻¹ * (r * (z : ℂ)))
  have h4 := neg_abs_le (a⁻¹ * (r * (z : ℂ))).re
  rw [ContinuousMap.coe_mk, h1, Complex.add_re, Complex.one_re]
  linarith

end Circle

namespace Bruschlinsky

/-! ### The disc and the pair of pants -/

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A contractible space has no non-zero class. -/
theorem eq_zero_of_contractibleSpace {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]
    (α : H1 Y) : α = 0 := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  exact cls_eq_zero_iff.2 (isNull_of_contractibleSpace u)

/-- A compact space that is mapped injectively onto the closed unit disc of the plane has
no non-zero class. -/
theorem eq_zero_of_range_eq_closedBall (ι : C(X, ℂ)) (hι : Function.Injective ι)
    (hr : Set.range ι = Metric.closedBall 0 1) (α : H1 X) : α = 0 := by
  have hemb : IsEmbedding ι := (ι.continuous.isClosedEmbedding hι).isEmbedding
  let e : X ≃ₜ Metric.closedBall (0 : ℂ) 1 := hemb.toHomeomorph.trans (Homeomorph.setCongr hr)
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have h := eq_zero_of_contractibleSpace ((pullbackEquiv e).symm α)
  simpa using congrArg (pullbackEquiv e) h

/-- A class of the pair of pants with degree zero along the two inner circles is zero. -/
theorem eq_zero_of_degree_pants (ι : C(X, ℂ)) (hι : Function.Injective ι)
    (hr : Set.range ι = {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖})
    (γ₁ γ₂ : C(Circle, X)) (h₁ : ∀ z : Circle, ι (γ₁ z) = -1 / 4 + (z : ℂ) / 12)
    (h₂ : ∀ z : Circle, ι (γ₂ z) = 1 / 4 + (z : ℂ) / 12) (α : H1 X)
    (hα₁ : degree γ₁ α = 0) (hα₂ : degree γ₂ α = 0) : α = 0 := by
  have hmem : ∀ x, ‖ι x‖ ≤ 1 ∧ 1 / 12 ≤ ‖ι x + 1 / 4‖ ∧ 1 / 12 ≤ ‖ι x - 1 / 4‖ := fun x => by
    have : ι x ∈ Set.range ι := ⟨x, rfl⟩
    rw [hr] at this
    exact this
  -- the centres of the two holes, and the two closed hole discs mapped into the unit disc
  let c : Bool → ℂ := fun e => bif e then -1 / 4 else 1 / 4
  have hc : ∀ e, ‖c e‖ = 1 / 4 := by
    rintro (_ | _) <;> simp [c]
  have hball : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 := fun w =>
    mem_closedBall_zero_iff.1 w.2
  let a : C(X, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun x => ⟨ι x, mem_closedBall_zero_iff.2 (hmem x).1⟩, by fun_prop⟩
  have hb : ∀ q : Bool × Metric.closedBall (0 : ℂ) 1,
      c q.1 + (q.2 : ℂ) / 12 ∈ Metric.closedBall (0 : ℂ) 1 := fun q => by
    have h1 := norm_add_le (c q.1) ((q.2 : ℂ) / 12)
    have h2 : ‖(q.2 : ℂ) / 12‖ = ‖(q.2 : ℂ)‖ / 12 := by simp
    have h3 := hball q.2
    rw [mem_closedBall_zero_iff]
    rw [hc, h2] at h1
    linarith
  let b : C(Bool × Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun q => ⟨c q.1 + (q.2 : ℂ) / 12, hb q⟩, Continuous.subtype_mk
      (((continuous_of_discreteTopology (f := c)).comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).div_const _)) _⟩
  let n : Bool → C(Circle, X) := fun e => bif e then γ₁ else γ₂
  let n' : Bool → C(Circle, Bool × Metric.closedBall (0 : ℂ) 1) := fun e =>
    ⟨fun z => (e, ⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩), by fun_prop⟩
  have hn : ∀ e z, ι (n e z) = c e + (z : ℂ) / 12 := by
    rintro (_ | _) z
    · simpa [n, c] using h₂ z
    · simpa [n, c] using h₁ z
  -- the unit disc is the pair of pants with the two hole discs glued in
  have hglue : IsCircleGluing a b n n' := by
    refine ⟨fun x y hxy => hι (congrArg Subtype.val hxy), ?_, ?_,
      fun e z => Subtype.ext (hn e z), ?_, ?_⟩
    · rintro ⟨e, w⟩ ⟨e', w'⟩ hq
      have hq' : c e + (w : ℂ) / 12 = c e' + (w' : ℂ) / 12 := congrArg Subtype.val hq
      have hw := hball w
      have hw' := hball w'
      have hee : e = e' := by
        by_contra hne
        have h3 : ‖c e - c e'‖ = 1 / 2 := by
          rcases e with _ | _ <;> rcases e' with _ | _ <;> simp [c] at hne ⊢ <;> norm_num
        have h4 : c e - c e' = ((w' : ℂ) - w) / 12 := by linear_combination hq'
        have h5 : ‖((w' : ℂ) - w) / 12‖ = ‖(w' : ℂ) - w‖ / 12 := by simp
        have h6 := norm_sub_le (w' : ℂ) w
        rw [h4, h5] at h3
        linarith
      subst hee
      have h7 : (w : ℂ) = w' := by linear_combination 12 * hq'
      rw [Subtype.ext h7]
    · intro y
      have hy := hball y
      by_cases hy1 : 1 / 12 ≤ ‖(y : ℂ) + 1 / 4‖
      · by_cases hy2 : 1 / 12 ≤ ‖(y : ℂ) - 1 / 4‖
        · have h3 : (y : ℂ) ∈ Set.range ι := by
            rw [hr]
            exact ⟨hy, hy1, hy2⟩
          obtain ⟨x, hx⟩ := h3
          exact Or.inl ⟨x, Subtype.ext hx⟩
        · refine Or.inr ⟨(false, ⟨12 * ((y : ℂ) - 1 / 4), ?_⟩), Subtype.ext ?_⟩
          · rw [mem_closedBall_zero_iff, norm_mul]
            norm_num
            linarith
          · simp only [b, c, ContinuousMap.coe_mk, cond_false]
            ring
      · refine Or.inr ⟨(true, ⟨12 * ((y : ℂ) + 1 / 4), ?_⟩), Subtype.ext ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul]
          norm_num
          linarith
        · simp only [b, c, ContinuousMap.coe_mk, cond_true]
          ring
    · rintro p ⟨e, w⟩ hpq
      have hpq' : ι p = c e + (w : ℂ) / 12 := congrArg Subtype.val hpq
      have hw := hball w
      have h3 : 1 / 12 ≤ ‖ι p - c e‖ := by
        rcases e with _ | _
        · simpa [c] using (hmem p).2.2
        · have := (hmem p).2.1
          simpa [c, neg_div] using this
      have h4 : ‖(w : ℂ) / 12‖ = ‖(w : ℂ)‖ / 12 := by simp
      rw [hpq', add_sub_cancel_left, h4] at h3
      have hw2 : ‖(w : ℂ)‖ = 1 := le_antisymm hw (by linarith)
      obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw2⟩, rfl⟩
      refine ⟨e, z, hι ?_, Prod.ext rfl (Subtype.ext hz)⟩
      rw [hn, hpq', hz]
    · rintro ⟨e, z⟩ ⟨e', z'⟩ hq
      simp only [n', ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at hq
      exact Prod.ext hq.1 (Circle.ext hq.2)
  obtain ⟨β, hβ, -⟩ := hglue.exists_pullback_eq α 0 (by
    rintro (_ | _)
    · simpa [n] using hα₂
    · simpa [n] using hα₁)
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  rw [← hβ, eq_zero_of_contractibleSpace β, map_zero]

/-- The classes of the pair of pants: the degrees along the two inner circles and the
outer circle, all three counterclockwise, are the triples with `d₁ + d₂ = d₀`. -/
theorem exists_degree_pants_iff (ι : C(X, ℂ)) (hι : Function.Injective ι)
    (hr : Set.range ι = {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖})
    (γ₁ γ₂ γ₀ : C(Circle, X)) (h₁ : ∀ z : Circle, ι (γ₁ z) = -1 / 4 + (z : ℂ) / 12)
    (h₂ : ∀ z : Circle, ι (γ₂ z) = 1 / 4 + (z : ℂ) / 12) (h₀ : ∀ z : Circle, ι (γ₀ z) = z)
    (d₁ d₂ d₀ : ℤ) :
    (∃ α : H1 X, degree γ₁ α = d₁ ∧ degree γ₂ α = d₂ ∧ degree γ₀ α = d₀) ↔ d₁ + d₂ = d₀ := by
  have hmem : ∀ x, ‖ι x‖ ≤ 1 ∧ 1 / 12 ≤ ‖ι x + 1 / 4‖ ∧ 1 / 12 ≤ ‖ι x - 1 / 4‖ := fun x => by
    have : ι x ∈ Set.range ι := ⟨x, rfl⟩
    rw [hr] at this
    exact this
  -- the directions from the centres of the two holes
  obtain ⟨u₁, hu₁⟩ := Circle.exists_direction ⟨fun x => ι x + 1 / 4, by fun_prop⟩ fun x hx => by
    have := (hmem x).2.1
    simp only [ContinuousMap.coe_mk] at hx
    rw [hx, norm_zero] at this
    norm_num at this
  obtain ⟨u₂, hu₂⟩ := Circle.exists_direction ⟨fun x => ι x - 1 / 4, by fun_prop⟩ fun x hx => by
    have := (hmem x).2.2
    simp only [ContinuousMap.coe_mk] at hx
    rw [hx, norm_zero] at this
    norm_num at this
  simp only [ContinuousMap.coe_mk] at hu₁ hu₂
  -- their degrees along the three boundary circles
  have d11 : degree γ₁ (cls u₁) = 1 := by
    rw [degree_cls]
    refine Circle.degree_eq_one_of_norm_lt _ 0 (1 / 12) (by norm_num) fun z => ?_
    have e : ι (γ₁ z) + 1 / 4 = 0 + ((1 / 12 : ℝ) : ℂ) * z := by
      rw [h₁]
      push_cast
      ring
    rw [ContinuousMap.comp_apply, hu₁, e]
  have d12 : degree γ₂ (cls u₁) = 0 := by
    rw [degree_cls]
    refine Circle.degree_eq_zero_of_lt_norm _ (1 / 2) (1 / 12) (by norm_num) (by norm_num)
      fun z => ?_
    have e : ι (γ₂ z) + 1 / 4 = 1 / 2 + ((1 / 12 : ℝ) : ℂ) * z := by
      rw [h₂]
      push_cast
      ring
    rw [ContinuousMap.comp_apply, hu₁, e]
  have d10 : degree γ₀ (cls u₁) = 1 := by
    rw [degree_cls]
    refine Circle.degree_eq_one_of_norm_lt _ (1 / 4) 1 (by norm_num) fun z => ?_
    have e : ι (γ₀ z) + 1 / 4 = 1 / 4 + ((1 : ℝ) : ℂ) * z := by
      rw [h₀]
      push_cast
      ring
    rw [ContinuousMap.comp_apply, hu₁, e]
  have d21 : degree γ₁ (cls u₂) = 0 := by
    rw [degree_cls]
    refine Circle.degree_eq_zero_of_lt_norm _ (-1 / 2) (1 / 12) (by norm_num) (by norm_num)
      fun z => ?_
    have e : ι (γ₁ z) - 1 / 4 = -1 / 2 + ((1 / 12 : ℝ) : ℂ) * z := by
      rw [h₁]
      push_cast
      ring
    rw [ContinuousMap.comp_apply, hu₂, e]
  have d22 : degree γ₂ (cls u₂) = 1 := by
    rw [degree_cls]
    refine Circle.degree_eq_one_of_norm_lt _ 0 (1 / 12) (by norm_num) fun z => ?_
    have e : ι (γ₂ z) - 1 / 4 = 0 + ((1 / 12 : ℝ) : ℂ) * z := by
      rw [h₂]
      push_cast
      ring
    rw [ContinuousMap.comp_apply, hu₂, e]
  have d20 : degree γ₀ (cls u₂) = 1 := by
    rw [degree_cls]
    refine Circle.degree_eq_one_of_norm_lt _ (-1 / 4) 1 (by norm_num) fun z => ?_
    have e : ι (γ₀ z) - 1 / 4 = -1 / 4 + ((1 : ℝ) : ℂ) * z := by
      rw [h₀]
      push_cast
      ring
    rw [ContinuousMap.comp_apply, hu₂, e]
  constructor
  · rintro ⟨α, rfl, rfl, rfl⟩
    have h0 : α - degree γ₁ α • cls u₁ - degree γ₂ α • cls u₂ = 0 :=
      eq_zero_of_degree_pants ι hι hr γ₁ γ₂ h₁ h₂ _ (by simp [d11, d21]) (by simp [d12, d22])
    have hα : α = degree γ₁ α • cls u₁ + degree γ₂ α • cls u₂ := by
      rw [sub_sub, sub_eq_zero] at h0
      exact h0
    have h3 := congrArg (degree γ₀) hα
    simp only [map_add, map_zsmul, d10, d20, smul_eq_mul, mul_one] at h3
    exact h3.symm
  · rintro rfl
    exact ⟨d₁ • cls u₁ + d₂ • cls u₂, by simp [d11, d21], by simp [d12, d22],
      by simp [d10, d20]⟩

end Bruschlinsky
