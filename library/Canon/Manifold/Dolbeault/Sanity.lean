import Canon.Manifold.Dolbeault
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Checks.HodgeStar
import Canon.Lemmas.Manifold.Dolbeault.Ring
import Canon.Lemmas.Manifold.Dolbeault.Square
import Canon.Lemmas.FurtherNotions.TopologicalWedge
import Canon.Models.SquareTorus
import Canon.Manifold.TensorDolbeault.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.Manifold.Dolbeault.TorusProduct

/-!
# Tests for `∂̄`, the wedge product and Dolbeault cohomology

On any complex manifold: `∂̄` keeps, of a derivative that splits into types `(p + 1, q)` and
`(p, q + 1)`, the second part; on forms of type `(0, q)` it is the `(0, q + 1)` part of `d`, squares
to zero and obeys the Leibniz rule.  The wedge product is bilinear, associative and graded
commutative.  Classes exist for exactly the closed forms of the type, two differ by `∂̄`-exact
forms, products exist, are unique and make a graded commutative algebra with unit, and the groups
vanish above the dimension.

With values in any topological algebra the wedge product is bilinear and associative, graded
commutative where the values commute, preserved by continuous homomorphisms of algebras, and
Mathlib's product of alternating maps followed by the multiplication.  Matrices of forms multiply as
matrices, and series of forms, with values in the completion of a graded algebra, as series.  With
values in the imaginary quaternions `a ∧ ⋆a = -⟨a, a⟩ vol`.  The exterior derivative of a product
obeys the Leibniz rule, and pulling back preserves products.

On `ℂ²`: `∂̄ (z̄₁ A) = dz̄₁ ∧ A` and `∂̄ (z₁ A) = 0` for every constant one-form `A`, so
`∂̄ (z̄₁ dz₂) = dz̄₁ ∧ dz₂`.  With values in `End ℂ²` the wedge square of a one-form is the
commutator and need not vanish.  On `ℂ` the class of `dz̄` is zero; on the torus `ℂ / (ℤ + iℤ)` it
is not.  On the torus `ℂ² / ℤ[i]²` the classes of `dz̄₁` and `dz̄₂` have a product that is not zero.
The product with a closed form of type `(1, 1)`, such as a Kähler form, commutes with `∂̄`.
-/

namespace Manifold.DolbeaultSanity

open scoped Manifold ContDiff ComplexConjugate
open Complex (I)
open DolbeaultCohomology

set_option maxSynthPendingDepth 3

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {p q r s t u : ℕ}

/-- Let `η` be of type `(p, q)`, that is, multiplying all arguments by `-i` multiplies it by
`(-i) ^ p i ^ q`, and let `dη = a + b` with `a` of type `(p + 1, q)` and `b` of type `(p, q + 1)`.
Then `∂̄η = b`. -/
theorem dolbeault_eq_of_types {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℂ}
    (hη : IsSmoothForm 𝓘(ℝ, E) η) (hrot : rotateForm (-I) η = ((-I) ^ p * I ^ q) • η) (x : X)
    (a b : E [⋀^Fin (r + 1)]→L[ℝ] ℂ)
    (hd : ∀ v : Fin (r + 1) → E, extDeriv 𝓘(ℝ, E) η x v = a v + b v)
    (ha : ∀ v, a (fun l => I • v l) = I ^ (p + 1) * (-I) ^ q * a v)
    (hb : ∀ v, b (fun l => I • v l) = I ^ p * (-I) ^ (q + 1) * b v) (v : Fin (r + 1) → E) :
    dolbeault η x v = b v := by
  change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) η x v +
    I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) η) x (fun l => I • v l)) = b v
  rw [hrot, extDeriv_complex_smul _ hη]
  change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) η x v +
    I * ((-I) ^ p * I ^ q * extDeriv 𝓘(ℝ, E) η x (fun l => I • v l))) = b v
  rw [hd, hd, ha, hb]
  have e : (-I) ^ p * I ^ p = 1 := by rw [← mul_pow]; simp
  have e' : I ^ q * (-I) ^ q = 1 := by rw [← mul_pow]; simp
  linear_combination (2⁻¹ * (I * I * (I ^ q * (-I) ^ q) * a v -
      I * I * (I ^ q * (-I) ^ q) * b v)) * e +
    (2⁻¹ * (I * I * a v - I * I * b v)) * e' + (2⁻¹ * (a v - b v)) * Complex.I_mul_I

/-- On a form of type `(0, q)` the value of `∂̄` is the part of type `(0, q + 1)` of `dη`. -/
theorem dolbeault_eq_part {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x)) (x : X) :
    (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from dolbeault η x) =
      antilinearPart (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) :=
  dolbeault_eq_antilinearPart h ha x

/-- `∂̄` of a smooth form of type `(0, q)` is a smooth form of type `(0, q + 1)`. -/
theorem dolbeault_mem {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x)) :
    IsSmoothForm 𝓘(ℝ, E) (dolbeault η) ∧ ∀ x, IsAntilinearForm (E := E) (dolbeault η x) :=
  ⟨h.dolbeault ha, isAntilinearForm_dolbeault h ha⟩

/-- `∂̄ ∂̄ = 0`. -/
theorem dolbeault_square {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x)) :
    dolbeault (dolbeault η) = 0 :=
  dolbeault_dolbeault h ha

/-- `∂̄ (α ∧ β) = ∂̄α ∧ β + (-1)^p α ∧ ∂̄β`. -/
theorem dolbeault_leibniz {α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hα : IsSmoothForm 𝓘(ℝ, E) α)
    (hβ : IsSmoothForm 𝓘(ℝ, E) β) (ha : ∀ x, IsAntilinearForm (E := E) (α x))
    (hb : ∀ x, IsAntilinearForm (E := E) (β x)) (x : X) (v : Fin (p + q + 1) → E) :
    dolbeault (wedgeForms α β) x v =
      wedgeForms (dolbeault α) β x (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℂ) ^ p * wedgeForms α (dolbeault β) x v :=
  dolbeault_wedgeForms_apply hα hβ ha hb x v

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product is bilinear over `ℂ`. -/
theorem wedgeForms_bilinear (α α' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (β β' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) (c : ℂ) :
    wedgeForms (α + α') β = wedgeForms α β + wedgeForms α' β ∧
      wedgeForms α (β + β') = wedgeForms α β + wedgeForms α β' ∧
      wedgeForms (c • α) β = c • wedgeForms α β ∧ wedgeForms α (c • β) = c • wedgeForms α β :=
  ⟨wedgeForms_add_left α α' β, wedgeForms_add_right α β β', wedgeForms_smul_left c α β,
    wedgeForms_smul_right c α β⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- `iα ∧ iβ = -α ∧ β`. -/
theorem wedgeForms_I_smul (α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeForms (I • α) (I • β) = -wedgeForms α β := by
  rw [wedgeForms_smul_left, wedgeForms_smul_right, smul_smul, Complex.I_mul_I, neg_one_smul]

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- `β ∧ α = (-1)^{pq} α ∧ β`. -/
theorem wedgeForms_graded_comm (α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    castDegree (Nat.add_comm q p) (wedgeForms β α) = (-1 : ℂ) ^ (p * q) • wedgeForms α β :=
  wedgeForms_comm α β

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- `α ∧ (β ∧ γ) = (α ∧ β) ∧ γ`. -/
theorem wedgeForms_associative (α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ)
    (γ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℂ) :
    castDegree (Nat.add_assoc p q r).symm (wedgeForms α (wedgeForms β γ)) =
      wedgeForms (wedgeForms α β) γ :=
  wedgeForms_assoc α β γ

/-- A form has a class exactly when it is smooth, of type `(0, q)` and closed. -/
theorem exists_class_iff (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    (∃ c : DolbeaultCohomology E X q, IsClassOf η c) ↔
      IsSmoothForm 𝓘(ℝ, E) η ∧ (∀ x, IsAntilinearForm (E := E) (η x)) ∧ dolbeault η = 0 :=
  ⟨fun ⟨_, h⟩ => ⟨h.mem.1, h.mem.2, h.closed⟩, fun h => exists_class ⟨h.1, h.2.1⟩ h.2.2⟩

/-- Every class is the class of a form. -/
theorem exists_form (c : DolbeaultCohomology E X q) : ∃ η, IsClassOf η c :=
  exists_isClassOf c

/-- The class of a form is unique. -/
theorem isClassOf_unique {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a b : DolbeaultCohomology E X q} (ha : IsClassOf η a) (hb : IsClassOf η b) : a = b :=
  ha.unique hb

/-- The class is linear in the form. -/
theorem isClassOf_linear {η θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a b : DolbeaultCohomology E X q} (c : ℂ) (ha : IsClassOf η a) (hb : IsClassOf θ b) :
    IsClassOf (η + c • θ) (a + c • b) :=
  ha.add (hb.smul c)

/-- In positive degree two forms have one class exactly when they differ by a `∂̄ζ`. -/
theorem isClassOf_eq_iff {η θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] ℂ}
    {a b : DolbeaultCohomology E X (q + 1)} (ha : IsClassOf η a) (hb : IsClassOf θ b) :
    a = b ↔ ∃ ζ, IsSmoothForm 𝓘(ℝ, E) ζ ∧ (∀ x, IsAntilinearForm (E := E) (ζ x)) ∧
      dolbeault ζ = η - θ :=
  (ha.eq_iff hb).trans ⟨fun ⟨⟨ζ, hs, ht⟩, he⟩ => ⟨ζ, hs, ht, he⟩,
    fun ⟨ζ, hs, ht, he⟩ => ⟨⟨ζ, hs, ht⟩, he⟩⟩

/-- A form represents zero in positive degree exactly when it is closed and is `∂̄` of a smooth
form of type `(0, q)`. -/
theorem isClassOf_zero_iff (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] ℂ) :
    IsClassOf η 0 ↔
      IsSmoothForm 𝓘(ℝ, E) η ∧ (∀ x, IsAntilinearForm (E := E) (η x)) ∧ dolbeault η = 0 ∧
        ∃ ζ, IsSmoothForm 𝓘(ℝ, E) ζ ∧ (∀ x, IsAntilinearForm (E := E) (ζ x)) ∧
          dolbeault ζ = η := by
  constructor
  · rintro ⟨h, h', hmk⟩
    obtain ⟨⟨ζ, hζ⟩, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 hmk
    exact ⟨h.1, h.2, h', ζ, hζ.1, hζ.2, he⟩
  · rintro ⟨hs, ht, hc, ζ, hζs, hζt, he⟩
    refine ⟨⟨hs, ht⟩, hc, (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
    exact ⟨⟨ζ, hζs, hζt⟩, he⟩

/-- In degree zero nothing is divided out: a form representing zero is zero. -/
theorem isClassOf_zero_degree_zero (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℂ)
    (h : IsClassOf η 0) : η = 0 := by
  obtain ⟨_, _, hmk⟩ := h
  have h2 := (Submodule.Quotient.mk_eq_zero _).1 hmk
  exact (Submodule.mem_bot ℂ).1 h2

/-- The groups are those with coefficients in the tensor powers of the cotangent bundle in rank
zero: a linear equivalence sends the class of a form to the class of that form. -/
theorem exists_equiv_tensorDolbeaultCohomology :
    ∃ e : DolbeaultCohomology E X q ≃ₗ[ℂ] TensorDolbeaultCohomology E X 0 q,
      ∀ η c, IsClassOf η c ↔ TensorDolbeaultCohomology.IsClassOf (rankZeroForm η) (e c) :=
  TensorDolbeaultSanity.exists_rankZero_equiv

/-- The product of two classes exists and is unique. -/
theorem existsUnique_isWedgeProduct (a : DolbeaultCohomology E X p)
    (b : DolbeaultCohomology E X q) :
    ∃! c : DolbeaultCohomology E X (p + q), IsWedgeProduct a b c :=
  let ⟨c, hc⟩ := exists_isWedgeProduct a b rfl
  ⟨c, hc, fun _ h => h.unique hc⟩

/-- One product of representing forms gives the product of the classes. -/
theorem isWedgeProduct_of_forms {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} {a : DolbeaultCohomology E X p}
    {b : DolbeaultCohomology E X q} (ha : IsClassOf η a) (hb : IsClassOf θ b) (h : p + q = r)
    {c : DolbeaultCohomology E X r} (hc : IsClassOf (castDegree h (wedgeForms η θ)) c) :
    IsWedgeProduct a b c :=
  isWedgeProduct_of_isClassOf ha hb h hc

/-- The product is bilinear. -/
theorem isWedgeProduct_bilinear :
    ∃ cup : DolbeaultCohomology E X p →ₗ[ℂ] DolbeaultCohomology E X q →ₗ[ℂ]
        DolbeaultCohomology E X (p + q), ∀ a b, IsWedgeProduct a b (cup a b) :=
  exists_cup rfl

/-- The product is graded commutative. -/
theorem isWedgeProduct_graded_comm {a : DolbeaultCohomology E X p} {b : DolbeaultCohomology E X q}
    {c : DolbeaultCohomology E X r} (hc : IsWedgeProduct a b c) :
    IsWedgeProduct b a ((-1 : ℂ) ^ (p * q) • c) :=
  hc.symm

/-- The product is associative. -/
theorem isWedgeProduct_assoc {a : DolbeaultCohomology E X p} {b : DolbeaultCohomology E X q}
    {c : DolbeaultCohomology E X r} {ab : DolbeaultCohomology E X s}
    {bc : DolbeaultCohomology E X t} {d : DolbeaultCohomology E X u} (hab : IsWedgeProduct a b ab)
    (hbc : IsWedgeProduct b c bc) (hd : IsWedgeProduct ab c d) : IsWedgeProduct a bc d :=
  hab.assoc hbc hd

/-- The class of the constant `1` is a unit. -/
theorem isWedgeProduct_unit {e : DolbeaultCohomology E X 0}
    (he : IsClassOf (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) e)
    (a : DolbeaultCohomology E X q) : IsWedgeProduct e a a :=
  DolbeaultCohomology.isWedgeProduct_one he a

/-- The groups vanish above the dimension. -/
theorem subsingleton_above_dimension [FiniteDimensional ℂ E] (h : Module.finrank ℂ E < q) :
    Subsingleton (DolbeaultCohomology E X q) :=
  subsingleton_of_finrank_lt h

end General

section TopologicalAlgebra

open FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {p q r : ℕ}
  {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]

/-- With values in any topological algebra the product is bilinear over the real numbers. -/
theorem wedgeForms_bilinear_topological (α α' : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β β' : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) (c : ℝ) :
    wedgeForms (α + α') β = wedgeForms α β + wedgeForms α' β ∧
      wedgeForms α (β + β') = wedgeForms α β + wedgeForms α β' ∧
      wedgeForms (c • α) β = c • wedgeForms α β ∧ wedgeForms α (c • β) = c • wedgeForms α β :=
  ⟨TopologicalWedge.wedgeForms_add_left α α' β, TopologicalWedge.wedgeForms_add_right α β β',
    funext fun x => TopologicalWedge.wedgeAt_smul_left (E := E) c (α x) (β x),
    funext fun x => TopologicalWedge.wedgeAt_smul_right (E := E) c (α x) (β x)⟩

/-- With values in any topological algebra, whether the values commute or not,
`(α ∧ β) ∧ γ = α ∧ (β ∧ γ)`. -/
theorem wedgeForms_associative_topological (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A)
    (γ : (x : X) → TangentSpace J x [⋀^Fin r]→L[ℝ] A) (x : X)
    (v : Fin (p + q + r) → TangentSpace J x) :
    wedgeForms (wedgeForms α β) γ x v =
      wedgeForms α (wedgeForms β γ) x (v ∘ Fin.cast (Nat.add_assoc p q r).symm) :=
  TopologicalWedge.wedgeForms_assoc α β γ x v

/-- Where the values of `α` commute with those of `β`, `α ∧ β = (-1)^{pq} β ∧ α`. -/
theorem wedgeForms_graded_comm_topological (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) (h : ∀ x u w, Commute (α x u) (β x w))
    (x : X) (v : Fin (p + q) → TangentSpace J x) :
    wedgeForms α β x v =
      (-1 : ℝ) ^ (p * q) • wedgeForms β α x (v ∘ Fin.cast (Nat.add_comm q p)) :=
  TopologicalWedge.wedgeForms_comm α β h x v

/-- The product with a function `f` on the right multiplies the values by `f` on the right. -/
theorem wedgeForms_function (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    {f : (x : X) → TangentSpace J x [⋀^Fin 0]→L[ℝ] A} (x : X) (v : Fin p → TangentSpace J x) :
    wedgeForms α f x v = α x v * f x ![] := by
  have h : f x = ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f x ![]) :=
    ContinuousAlternatingMap.ext fun w => congrArg (f x) (Subsingleton.elim w _)
  refine Eq.trans ?_ (TopologicalWedge.wedgeAt_const_right (E := E) (α x) (f x ![]) v)
  exact congrArg (fun b => wedgeAt (E := E) (q := 0) (α x) b v) h

/-- A continuous homomorphism of the algebras of values carries wedge products to wedge products. -/
theorem map_wedgeForms {B : Type*} [Ring B] [Algebra ℝ B] [TopologicalSpace B]
    [IsTopologicalRing B] (f : A →A[ℝ] B) (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) (x : X)
    (v : Fin (p + q) → TangentSpace J x) :
    f (wedgeForms α β x v) =
      wedgeForms (fun x => f.toContinuousLinearMap.compContinuousAlternatingMap (α x))
        (fun x => f.toContinuousLinearMap.compContinuousAlternatingMap (β x)) x v :=
  (DFunLike.congr_fun (TopologicalWedge.map_wedgeAt (E := E) f (α x) (β x)) v).symm

/-- The wedge product on a vector space is Mathlib's product followed by the multiplication. -/
private theorem wedgeAt_eq_domCoprod (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (v : Fin (p + q) → E) :
    wedgeAt a b v = LinearMap.mul' ℝ A
      (a.toAlternatingMap.domCoprod b.toAlternatingMap (v ∘ finSumFinEquiv)) := by
  have h := DFunLike.congr_fun (MultilinearMap.domCoprod_alternization_eq a.toAlternatingMap
    b.toAlternatingMap) (v ∘ finSumFinEquiv)
  rw [MultilinearMap.alternatization_apply, AlternatingMap.smul_apply, Fintype.card_fin,
    Fintype.card_fin] at h
  have h' := congrArg (LinearMap.mul' ℝ A) h
  rw [map_sum, map_nsmul] at h'
  have hs : TopologicalWedge.signedSum
      (fun u : Fin (p + q) → E => a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p)) v =
      (p.factorial * q.factorial) • LinearMap.mul' ℝ A
        (a.toAlternatingMap.domCoprod b.toAlternatingMap (v ∘ finSumFinEquiv)) := by
    refine Eq.trans ?_ h'
    simp only [TopologicalWedge.signedSum]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := p) (n := q)).permCongr]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Equiv.Perm.sign_permCongr, Units.smul_def, Units.smul_def, map_zsmul]
    refine congrArg _ ?_
    change _ = LinearMap.mul' ℝ A (TensorProduct.tmul ℝ
      (a fun i => v (finSumFinEquiv (σ (Sum.inl i))))
      (b fun j => v (finSumFinEquiv (σ (Sum.inr j)))))
    rw [LinearMap.mul'_apply]
    refine congrArg₂ (fun s t : A => s * t) (congrArg a (funext fun i => ?_))
      (congrArg b (funext fun j => ?_))
    · exact congrArg (fun m => v (finSumFinEquiv (σ m))) (finSumFinEquiv_symm_apply_castAdd i)
    · exact congrArg (fun m => v (finSumFinEquiv (σ m))) (finSumFinEquiv_symm_apply_natAdd j)
  have hf (r : A) : ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ •
      ((p.factorial * q.factorial) • r) = r := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul,
      inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 p.factorial_ne_zero)
        (Nat.cast_ne_zero.2 q.factorial_ne_zero)), one_smul]
  exact (TopologicalWedge.wedgeAt_apply (E := E) a b v).trans ((congrArg
    (fun s : A => ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ • s) hs).trans (hf _))

/-- At every point the wedge product is Mathlib's product of alternating maps, which has values in
`A ⊗ A`, followed by the multiplication of `A`. -/
theorem wedgeForms_eq_domCoprod (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) (x : X)
    (v : Fin (p + q) → TangentSpace J x) :
    wedgeForms α β x v = LinearMap.mul' ℝ A
      ((α x).toAlternatingMap.domCoprod (β x).toAlternatingMap (v ∘ finSumFinEquiv)) :=
  wedgeAt_eq_domCoprod (E := E) (α x) (β x) v

/-- Real forms `θ`, `η` and elements `a`, `b` of the algebra: `(θ a) ∧ (η b) = (θ ∧ η) ab`. -/
theorem wedgeForms_tensor (θ : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] ℝ)
    (η : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ) (a b : A)
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A}
    {β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A} (hα : ∀ x v, α x v = θ x v • a)
    (hβ : ∀ x v, β x v = η x v • b) (x : X) (v : Fin (p + q) → TangentSpace J x) :
    wedgeForms α β x v = wedgeForms θ η x v • (a * b) := by
  refine ((TopologicalWedge.wedgeAt_apply (E := E) _ _ v).trans ?_).trans
    (congrArg (· • (a * b)) (TopologicalWedge.wedgeAt_apply (E := E) (θ x) (η x) v).symm)
  simp only [TopologicalWedge.signedSum, smul_eq_mul, mul_smul, Finset.sum_smul]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [smul_assoc, ← smul_mul_smul_comm]
  exact congrArg _ (congrArg₂ _ (hα x _) (hβ x _))

/-- Matrices of forms are multiplied as matrices: `(α ∧ β)ᵢⱼ = ∑ₖ αᵢₖ ∧ βₖⱼ`. -/
theorem wedgeForms_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (a : n → n → (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (b : n → n → (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A)
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] Matrix n n A}
    {β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] Matrix n n A}
    (hα : ∀ x v i k, α x v i k = a i k x v) (hβ : ∀ x v k j, β x v k j = b k j x v) (x : X)
    (v : Fin (p + q) → TangentSpace J x) (i j : n) :
    wedgeForms α β x v i j = ∑ k, wedgeForms (a i k) (b k j) x v := by
  have h (k : n) : wedgeForms (a i k) (b k j) x v = _ :=
    TopologicalWedge.wedgeAt_apply (E := E) _ _ v
  simp only [h, ← Finset.smul_sum]
  refine (congrFun (congrFun (TopologicalWedge.wedgeAt_apply (E := E) (α x) (β x) v) i) j).trans ?_
  rw [Matrix.smul_apply]
  refine congrArg _ ?_
  simp only [TopologicalWedge.signedSum]
  rw [Finset.sum_comm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  refine congrArg _ (Matrix.mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_))
  exact congrArg₂ _ (hα x _ i k) (hβ x _ k j)

open scoped PowerSeries.WithPiTopology in
/-- With values in formal power series, the completion of a graded algebra, the component of
degree `n` of `α ∧ β` is the sum of the products `αᵢ ∧ βⱼ` with `i + j = n`. -/
theorem wedgeForms_powerSeries (a : ℕ → (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] ℂ)
    (b : ℕ → (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℂ)
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] PowerSeries ℂ}
    {β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] PowerSeries ℂ}
    (hα : ∀ x v i, PowerSeries.coeff i (α x v) = a i x v)
    (hβ : ∀ x v j, PowerSeries.coeff j (β x v) = b j x v) (x : X)
    (v : Fin (p + q) → TangentSpace J x) (n : ℕ) :
    PowerSeries.coeff n (wedgeForms α β x v) =
      ∑ k ∈ Finset.antidiagonal n, wedgeForms (a k.1) (b k.2) x v := by
  have h (k : ℕ × ℕ) : wedgeForms (a k.1) (b k.2) x v = _ :=
    TopologicalWedge.wedgeAt_apply (E := E) _ _ v
  simp only [h, ← Finset.smul_sum]
  refine (congrArg _ (TopologicalWedge.wedgeAt_apply (E := E) (α x) (β x) v)).trans ?_
  rw [LinearMap.map_smul_of_tower]
  refine congrArg _ ?_
  simp only [TopologicalWedge.signedSum]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum, Units.smul_def, Units.smul_def, map_zsmul]
  refine congrArg _ ((PowerSeries.coeff_mul n _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
  exact congrArg₂ _ (hα x _ k.1) (hβ x _ k.2)

end TopologicalAlgebra

section SignedSums

/-- A signed sum over the permutations of `k + 1` places, by the value at the first place. -/
private theorem sum_perm_fin_succ {k : ℕ} {E A : Type*} [AddCommGroup A]
    (F : E → (Fin k → E) → A) (v : Fin (k + 1) → E) :
    ∑ σ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign σ • F (v (σ 0)) (fun j => v (σ j.succ)) =
      ∑ i : Fin (k + 1), (-1 : ℤˣ) ^ (i : ℕ) • ∑ τ : Equiv.Perm (Fin k),
        Equiv.Perm.sign τ • F (v i) (fun j => v (i.succAbove (τ j))) := by
  let Φ : Fin (k + 1) × Equiv.Perm (Fin k) → Equiv.Perm (Fin (k + 1)) := fun t =>
    t.1.cycleRange⁻¹ * Equiv.Perm.decomposeFin.symm (0, t.2)
  have h0 (t) : Φ t 0 = t.1 := by
    change t.1.cycleRange.symm (Equiv.Perm.decomposeFin.symm (0, t.2) 0) = t.1
    rw [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_symm_zero]
  have hs (t) (j : Fin k) : Φ t j.succ = t.1.succAbove (t.2 j) := by
    change t.1.cycleRange.symm (Equiv.Perm.decomposeFin.symm (0, t.2) j.succ) = _
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      Fin.cycleRange_symm_succ]
  have hsign (t) : Equiv.Perm.sign (Φ t) = (-1) ^ (t.1 : ℕ) * Equiv.Perm.sign t.2 := by
    change Equiv.Perm.sign (t.1.cycleRange⁻¹ * Equiv.Perm.decomposeFin.symm (0, t.2)) = _
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Fin.sign_cycleRange,
      Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  have hinj : Function.Injective Φ := fun s t h => by
    have h1 : s.1 = t.1 := (h0 s).symm.trans
      ((congrArg (fun σ : Equiv.Perm (Fin (k + 1)) => σ 0) h).trans (h0 t))
    refine Prod.ext h1 (Equiv.ext fun j => ?_)
    have h2 := (hs s j).symm.trans
      ((congrArg (fun σ : Equiv.Perm (Fin (k + 1)) => σ j.succ) h).trans (hs t j))
    rw [h1] at h2
    exact Fin.succAbove_right_injective h2
  have hb : Function.Bijective Φ := (Fintype.bijective_iff_injective_and_card Φ).2
    ⟨hinj, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  have h (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
      Equiv.Perm.sign (Φ (i, τ)) • F (v (Φ (i, τ) 0)) (fun j => v (Φ (i, τ) j.succ)) =
        (-1 : ℤˣ) ^ (i : ℕ) • Equiv.Perm.sign τ • F (v i) (fun j => v (i.succAbove (τ j))) := by
    simp only [h0, hs, hsign, mul_smul]
  refine (hb.sum_comp fun σ =>
    Equiv.Perm.sign σ • F (v (σ 0)) (fun j => v (σ j.succ))).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun τ _ => h i τ

/-- Permuting the places multiplies a signed sum by the sign. -/
private theorem sum_perm_comp {n : ℕ} {E A : Type*} [AddCommGroup A] (f : (Fin n → E) → A)
    (v : Fin n → E) (ρ : Equiv.Perm (Fin n)) :
    ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • f (v ∘ σ ∘ ρ) =
      Equiv.Perm.sign ρ • ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • f (v ∘ σ) := by
  have h := Equiv.sum_comp (Equiv.mulRight ρ)
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • f (v ∘ σ))
  rw [← h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = Equiv.Perm.sign ρ • Equiv.Perm.sign (σ * ρ) • f (v ∘ σ ∘ ρ)
  rw [smul_smul, Equiv.Perm.sign_mul, mul_comm (Equiv.Perm.sign σ), ← mul_assoc,
    Int.units_mul_self, one_mul]

/-- A signed sum over places renamed by an equality of their numbers. -/
private theorem sum_perm_cast {m n : ℕ} (h : m = n) {E A : Type*} [AddCommGroup A]
    (f : (Fin m → E) → A) (v : Fin n → E) :
    ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • f ((v ∘ Fin.cast h) ∘ σ) =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • f (v ∘ σ ∘ Fin.cast h) := by
  subst h
  rfl

/-- Terms that differ by signed permutations of the places have equal signed sums. -/
private theorem sum_perm_cycle {n k : ℕ} {E A : Type*} [AddCommGroup A]
    (G : Fin (k + 1) → (Fin n → E) → A) (ρ : Fin (k + 1) → Equiv.Perm (Fin n))
    (hs : ∀ i, Equiv.Perm.sign (ρ i) = (-1) ^ (i : ℕ)) (hG : ∀ i w, G i w = G 0 (w ∘ ρ i))
    (v : Fin n → E) :
    ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∑ i : Fin (k + 1), (-1 : ℤˣ) ^ (i : ℕ) • G i (v ∘ σ) =
      (k + 1) • ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • G 0 (v ∘ σ) := by
  have h (i : Fin (k + 1)) : ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • (-1 : ℤˣ) ^ (i : ℕ) • G i (v ∘ σ) =
        ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • G 0 (v ∘ σ) := by
    calc _ = (-1 : ℤˣ) ^ (i : ℕ) •
          ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • G 0 (v ∘ σ ∘ ρ i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          exact (congrArg (fun a : A => Equiv.Perm.sign σ • (-1 : ℤˣ) ^ (i : ℕ) • a)
            (hG i (v ∘ σ))).trans (smul_comm _ _ _)
      _ = _ := by
          rw [sum_perm_comp (G 0) v (ρ i), hs, smul_smul, Int.units_mul_self, one_smul]
  have e (σ : Equiv.Perm (Fin n)) :
      Equiv.Perm.sign σ • ∑ i : Fin (k + 1), (-1 : ℤˣ) ^ (i : ℕ) • G i (v ∘ σ) =
        ∑ i : Fin (k + 1), Equiv.Perm.sign σ • (-1 : ℤˣ) ^ (i : ℕ) • G i (v ∘ σ) := by
    rw [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun σ _ => e σ).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Two permutations side by side. -/
private theorem exists_perm_sum {m n : ℕ} (s : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin n)) :
    ∃ ρ : Equiv.Perm (Fin (m + n)),
      Equiv.Perm.sign ρ = Equiv.Perm.sign s * Equiv.Perm.sign t ∧
        (∀ i, ρ (Fin.castAdd n i) = Fin.castAdd n (s i)) ∧
          ∀ j, ρ (Fin.natAdd m j) = Fin.natAdd m (t j) :=
  ⟨finSumFinEquiv.permCongr (Equiv.Perm.sumCongr s t),
    by rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr],
    fun i => by simp [Equiv.permCongr_apply], fun j => by simp [Equiv.permCongr_apply]⟩

end SignedSums

section FlatLeibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type*} [NormedRing A]
  [NormedAlgebra ℝ A] {p q : ℕ}

private theorem units_smul_mul (s : ℤˣ) (x y : A) : s • x * y = s • (x * y) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Units.neg_smul]

private theorem mul_units_smul (s : ℤˣ) (x y : A) : x * s • y = s • (x * y) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Units.neg_smul]

private theorem norm_units_smul (s : ℤˣ) (x : A) : ‖s • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Units.neg_smul]

private theorem sign_cancel (p : ℕ) (c : ℝ) (s : A) :
    (-1 : ℝ) ^ p • c • (-1 : ℤˣ) ^ p • s = c • s := by
  rcases Nat.even_or_odd p with h | h <;>
    simp only [h.neg_one_pow, Units.neg_smul, neg_smul, smul_neg, one_smul, neg_neg]

private theorem factor_smul {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (h : y = n * x) (t : A) :
    y⁻¹ • (n • t) = x⁻¹ • t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv, mul_comm _ (n : ℝ),
    mul_inv_cancel_left₀ hn']

/-- The wedge product as a signed sum. -/
private theorem wedgeAt_sum (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (v : Fin (p + q) → E) :
    wedgeAt a b v = ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ •
      ∑ σ : Equiv.Perm (Fin (p + q)), Equiv.Perm.sign σ •
        (a (fun i => v (σ (Fin.castAdd q i))) * b (fun j => v (σ (Fin.natAdd p j)))) :=
  FurtherNotions.TopologicalWedge.wedgeAt_apply (E := E) a b v

/-- The wedge product is a continuous bilinear map. -/
private theorem exists_bilinear_wedgeAt :
    ∃ B : (E [⋀^Fin p]→L[ℝ] A) →L[ℝ] (E [⋀^Fin q]→L[ℝ] A) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] A),
      ∀ a b, B a b = wedgeAt a b := by
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) => wedgeAt a b) ?_ ?_ ?_ ?_)
    (‖((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹‖ * ((p + q).factorial : ℝ)) ?_, fun a b => rfl⟩
  · intro a a' b
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.add_apply, wedgeAt_sum, add_mul, smul_add,
      Finset.sum_add_distrib]
  · exact fun c a b => FurtherNotions.TopologicalWedge.wedgeAt_smul_left (E := E) c a b
  · intro a b b'
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.add_apply, wedgeAt_sum, mul_add, smul_add,
      Finset.sum_add_distrib]
  · exact fun c a b => FurtherNotions.TopologicalWedge.wedgeAt_smul_right (E := E) c a b
  · intro a b
    change ‖wedgeAt a b‖ ≤ _
    apply ContinuousAlternatingMap.opNorm_le_bound
    · positivity
    · intro v
      rw [wedgeAt_sum, norm_smul]
      have h : ‖∑ σ : Equiv.Perm (Fin (p + q)), Equiv.Perm.sign σ •
          (a (fun i => v (σ (Fin.castAdd q i))) * b (fun j => v (σ (Fin.natAdd p j))))‖ ≤
            ((p + q).factorial : ℝ) * (‖a‖ * ‖b‖ * ∏ i, ‖v i‖) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
          (‖a‖ * ‖b‖ * ∏ i, ‖v i‖) fun σ _ => ?_).trans_eq ?_)
        · have hp : ∏ i, ‖v i‖ = (∏ i, ‖v (σ (Fin.castAdd q i))‖) *
              ∏ j, ‖v (σ (Fin.natAdd p j))‖ :=
            (Equiv.prod_comp σ (fun i => ‖v i‖)).symm.trans (Fin.prod_univ_add _)
          rw [norm_units_smul, hp]
          refine (norm_mul_le _ _).trans ((mul_le_mul (a.le_opNorm _) (b.le_opNorm _)
            (norm_nonneg _) (by positivity)).trans_eq ?_)
          exact mul_mul_mul_comm _ _ _ _
        · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

/-- The derivative of a continuous bilinear map of differentiable maps. -/
private theorem exists_hasFDerivWithinAt_bilinear {F G K : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K]
    [NormedSpace ℝ K] {w : F → G → K} {f : E → F} {g : E → G} {s : Set E}
    (hw : ∃ B : F →L[ℝ] G →L[ℝ] K, ∀ a b, B a b = w a b) {x : E} {f' : E →L[ℝ] F} {g' : E →L[ℝ] G}
    (hf : HasFDerivWithinAt f f' s x) (hg : HasFDerivWithinAt g g' s x) :
    ∃ L₁ L₂ : E →L[ℝ] K, HasFDerivWithinAt (fun y => w (f y) (g y)) (L₁ + L₂) s x ∧
      (∀ v, L₁ v = w (f x) (g' v)) ∧ ∀ v, L₂ v = w (f' v) (g x) := by
  obtain ⟨B, hB⟩ := hw
  exact ⟨_, _, (B.hasFDerivWithinAt_of_bilinear hf hg).congr (fun y _ => (hB _ _).symm)
    (hB _ _).symm, fun v => by simp [hB], fun v => by simp [hB]⟩

private theorem alternatize_apply {k : ℕ} (L : E →L[ℝ] E [⋀^Fin k]→L[ℝ] A)
    (v : Fin (k + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      ∑ i : Fin (k + 1), (-1 : ℤˣ) ^ (i : ℕ) • L (v i) (fun j => v (i.succAbove j)) := by
  refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply L v).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rcases Nat.even_or_odd (i : ℕ) with h | h <;>
    simp only [h.neg_one_pow, Units.neg_smul, neg_smul, one_smul] <;> rfl

private theorem alternatize_signed {k : ℕ} (c : ℝ) (F : E → (Fin k → E) → A)
    {L : E →L[ℝ] E [⋀^Fin k]→L[ℝ] A}
    (hL : ∀ e (w : Fin k → E), L e w =
      c • ∑ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ • F e (fun j => w (τ j)))
    (v : Fin (k + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      c • ∑ σ : Equiv.Perm (Fin (k + 1)),
        Equiv.Perm.sign σ • F (v (σ 0)) (fun j => v (σ j.succ)) := by
  rw [alternatize_apply, sum_perm_fin_succ F v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL]
  exact smul_comm _ _ _

private theorem cycleRange_inv_zero {k : ℕ} (i : Fin (k + 1)) : i.cycleRange⁻¹ 0 = i := by
  change i.cycleRange.symm 0 = i
  rw [Fin.cycleRange_symm_zero]

private theorem cycleRange_inv_succ {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    i.cycleRange⁻¹ j.succ = i.succAbove j := by
  change i.cycleRange.symm j.succ = _
  rw [Fin.cycleRange_symm_succ]

/-- Alternating a product whose first factor is differentiated. -/
private theorem alternatize_wedgeAt_left {g : E →L[ℝ] E [⋀^Fin p]→L[ℝ] A}
    {b : E [⋀^Fin q]→L[ℝ] A} {L : E →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] A}
    (hL : ∀ e, L e = wedgeAt (g e) b) (v : Fin (p + q + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      wedgeAt (ContinuousAlternatingMap.alternatizeUncurryFin g) b
        (v ∘ Fin.cast (Nat.add_right_comm p 1 q)) := by
  refine (alternatize_signed ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹
    (fun e u => g e (fun i => u (Fin.castAdd q i)) * b (fun j => u (Fin.natAdd p j)))
    (fun e w => by rw [hL]; exact wedgeAt_sum _ _ _) v).trans (Eq.symm ?_)
  have hex (i : Fin (p + 1)) := exists_perm_sum i.cycleRange⁻¹ (1 : Equiv.Perm (Fin q))
  choose ρ h1 h2 h3 using hex
  let G : Fin (p + 1) → (Fin (p + 1 + q) → E) → A := fun i w =>
    g (w (Fin.castAdd q i)) (fun j => w (Fin.castAdd q (i.succAbove j))) *
      b (fun j => w (Fin.natAdd (p + 1) j))
  have hsign (i : Fin (p + 1)) : Equiv.Perm.sign (ρ i) = (-1) ^ (i : ℕ) := by
    rw [h1, Equiv.Perm.sign_inv, Fin.sign_cycleRange, Equiv.Perm.sign_one, mul_one]
  have hG (i : Fin (p + 1)) (w : Fin (p + 1 + q) → E) : G i w = G 0 (w ∘ ρ i) := by
    change g (w (Fin.castAdd q i)) (fun j => w (Fin.castAdd q (i.succAbove j))) *
        b (fun j => w (Fin.natAdd (p + 1) j)) =
      g (w (ρ i (Fin.castAdd q 0)))
          (fun j => w (ρ i (Fin.castAdd q ((0 : Fin (p + 1)).succAbove j)))) *
        b (fun j => w (ρ i (Fin.natAdd (p + 1) j)))
    simp only [h2, h3, Fin.zero_succAbove, cycleRange_inv_zero, cycleRange_inv_succ,
      Equiv.Perm.one_apply]
  let u : Fin (p + 1 + q) → E := v ∘ Fin.cast (Nat.add_right_comm p 1 q)
  have hs : ∑ σ : Equiv.Perm (Fin (p + 1 + q)), Equiv.Perm.sign σ •
      (ContinuousAlternatingMap.alternatizeUncurryFin g (fun i => u (σ (Fin.castAdd q i))) *
        b (fun j => u (σ (Fin.natAdd (p + 1) j)))) =
      (p + 1) • ∑ σ : Equiv.Perm (Fin (p + 1 + q)), Equiv.Perm.sign σ • G 0 (u ∘ σ) := by
    refine Eq.trans ?_ (sum_perm_cycle G ρ hsign hG u)
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine congrArg (fun s : A => Equiv.Perm.sign σ • s) ?_
    rw [alternatize_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => units_smul_mul _ _ _
  have hc : ((p + 1).factorial : ℝ) * (q.factorial : ℝ) =
      ((p + 1 : ℕ) : ℝ) * ((p.factorial : ℝ) * (q.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  refine (wedgeAt_sum _ _ _).trans (((congrArg (fun s : A =>
    (((p + 1).factorial : ℝ) * (q.factorial : ℝ))⁻¹ • s) hs).trans
      (factor_smul (Nat.succ_ne_zero p) hc _)).trans ?_)
  refine congrArg (fun s : A => ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ • s)
    ((sum_perm_cast (Nat.add_right_comm p 1 q) (G 0) v).trans ?_)
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine congrArg (fun s : A => Equiv.Perm.sign σ • s) ?_
  have e0 : Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q (0 : Fin (p + 1))) = 0 :=
    Fin.ext (by first | rfl | simp)
  have e1 (j : Fin p) : Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q j.succ) =
      (Fin.castAdd q j).succ := Fin.ext rfl
  have e2 (j : Fin q) : Fin.cast (Nat.add_right_comm p 1 q) (Fin.natAdd (p + 1) j) =
      (Fin.natAdd p j).succ := Fin.ext (Nat.add_right_comm p 1 j)
  change g (v (σ (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q (0 : Fin (p + 1))))))
        (fun j => v (σ (Fin.cast (Nat.add_right_comm p 1 q)
          (Fin.castAdd q ((0 : Fin (p + 1)).succAbove j))))) *
      b (fun j => v (σ (Fin.cast (Nat.add_right_comm p 1 q) (Fin.natAdd (p + 1) j)))) =
    g (v (σ 0)) (fun j => v (σ (Fin.castAdd q j).succ)) *
      b (fun j => v (σ (Fin.natAdd p j).succ))
  simp only [Fin.zero_succAbove, e0, e1, e2]

/-- Alternating a product whose second factor is differentiated. -/
private theorem alternatize_wedgeAt_right {a : E [⋀^Fin p]→L[ℝ] A}
    {g : E →L[ℝ] E [⋀^Fin q]→L[ℝ] A} {L : E →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] A}
    (hL : ∀ e, L e = wedgeAt a (g e)) (v : Fin (p + q + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      (-1 : ℝ) ^ p • wedgeAt a (ContinuousAlternatingMap.alternatizeUncurryFin g) v := by
  refine (alternatize_signed ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹
    (fun e u => a (fun i => u (Fin.castAdd q i)) * g e (fun j => u (Fin.natAdd p j)))
    (fun e w => by rw [hL]; exact wedgeAt_sum _ _ _) v).trans (Eq.symm ?_)
  have hex (i : Fin (q + 1)) := exists_perm_sum (1 : Equiv.Perm (Fin p)) i.cycleRange⁻¹
  choose ρ h1 h2 h3 using hex
  let G : Fin (q + 1) → (Fin (p + (q + 1)) → E) → A := fun i w =>
    a (fun j => w (Fin.castAdd (q + 1) j)) *
      g (w (Fin.natAdd p i)) (fun j => w (Fin.natAdd p (i.succAbove j)))
  have hsign (i : Fin (q + 1)) : Equiv.Perm.sign (ρ i) = (-1) ^ (i : ℕ) := by
    rw [h1, Equiv.Perm.sign_inv, Fin.sign_cycleRange, Equiv.Perm.sign_one, one_mul]
  have hG (i : Fin (q + 1)) (w : Fin (p + (q + 1)) → E) : G i w = G 0 (w ∘ ρ i) := by
    change a (fun j => w (Fin.castAdd (q + 1) j)) *
        g (w (Fin.natAdd p i)) (fun j => w (Fin.natAdd p (i.succAbove j))) =
      a (fun j => w (ρ i (Fin.castAdd (q + 1) j))) *
        g (w (ρ i (Fin.natAdd p 0)))
          (fun j => w (ρ i (Fin.natAdd p ((0 : Fin (q + 1)).succAbove j))))
    simp only [h2, h3, Fin.zero_succAbove, cycleRange_inv_zero, cycleRange_inv_succ,
      Equiv.Perm.one_apply]
  let u : Fin (p + (q + 1)) → E := v
  have hs : ∑ σ : Equiv.Perm (Fin (p + (q + 1))), Equiv.Perm.sign σ •
      (a (fun i => u (σ (Fin.castAdd (q + 1) i))) *
        ContinuousAlternatingMap.alternatizeUncurryFin g (fun j => u (σ (Fin.natAdd p j)))) =
      (q + 1) • ∑ σ : Equiv.Perm (Fin (p + (q + 1))), Equiv.Perm.sign σ • G 0 (u ∘ σ) := by
    refine Eq.trans ?_ (sum_perm_cycle G ρ hsign hG u)
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine congrArg (fun s : A => Equiv.Perm.sign σ • s) ?_
    rw [alternatize_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_units_smul _ _ _
  have hc : (p.factorial : ℝ) * ((q + 1).factorial : ℝ) =
      ((q + 1 : ℕ) : ℝ) * ((p.factorial : ℝ) * (q.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm]
  let K : (Fin (p + q + 1) → E) → A := fun w =>
    a (fun i => w (Fin.castAdd q i).succ) * g (w 0) (fun j => w (Fin.natAdd p j).succ)
  obtain ⟨P, hP⟩ : ∃ P : Fin (p + q + 1), (P : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
  have m0 : P.cycleRange⁻¹ 0 = (Fin.natAdd p (0 : Fin (q + 1)) : Fin (p + (q + 1))) :=
    (cycleRange_inv_zero P).trans (Fin.ext hP)
  have m1 (i : Fin p) : P.cycleRange⁻¹ (Fin.castAdd q i).succ =
      (Fin.castAdd (q + 1) i : Fin (p + (q + 1))) :=
    (cycleRange_inv_succ P _).trans (Fin.succAbove_of_castSucc_lt P _ (by
      rw [Fin.lt_def, hP]
      exact i.isLt))
  have m2 (j : Fin q) : P.cycleRange⁻¹ (Fin.natAdd p j).succ =
      (Fin.natAdd p ((0 : Fin (q + 1)).succAbove j) : Fin (p + (q + 1))) := by
    have hz : (0 : Fin (q + 1)).succAbove j = j.succ := by rw [Fin.zero_succAbove]
    exact ((cycleRange_inv_succ P _).trans (Fin.succAbove_of_le_castSucc P _ (by
      rw [Fin.le_def, hP]
      exact Nat.le_add_right p j))).trans (congrArg (Fin.natAdd p) hz).symm
  have hmove : ∑ σ : Equiv.Perm (Fin (p + q + 1)), Equiv.Perm.sign σ • G 0 (v ∘ σ) =
      (-1 : ℤˣ) ^ p • ∑ σ : Equiv.Perm (Fin (p + q + 1)), Equiv.Perm.sign σ • K (v ∘ σ) := by
    have hk := sum_perm_comp K v P.cycleRange⁻¹
    rw [Equiv.Perm.sign_inv, Fin.sign_cycleRange, hP] at hk
    refine Eq.trans ?_ hk
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine congrArg (fun s : A => Equiv.Perm.sign σ • s) ?_
    exact congrArg₂ (fun s t : A => s * t)
      (congrArg a (funext fun i => congrArg (fun m => v (σ m)) (m1 i).symm))
      (congrArg₂ (fun (e : E) (w : Fin q → E) => g e w)
        (congrArg (fun m => v (σ m)) m0.symm)
        (funext fun j => congrArg (fun m => v (σ m)) (m2 j).symm))
  have hw : wedgeAt a (ContinuousAlternatingMap.alternatizeUncurryFin g) v =
      ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ • (-1 : ℤˣ) ^ p •
        ∑ σ : Equiv.Perm (Fin (p + q + 1)), Equiv.Perm.sign σ • K (v ∘ σ) :=
    (wedgeAt_sum a (ContinuousAlternatingMap.alternatizeUncurryFin g) u).trans
      (((congrArg (fun s : A => ((p.factorial : ℝ) * ((q + 1).factorial : ℝ))⁻¹ • s) hs).trans
        (factor_smul (Nat.succ_ne_zero q) hc _)).trans
          (congrArg (fun s : A => ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ • s) hmove))
  exact (congrArg (fun s : A => (-1 : ℝ) ^ p • s) hw).trans (sign_cancel p _ _)

end FlatLeibniz

section Calculus

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {p q : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A form read in the chart at a point. -/
private def chartForm [IsManifold J ∞ X] (x : X)
    (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A) (y : E) : E [⋀^Fin p]→L[ℝ] A :=
  let a : E [⋀^Fin p]→L[ℝ] A := α ((extChartAt J x).symm y)
  a.compContinuousLinearMap
    (tangentCoordChange J x ((extChartAt J x).symm y) ((extChartAt J x).symm y))

private theorem chartForm_wedgeForms [IsManifold J ∞ X] (x : X)
    (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) (y : E) :
    chartForm x (wedgeForms α β) y = wedgeAt (chartForm x α y) (chartForm x β y) :=
  ContinuousAlternatingMap.ext fun v =>
    (wedgeAt_sum (E := E) (α ((extChartAt J x).symm y)) (β ((extChartAt J x).symm y))
      (fun i => tangentCoordChange J x ((extChartAt J x).symm y) ((extChartAt J x).symm y)
        (v i))).trans (wedgeAt_sum (chartForm x α y) (chartForm x β y) v).symm

private theorem chartForm_self [IsManifold J ∞ X] (x : X)
    (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A) :
    chartForm x α (extChartAt J x x) = α x := by
  have h : ∀ y, y = x → ∀ w : Fin p → E,
      α y (fun l => tangentCoordChange J x y y (w l)) = α x w := by
    intro y hy w
    subst hy
    exact congrArg (α _) (funext fun l => tangentCoordChange_self (mem_extChartAt_source _))
  exact ContinuousAlternatingMap.ext fun (w : Fin p → E) => h _ (extChartAt_to_inv x) w

private theorem differentiableWithinAt_chartForm [IsManifold J ∞ X]
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A} (hα : IsSmoothForm J α) (x : X) :
    DifferentiableWithinAt ℝ (chartForm x α) (Set.range J) (extChartAt J x x) := by
  have h : ContDiffOn ℝ ∞ (chartForm x α) (extChartAt J x).target := hα x
  exact (h.differentiableOn (by first | simp | exact mod_cast le_top) _
    (mem_extChartAt_target x)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)

/-- The Leibniz rule `d (α ∧ β) = dα ∧ β + (-1) ^ p • α ∧ dβ`. -/
private theorem extDeriv_wedgeForms_apply [IsManifold J ∞ X]
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A}
    {β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A} (hα : IsSmoothForm J α)
    (hβ : IsSmoothForm J β) (x : X) (v : Fin (p + q + 1) → TangentSpace J x) :
    extDeriv J (wedgeForms α β) x v =
      wedgeForms (extDeriv J α) β x (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℝ) ^ p • wedgeForms α (extDeriv J β) x v := by
  set z := extChartAt J x x
  set a : E → E [⋀^Fin p]→L[ℝ] A := chartForm x α
  set b : E → E [⋀^Fin q]→L[ℝ] A := chartForm x β
  have hfun : chartForm x (wedgeForms α β) = fun y => wedgeAt (a y) (b y) :=
    funext fun y => chartForm_wedgeForms x α β y
  have hda : DifferentiableWithinAt ℝ a (Set.range J) z := differentiableWithinAt_chartForm hα x
  have hdb : DifferentiableWithinAt ℝ b (Set.range J) z := differentiableWithinAt_chartForm hβ x
  obtain ⟨L₁, L₂, hL, h₁, h₂⟩ := exists_hasFDerivWithinAt_bilinear exists_bilinear_wedgeAt
    hda.hasFDerivWithinAt hdb.hasFDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (Set.range J) z := J.uniqueDiffOn _ (Set.mem_range_self _)
  have ea : a z = α x := chartForm_self x α
  have eb : b z = β x := chartForm_self x β
  have key : ∀ w : Fin (p + q + 1) → E,
      _root_.extDerivWithin (fun y => wedgeAt (a y) (b y)) (Set.range J) z w =
        wedgeAt (_root_.extDerivWithin a (Set.range J) z) (b z)
            (w ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
          (-1 : ℝ) ^ p • wedgeAt (a z) (_root_.extDerivWithin b (Set.range J) z) w := by
    intro w
    rw [_root_.extDerivWithin, hL.fderivWithin hu,
      ContinuousAlternatingMap.alternatizeUncurryFin_add, ContinuousAlternatingMap.add_apply,
      add_comm]
    exact congrArg₂ (· + ·) (alternatize_wedgeAt_left h₂ w) (alternatize_wedgeAt_right h₁ w)
  rw [← hfun, ea, eb] at key
  exact key v

/-- `d (α ∧ β) = dα ∧ β + (-1)^p α ∧ dβ` on every smooth manifold, with or without boundary. -/
theorem wedgeForms_leibniz [IsManifold J ∞ X] {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A}
    {β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A} (hα : IsSmoothForm J α)
    (hβ : IsSmoothForm J β) (x : X) (v : Fin (p + q + 1) → TangentSpace J x) :
    extDeriv J (wedgeForms α β) x v =
      wedgeForms (extDeriv J α) β x (v ∘ Fin.cast (Nat.add_right_comm p 1 q)) +
        (-1 : ℝ) ^ p • wedgeForms α (extDeriv J β) x v :=
  extDeriv_wedgeForms_apply hα hβ x v

/-- Pulling forms back along a map preserves the wedge product. -/
theorem wedgeForms_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H' Y] (f : X → Y) (α : (y : Y) → TangentSpace J' y [⋀^Fin p]→L[ℝ] A)
    (β : (y : Y) → TangentSpace J' y [⋀^Fin q]→L[ℝ] A) :
    pullback J J' f (wedgeForms α β) = wedgeForms (pullback J J' f α) (pullback J J' f β) :=
  funext fun x => ContinuousAlternatingMap.ext fun (v : Fin (p + q) → E) =>
    (wedgeAt_sum (E := E') (α (f x)) (β (f x)) (fun i => mfderiv J J' f x (v i))).trans
      (wedgeAt_sum (E := E) (pullback J J' f α x) (pullback J J' f β x) v).symm

end Calculus

section Quaternion

open FurtherNotions

open scoped Quaternion

/-- The components of the wedge product of two forms with values in the imaginary quaternions: the
real part is minus the sum of the products of equal components, and the imaginary part is that of
the cross product. -/
theorem wedgeForms_quaternion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (θ : Fin 3 → E [⋀^Fin p]→L[ℝ] ℝ) (η : Fin 3 → E [⋀^Fin q]→L[ℝ] ℝ)
    {a : E [⋀^Fin p]→L[ℝ] ℍ} {b : E [⋀^Fin q]→L[ℝ] ℍ} (ha : ∀ v, a v = ⟨0, θ 0 v, θ 1 v, θ 2 v⟩)
    (hb : ∀ v, b v = ⟨0, η 0 v, η 1 v, η 2 v⟩) (v : Fin (p + q) → E) :
    wedgeAt a b v = ⟨-∑ i, wedgeAt (θ i) (η i) v,
      wedgeAt (θ 1) (η 2) v - wedgeAt (θ 2) (η 1) v, wedgeAt (θ 2) (η 0) v - wedgeAt (θ 0) (η 2) v,
      wedgeAt (θ 0) (η 1) v - wedgeAt (θ 1) (η 0) v⟩ := by
  have key (L : ℍ →ₗ[ℝ] ℝ) : L (wedgeAt a b v) = ((p.factorial : ℝ) * q.factorial)⁻¹ •
      TopologicalWedge.signedSum (fun u => L (a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p))) v := by
    rw [TopologicalWedge.wedgeAt_apply, map_smul, TopologicalWedge.signedSum, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun σ _ => by
      rw [Units.smul_def, Units.smul_def, map_zsmul])
  have h0 := key (QuaternionAlgebra.reₗ _ _ _)
  have h1 := key (QuaternionAlgebra.imIₗ _ _ _)
  have h2 := key (QuaternionAlgebra.imJₗ _ _ _)
  have h3 := key (QuaternionAlgebra.imKₗ _ _ _)
  simp only [ha, hb] at h0 h1 h2 h3
  refine Quaternion.ext _ _ (h0.trans ?_) (h1.trans ?_) (h2.trans ?_) (h3.trans ?_)
  all_goals
    simp only [TopologicalWedge.wedgeAt_apply, TopologicalWedge.signedSum, Fin.sum_univ_three,
      ← smul_add, ← smul_sub, ← smul_neg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  · exact (Quaternion.re_mul _ _).trans (by ring)
  · exact (Quaternion.imI_mul _ _).trans (by ring)
  · exact (Quaternion.imJ_mul _ _).trans (by ring)
  · exact (Quaternion.imK_mul _ _).trans (by ring)

/-- A linear map of the values commutes with the Hodge star. -/
theorem map_hodgeStar {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {n k l : ℕ} [Fact (Module.finrank ℝ W = n)]
    (o : _root_.Orientation ℝ W (Fin n)) {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (L : V →ₗ[ℝ] V') {α : W [⋀^Fin k]→L[ℝ] V}
    {β : W [⋀^Fin k]→L[ℝ] V'} (h : ∀ v, L (α v) = β v) (v : Fin l → W) :
    L (o.hodgeStar l α v) = o.hodgeStar l β v := by
  simp only [Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · simp [h]
  · simp

/-- The Hodge identity `a ∧ ⋆a = -⟨a, a⟩ vol` for a form `a` of any degree with values in the
imaginary quaternions, the Lie algebra of `SU(2)`; the inner product of forms is the sum over the
three components. -/
theorem wedgeForms_hodgeStar_self {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {n k l : ℕ} [Fact (Module.finrank ℝ W = n)]
    (o : _root_.Orientation ℝ W (Fin n)) (h : k + l = n) (θ : Fin 3 → W [⋀^Fin k]→L[ℝ] ℝ)
    {a : W [⋀^Fin k]→L[ℝ] ℍ} (ha : ∀ v, a v = ⟨0, θ 0 v, θ 1 v, θ 2 v⟩) (x : W)
    (v : Fin (k + l) → W) :
    wedgeForms (X := W) (J := 𝓘(ℝ, W)) (fun _ => a) (fun _ => o.hodgeStar l a) x v =
      ((-(∑ i, Checks.HodgeStar.formInner (θ i) (θ i)) * o.volumeFormL h v : ℝ) : ℍ) := by
  have key (L : ℍ →ₗ[ℝ] ℝ) (β : W [⋀^Fin k]→L[ℝ] ℝ) (h : ∀ v, L (a v) = β v) (v : Fin l → W) :
      L (o.hodgeStar l a v) = o.hodgeStar l β v := map_hodgeStar o L h v
  have hb (v : Fin l → W) : o.hodgeStar l a v =
      ⟨0, o.hodgeStar l (θ 0) v, o.hodgeStar l (θ 1) v, o.hodgeStar l (θ 2) v⟩ :=
    Quaternion.ext _ _
      ((key (QuaternionAlgebra.reₗ _ _ _) 0 (fun v => congrArg _ (ha v)) v).trans (by simp))
      (key (QuaternionAlgebra.imIₗ _ _ _) (θ 0) (fun v => congrArg _ (ha v)) v)
      (key (QuaternionAlgebra.imJₗ _ _ _) (θ 1) (fun v => congrArg _ (ha v)) v)
      (key (QuaternionAlgebra.imKₗ _ _ _) (θ 2) (fun v => congrArg _ (ha v)) v)
  have hs (i j : Fin 3) : wedgeAt (θ i) (o.hodgeStar l (θ j)) v =
      Checks.HodgeStar.formInner (θ i) (θ j) * o.volumeFormL h v :=
    DFunLike.congr_fun (Checks.HodgeStar.wedge_hodgeStar o h (θ i) (θ j)) v
  have hc (i j : Fin 3) : Checks.HodgeStar.formInner (θ i) (θ j) =
      Checks.HodgeStar.formInner (θ j) (θ i) := by
    simp only [Checks.HodgeStar.formInner, mul_comm]
  refine (wedgeForms_quaternion θ (fun i => o.hodgeStar l (θ i)) ha hb v).trans ?_
  simp only [hs, hc 2 1, hc 2 0, hc 1 0, sub_self, ← Finset.sum_mul, neg_mul]
  rfl

end Quaternion

/-- The value of the wedge product of two one-forms on a real vector space with values in a
topological algebra: the value of the first factor stands on the left. -/
theorem wedgeForms_one_one {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    [IsTopologicalRing A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E →L[ℝ] A)
    (x u v : E) :
    wedgeForms (X := E) (J := 𝓘(ℝ, E))
      (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ E A (0 : Fin 1) a)
      (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ E A (0 : Fin 1) b) x ![u, v] =
      a u * b v - a v * b u := by
  change wedgeAt (E := E) (ContinuousAlternatingMap.ofSubsingleton ℝ E A (0 : Fin 1) a)
    (ContinuousAlternatingMap.ofSubsingleton ℝ E A (0 : Fin 1) b) ![u, v] = _
  simp only [wedgeAt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp [finSumFinEquiv, sub_eq_add_neg]

/-- On the plane, with values in the continuous functions of a real variable `t`, a Fréchet algebra
without a norm: the value of `dx ∧ t dy` on the coordinate vectors is the function `t`. -/
theorem wedgeForms_continuousMap (x : ℝ × ℝ) :
    wedgeForms (X := ℝ × ℝ) (J := 𝓘(ℝ, ℝ × ℝ))
      (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) C(ℝ, ℝ) (0 : Fin 1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight 1))
      (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) C(ℝ, ℝ) (0 : Fin 1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousMap.id ℝ))) x
      ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = ContinuousMap.id ℝ := by
  rw [wedgeForms_one_one]
  simp

/-- With values in `End ℂ²`, some one-form has a nonzero wedge square: the product of the values
is that of the algebra, in the order of the factors. -/
theorem exists_wedge_square_ne_zero :
    ∃ θ : ℂ × ℂ →L[ℝ] ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      wedgeForms (X := ℂ × ℂ) (J := 𝓘(ℝ, ℂ × ℂ))
        (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) _ (0 : Fin 1) θ)
        (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) _ (0 : Fin 1) θ) 0
        ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] ≠ 0 := by
  let P : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let Q : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  refine ⟨((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight P +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight Q).restrictScalars ℝ, ?_⟩
  rw [wedgeForms_one_one]
  intro h
  have h1 := DFunLike.congr_fun h ((1 : ℂ), (0 : ℂ))
  simp [P, Q] at h1

/-- On real three-space, of odd dimension, the first two coordinate one-forms wedge to a two-form
of value `1` on the first two coordinate vectors and `-1` on them in the other order. -/
theorem wedgeForms_real_three :
    let σ := wedgeForms (X := Fin 3 → ℝ) (J := 𝓘(ℝ, Fin 3 → ℝ))
      (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj 0))
      (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj 1)) 0
    σ ![Pi.single 0 1, Pi.single 1 1] = 1 ∧ σ ![Pi.single 1 1, Pi.single 0 1] = -1 := by
  constructor <;> rw [wedgeForms_one_one] <;> simp

/-- The wedge product of two functions is the product. -/
theorem wedgeForms_fn_fn (f g : ℂ → ℂ) (z : ℂ) :
    wedgeForms (X := ℂ) (J := 𝓘(ℝ, ℂ))
      (fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (f w))
      (fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (g w)) z (fun i => i.elim0) =
      f z * g z := by
  change wedgeAt (E := ℂ) (ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (f z))
    (ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (g z)) (fun i => i.elim0) = _
  simp [wedgeAt, ContinuousMultilinearMap.alternatization_apply_apply]

/-- On the circle, a real manifold with no complex model, two real functions multiply as forms of
degree zero. -/
theorem wedgeForms_circle (f g : Circle → ℝ) (z : Circle) :
    wedgeForms (J := 𝓡 1)
      (fun w => (show TangentSpace (𝓡 1) w [⋀^Fin 0]→L[ℝ] ℝ from
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0) (f w)))
      (fun w => (show TangentSpace (𝓡 1) w [⋀^Fin 0]→L[ℝ] ℝ from
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0) (g w)))
      z (fun i => i.elim0) = f z * g z := by
  change wedgeAt (E := EuclideanSpace ℝ (Fin 1))
    (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0) (f z))
    (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0) (g z))
    (fun i => i.elim0) = _
  simp [wedgeAt, ContinuousMultilinearMap.alternatization_apply_apply]

/-- A function on `ℂ` as a form of degree zero. -/
def fn (f : ℂ → ℂ) : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 0]→L[ℝ] ℂ := fun z =>
  show ℂ [⋀^Fin 0]→L[ℝ] ℂ from ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (f z)

/-- The wedge product of a two-form and a function is their product. -/
theorem wedgeForms_twoForm_fn (a : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (g : ℂ → ℂ) (z u v : ℂ) :
    wedgeForms (fun _ : ℂ => (show TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 2]→L[ℝ] ℂ from a)) (fn g) z
      ![u, v] = a ![u, v] * g z := by
  change wedgeAt (E := ℂ) a (ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (g z))
    ![u, v] = _
  simp only [wedgeAt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (2 + 0)))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  have hswap : a (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = -a ![u, v] :=
    a.toAlternatingMap.map_swap ![u, v] (i := 0) (j := 1) (by decide)
  simp [finSumFinEquiv, Function.comp_def]
  change (2 : ℂ)⁻¹ * (a ![u, v] * g z) +
    -((2 : ℂ)⁻¹ * (a (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) * g z)) = _
  rw [hswap]
  ring

/-- The `∂̄` of a function is `(df (v) + i df (i v)) / 2`. -/
theorem dolbeault_fn (f : ℂ → ℂ) (z v : ℂ) :
    dolbeault (fn f) z (fun _ => v) = (fderiv ℝ f z v + I * fderiv ℝ f z (I * v)) / 2 := by
  have hrot : rotateForm (-I) (fn f) = fn f := funext fun x =>
    ContinuousAlternatingMap.ext fun w => congrArg _ (funext fun i => i.elim0)
  change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, ℂ) (fn f) z (fun _ => v) +
    I * extDeriv 𝓘(ℝ, ℂ) (rotateForm (-I) (fn f)) z (fun _ => I * v)) = _
  rw [hrot, show extDeriv 𝓘(ℝ, ℂ) (fn f) = _root_.extDeriv (fun z : ℂ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (f z)) from extDeriv_self _,
    _root_.extDeriv_constOfIsEmpty]
  change (2 : ℂ)⁻¹ * (fderiv ℝ f z v + I * fderiv ℝ f z (I * v)) = _
  ring

/-- The holomorphic function `z` is killed by `∂̄`. -/
theorem dolbeault_id (z v : ℂ) : dolbeault (fn id) z (fun _ => v) = 0 := by
  rw [dolbeault_fn, fderiv_id]
  simp [← mul_assoc]

/-- The `∂̄` of `z̄` is `dz̄`. -/
theorem dolbeault_conj (z v : ℂ) : dolbeault (fn conj) z (fun _ => v) = conj v := by
  rw [dolbeault_fn, show (conj : ℂ → ℂ) = ⇑Complex.conjCLE.toContinuousLinearMap from rfl,
    ContinuousLinearMap.fderiv]
  simp [← mul_assoc]

/-- A smooth function on `ℂ` is a smooth form of type `(0, 0)`. -/
theorem fn_mem {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : fn f ∈ antilinearForms ℂ ℂ 0 := by
  refine ⟨(isSmoothForm_self_iff (E := ℂ) (V := ℂ) _).2 ?_, fun x v j => j.elim0⟩
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).contDiff.comp hf

/-- The constant `1` has a class, which is not zero, in `H^{0,0}(ℂ)`. -/
theorem exists_class_one :
    ∃ c, IsClassOf (fn fun _ => 1) c ∧ c ≠ 0 := by
  have h0 : dolbeault (fn fun _ => (1 : ℂ)) = 0 := by
    funext z
    ext v
    rw [show v = fun _ => v 0 from funext fun i =>
      congrArg v (Subsingleton.elim (α := Fin 1) i 0)]
    refine (dolbeault_fn _ z (v 0)).trans ?_
    simp
    rfl
  refine ⟨_, ⟨fn_mem contDiff_const, h0, rfl⟩, fun hc => ?_⟩
  have := congrFun (isClassOf_zero_degree_zero _ ⟨fn_mem contDiff_const, h0, hc⟩) 0
  have h1 : (1 : ℂ) = 0 := DFunLike.congr_fun this fun i => i.elim0
  exact one_ne_zero h1

/-- A form of degree zero on `ℂ` with the class of `fn f` is `fn f`. -/
theorem eq_of_isClassOf {η θ : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 0]→L[ℝ] ℂ}
    {c : DolbeaultCohomology ℂ ℂ 0} (hη : IsClassOf η c) (hθ : IsClassOf θ c) : η = θ :=
  sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((hη.eq_iff hθ).1 rfl))

/-- The product of the class of `1` with itself is the class of `1`, and is nothing else. -/
theorem isWedgeProduct_one {c : DolbeaultCohomology ℂ ℂ 0} (hc : IsClassOf (fn fun _ => 1) c) :
    IsWedgeProduct c c (c : DolbeaultCohomology ℂ ℂ 0) ∧
      ∀ d : DolbeaultCohomology ℂ ℂ 0, IsWedgeProduct c c d → d = c :=
  have h : IsWedgeProduct c c c := DolbeaultCohomology.isWedgeProduct_one hc c
  ⟨h, fun _ hd => hd.unique h⟩

/-- A product lies in the sum of the degrees: in degree one two functions have none. -/
theorem not_isWedgeProduct_degree (a b : DolbeaultCohomology ℂ ℂ 0)
    (c : DolbeaultCohomology ℂ ℂ 1) : ¬ IsWedgeProduct a b c :=
  fun ⟨h, _⟩ => absurd h (by decide)

/-- The function `z̄` has no class: it is not closed. -/
theorem not_isClassOf_conj (c : DolbeaultCohomology ℂ ℂ 0) : ¬ IsClassOf (fn conj) c := by
  rintro ⟨h, h', -⟩
  have h1 : conj (1 : ℂ) = 0 := (dolbeault_conj 0 1).symm.trans
    (DFunLike.congr_fun (congrFun (show dolbeault (fn conj) = 0 from h') 0) fun _ => (1 : ℂ))
  simp at h1

/-- The form `dz̄` on `ℂ`. -/
def dzbar : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℂ := fun _ =>
  show ℂ [⋀^Fin 1]→L[ℝ] ℂ from ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    Complex.conjCLE.toContinuousLinearMap

/-- The form `dz̄ = ∂̄z̄` has the class zero in `H^{0,1}(ℂ)`, and is not zero. -/
theorem isClassOf_dzbar : IsClassOf dzbar 0 ∧ dzbar ≠ 0 := by
  have he : dolbeault (fn conj) = dzbar := by
    funext z
    ext v
    rw [show v = fun _ => v 0 from funext fun i =>
      congrArg v (Subsingleton.elim (α := Fin 1) i 0)]
    exact dolbeault_conj z (v 0)
  have hm := fn_mem Complex.conjCLE.contDiff
  refine ⟨(isClassOf_zero_iff dzbar).2 ⟨?_, ?_, ?_, fn conj, hm.1, hm.2, he⟩, fun h => ?_⟩
  · exact (isSmoothForm_self_iff (E := ℂ) (V := ℂ) _).2 contDiff_const
  · exact fun z => he ▸ isAntilinearForm_dolbeault hm.1 hm.2 z
  · exact he ▸ dolbeault_dolbeault hm.1 hm.2
  · have h1 : conj (1 : ℂ) = 0 := DFunLike.congr_fun (congrFun h 0) fun _ => (1 : ℂ)
    simp at h1

/-- The one-form `c A` on `ℂ²`, for real linear forms `c` and `A`. -/
def coordForm (c A : ℂ × ℂ →L[ℝ] ℂ) : ℂ × ℂ →L[ℝ] (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  c.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℂ (0 : Fin 1) A)

/-- The value of `∂̄ (c A)` at a pair of vectors, for `A` of any type. -/
theorem dolbeault_coordForm (c A : ℂ × ℂ →L[ℝ] ℂ) (z u v : ℂ × ℂ) :
    dolbeault (E := ℂ × ℂ) (X := ℂ × ℂ) (fun z => coordForm c A z) z ![u, v] =
      ((c u + I * c (I • u)) * A v - (c v + I * c (I • v)) * A u) / 2 := by
  have hd : ∀ (L : ℂ × ℂ →L[ℝ] (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (a b : ℂ × ℂ),
      extDeriv 𝓘(ℝ, ℂ × ℂ) (M := ℂ × ℂ) (fun z => L z) z ![a, b] =
        L a (fun _ => b) - L b (fun _ => a) := fun L a b => by
    rw [show extDeriv 𝓘(ℝ, ℂ × ℂ) (M := ℂ × ℂ) (fun z => L z) =
      _root_.extDeriv (fun z => L z) from extDeriv_self _]
    simp only [_root_.extDeriv, ContinuousLinearMap.fderiv]
    refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply L ![a, b]).trans ?_
    rw [Fin.sum_univ_two]
    simp [sub_eq_add_neg]
    rw [show (fun _ : Fin 1 => b) = ![b] from funext fun i => by fin_cases i; rfl,
      show (fun _ : Fin 1 => a) = ![a] from funext fun i => by fin_cases i; rfl]
    exact congrArg (fun w => L a ![b] + -L b w) (funext fun i => by fin_cases i; rfl)
  let R : ℂ × ℂ →L[ℝ] ℂ :=
    A.comp (((-I) • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ)
  have hrot : rotateForm (-I) (X := ℂ × ℂ) (E := ℂ × ℂ) (fun z => coordForm c A z) =
      fun z => coordForm c R z := funext fun w => ContinuousAlternatingMap.ext fun v => rfl
  change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, ℂ × ℂ) (M := ℂ × ℂ) (fun z => coordForm c A z) z ![u, v] +
    I * extDeriv 𝓘(ℝ, ℂ × ℂ) (M := ℂ × ℂ) (rotateForm (-I) fun z => coordForm c A z) z
      (fun l => I • ![u, v] l)) = _
  rw [hrot, show (fun l => I • (![u, v] : Fin 2 → ℂ × ℂ) l) = ![I • u, I • v] from
    funext fun l => by fin_cases l <;> rfl]
  refine (congrArg₂ (fun p q : ℂ => (2 : ℂ)⁻¹ * (p + I * q)) (hd (coordForm c A) u v)
    (hd (coordForm c R) (I • u) (I • v))).trans ?_
  simp [coordForm, R, smul_smul]
  ring

/-- `∂̄ (z̄₁ A) = dz̄₁ ∧ A` and `∂̄ (z₁ A) = 0` for every constant one-form `A`. -/
theorem dolbeault_coordForm_values (A : ℂ × ℂ →L[ℝ] ℂ) (z u v : ℂ × ℂ) :
    dolbeault (E := ℂ × ℂ) (X := ℂ × ℂ) (fun z => coordForm
        (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) A z) z
        ![u, v] = conj u.1 * A v - conj v.1 * A u ∧
    dolbeault (E := ℂ × ℂ) (X := ℂ × ℂ)
      (fun z => coordForm (ContinuousLinearMap.fst ℝ ℂ ℂ) A z) z ![u, v] = 0 := by
  constructor
  · rw [dolbeault_coordForm]
    simp [← mul_assoc]
    ring
  · rw [dolbeault_coordForm]
    simp [← mul_assoc]

/-- `∂̄ (z̄₁ dz₂) = dz̄₁ ∧ dz₂`, a nonzero form of type `(1, 1)`. -/
theorem dolbeault_mixed (z : ℂ × ℂ) :
    dolbeault (E := ℂ × ℂ) (X := ℂ × ℂ) (fun z => coordForm
        (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
        (ContinuousLinearMap.snd ℝ ℂ ℂ) z) z ![(I, (0 : ℂ)), ((0 : ℂ), I)] = 1 := by
  rw [(dolbeault_coordForm_values _ z _ _).1]
  simp

/-- On `ℂ` there are no forms of type `(0, q)` with `q ≥ 2`. -/
theorem antilinear_eq_zero {q : ℕ} (η : ℂ [⋀^Fin (q + 2)]→L[ℝ] ℂ) (hη : IsAntilinearForm η) :
    η = 0 :=
  hη.eq_zero_of_finrank_lt (by rw [Module.finrank_self]; omega)

/-- On the torus `ℂ / (ℤ + iℤ)` the class of `dz̄` is not zero, and neither is its product with
the class of `1`. -/
theorem exists_class_dzbar_torus :
    ∃ c : DolbeaultCohomology ℂ SquareTorus 1,
      IsClassOf SquareTorus.dzbar c ∧ c ≠ 0 ∧
        ∀ e : DolbeaultCohomology ℂ SquareTorus 0,
          IsClassOf (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) 1) e →
            ∀ d : DolbeaultCohomology ℂ SquareTorus 1, IsWedgeProduct e c d → d ≠ 0 := by
  have hclosed : dolbeault SquareTorus.dzbar = 0 := funext fun x =>
    antilinear_eq_zero (q := 0) _ (isAntilinearForm_dolbeault SquareTorus.isSmoothForm_dzbar
      SquareTorus.isAntilinearForm_dzbar x)
  obtain ⟨c, hc⟩ := exists_class (q := 1)
    ⟨SquareTorus.isSmoothForm_dzbar, SquareTorus.isAntilinearForm_dzbar⟩ hclosed
  have hne : c ≠ 0 := fun h0 => by
    obtain ⟨-, -, -, ζ, hζ, -, he⟩ := (isClassOf_zero_iff _).1 (h0 ▸ hc)
    exact SquareTorus.dolbeault_ne_dzbar hζ he
  exact ⟨c, hc, hne, fun e he d hd =>
    (hd.unique (DolbeaultCohomology.isWedgeProduct_one he c)) ▸ hne⟩

/-- The factors are multiplied in their order.  On a complex torus of dimension two `dz̄₁` and `dz̄₂`
have classes whose product is the class of `dz̄₁ ∧ dz̄₂`, which is not zero, so that the class of
`dz̄₂ ∧ dz̄₁` is another one. -/
theorem exists_isWedgeProduct_oneForms :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℂ (Fin 2)) X)
      (_ : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω X)
      (η θ : (x : X) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) x [⋀^Fin 1]→L[ℝ] ℂ)
      (a b : DolbeaultCohomology (EuclideanSpace ℂ (Fin 2)) X 1)
      (c : DolbeaultCohomology (EuclideanSpace ℂ (Fin 2)) X 2),
      IsClassOf η a ∧ IsClassOf θ b ∧ IsClassOf (wedgeForms η θ) c ∧ c ≠ 0 ∧
        IsWedgeProduct a b c :=
  let ⟨a, b, c, ha, hb, hc, hab, hne⟩ := TorusProduct.exists_isWedgeProduct_ne_zero
  ⟨_, _, _, _, _, _, a, b, c, ha, hb, hc, hne, hab⟩

end

end Manifold.DolbeaultSanity

namespace Supplements.DolbeaultSanity

open Manifold Manifold.DolbeaultCohomology
open RozanskyWitten (Coord TwoTorus)
open scoped Manifold ContDiff ComplexConjugate
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

/-- A signed sum over the permutations of `k + 1` places, by the value at the first place. -/
private theorem sum_perm_succ {k : ℕ} {E A : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup A]
    [Module ℝ A] (g : E → E [⋀^Fin k]→ₗ[ℝ] A) (v : Fin (k + 1) → E) :
    ∑ σ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign σ • g (v (σ 0)) (fun j => v (σ j.succ)) =
      k.factorial • ∑ i : Fin (k + 1),
        (-1 : ℤˣ) ^ (i : ℕ) • g (v i) (fun j => v (i.succAbove j)) := by
  refine (Manifold.DolbeaultSanity.sum_perm_fin_succ (fun e u => g e u) v).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (τ : Equiv.Perm (Fin k)) :
      Equiv.Perm.sign τ • g (v i) (fun j => v (i.succAbove (τ j))) =
        g (v i) (fun j => v (i.succAbove j)) := by
    have e : g (v i) (fun j => v (i.succAbove (τ j))) =
        Equiv.Perm.sign τ • g (v i) (fun j => v (i.succAbove j)) :=
      (g (v i)).map_perm (fun j => v (i.succAbove j)) τ
    rw [e, smul_smul, Int.units_mul_self, one_smul]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact smul_comm _ _ _

open FurtherNotions in
/-- The product of a one-form and a form of degree `k` as a sum over `k + 1` places. -/
private theorem wedgeAt_one_apply {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
    (a : E [⋀^Fin 1]→L[ℝ] A) (b : E [⋀^Fin k]→L[ℝ] A) (v : Fin (k + 1) → E) :
    wedgeAt a b (v ∘ Fin.cast (Nat.add_comm 1 k)) = ∑ i : Fin (k + 1),
      (-1 : ℤˣ) ^ (i : ℕ) • (a (fun _ => v i) * b (fun j => v (i.succAbove j))) := by
  have hS : TopologicalWedge.signedSum
      (fun u : Fin (1 + k) → E => a (u ∘ Fin.castAdd k) * b (u ∘ Fin.natAdd 1))
      (v ∘ Fin.cast (Nat.add_comm 1 k)) = k.factorial • ∑ i : Fin (k + 1),
        (-1 : ℤˣ) ^ (i : ℕ) • (a (fun _ => v i) * b (fun j => v (i.succAbove j))) := by
    refine Eq.trans ?_ (sum_perm_succ (fun e =>
      (LinearMap.mulLeft ℝ (a fun _ => e)).compAlternatingMap b.toAlternatingMap) v)
    rw [← Equiv.sum_comp (finCongr (Nat.add_comm 1 k)).permCongr]
    simp only [TopologicalWedge.signedSum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Equiv.Perm.sign_permCongr]
    refine congrArg _ (congrArg₂ (fun s t : A => s * t) (congrArg a (funext fun j => ?_))
      (congrArg b (funext fun j => ?_)))
    · exact congrArg (fun m => v (Fin.cast (Nat.add_comm 1 k) (σ m)))
        (show Fin.castAdd k j = (finCongr (Nat.add_comm 1 k)).symm 0 from
          Fin.ext (Nat.lt_one_iff.1 j.isLt))
    · exact congrArg (fun m => v (Fin.cast (Nat.add_comm 1 k) (σ m)))
        (show Fin.natAdd 1 j = (finCongr (Nat.add_comm 1 k)).symm j.succ from
          Fin.ext (Nat.add_comm 1 j))
  have hf (r : A) : ((Nat.factorial 1 : ℝ) * (k.factorial : ℝ))⁻¹ • (k.factorial • r) = r := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.factorial_one, Nat.cast_one, one_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_smul]
  exact (TopologicalWedge.wedgeAt_apply (E := E) a b _).trans ((congrArg
    (fun s : A => ((Nat.factorial 1 : ℝ) * (k.factorial : ℝ))⁻¹ • s) hS).trans (hf _))

/-- The product of a one-form and a form of degree `k` with values in a normed algebra, commutative
or not, is the product `wedgeOne` that multiplies the values in the algebra. -/
theorem wedgeForms_eq_wedgeOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {k : ℕ}
    (α : (x : X) → TangentSpace J x [⋀^Fin 1]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin k]→L[ℝ] A) (x : X)
    (v : Fin (k + 1) → TangentSpace J x) :
    wedgeForms α β x (v ∘ Fin.cast (Nat.add_comm 1 k)) =
      wedgeOne J (ContinuousLinearMap.mul ℝ A) α β x v := by
  refine (wedgeAt_one_apply (E := E) (α x) (β x) v).trans (Eq.symm ?_)
  refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply (E := E) _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : α x ![v i] = α x (fun _ => v i) :=
    congrArg (α x) (funext fun j => by fin_cases j; rfl)
  rcases Nat.even_or_odd (i : ℕ) with h | h <;>
    simp only [h.neg_one_pow, Units.neg_smul, neg_smul, one_smul, neg_inj] <;>
    first
    | rfl
    | exact congrArg (fun a : A => a * β x (fun j => v (i.succAbove j))) hc

section AnyType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {p q : ℕ}

/-- Multiplying all arguments of a smooth form by a complex number gives a smooth form. -/
private theorem isSmoothForm_rotateForm {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    (hη : IsSmoothForm 𝓘(ℝ, E) η) (c : ℂ) : IsSmoothForm 𝓘(ℝ, E) (rotateForm c η) := by
  intro x₀
  have hD (y : X) (hy : y ∈ (extChartAt 𝓘(ℂ, E) x₀).source) (w : E) :
      tangentCoordChange 𝓘(ℝ, E) x₀ y y (c • w) =
        c • tangentCoordChange 𝓘(ℝ, E) x₀ y y w := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, E))
      ⟨hy, mem_extChartAt_source (I := 𝓘(ℂ, E)) y⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
    have h' := (h.restrictScalars ℝ).fderiv
    have e : tangentCoordChange 𝓘(ℝ, E) x₀ y y =
        (tangentCoordChange 𝓘(ℂ, E) x₀ y y).restrictScalars ℝ := by
      rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      exact h'
    rw [e]
    exact map_smul (tangentCoordChange 𝓘(ℂ, E) x₀ y y) c w
  let L : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let R : (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L
  refine (R.contDiff.comp_contDiffOn (hη x₀)).congr fun z hz => ?_
  have hy : (extChartAt 𝓘(ℝ, E) x₀).symm z ∈ (extChartAt 𝓘(ℂ, E) x₀).source := by
    have h := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
    rw [extChartAt_source] at h ⊢
    exact h
  refine ContinuousAlternatingMap.ext fun (v : Fin p → E) => ?_
  exact congrArg (η ((extChartAt 𝓘(ℝ, E) x₀).symm z)) (funext fun l => (hD _ hy (v l)).symm)

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- Multiplying all arguments by a complex number preserves the wedge product. -/
private theorem wedgeForms_rotateForm (c : ℂ)
    (α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeForms (rotateForm c α) (rotateForm c β) = rotateForm c (wedgeForms α β) := by
  funext x
  refine ContinuousAlternatingMap.ext fun (v : Fin (p + q) → E) => ?_
  refine (FurtherNotions.TopologicalWedge.wedgeAt_apply (E := E) (rotateForm c α x)
    (rotateForm c β x) v).trans (Eq.trans ?_ (FurtherNotions.TopologicalWedge.wedgeAt_apply (E := E)
      (α x) (β x) (fun l => c • v l)).symm)
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rfl

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- Multiplying all arguments by `-i` and by `i` changes nothing. -/
private theorem rotateForm_I_neg (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ) :
    rotateForm I (rotateForm (-I) η) = η := by
  funext x
  refine ContinuousAlternatingMap.ext fun (v : Fin p → E) => ?_
  have h : (fun l => (-I) • (I • v l)) = v := funext fun l => by
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  exact congrArg (η x) h

/-- The Leibniz rule holds for smooth forms of any type. -/
theorem dolbeault_leibniz_any_type {α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hα : IsSmoothForm 𝓘(ℝ, E) α)
    (hβ : IsSmoothForm 𝓘(ℝ, E) β) (x : X) (v : Fin (p + q + 1) → E) :
    dolbeault (wedgeForms α β) x v =
      wedgeForms (dolbeault α) β x (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℂ) ^ p * wedgeForms α (dolbeault β) x v := by
  have hdol {k : ℕ} (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ) :
      dolbeault η = (2 : ℂ)⁻¹ • (Manifold.extDeriv 𝓘(ℝ, E) η +
        I • rotateForm I (Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) η))) :=
    funext fun x => ContinuousAlternatingMap.ext fun v => rfl
  have hL : wedgeForms (dolbeault α) β =
      (2 : ℂ)⁻¹ • (wedgeForms (Manifold.extDeriv 𝓘(ℝ, E) α) β + I • rotateForm I
        (wedgeForms (Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) α)) (rotateForm (-I) β))) := by
    rw [hdol α, wedgeForms_smul_left, wedgeForms_add_left, wedgeForms_smul_left,
      ← wedgeForms_rotateForm, rotateForm_I_neg]
  have hR : wedgeForms α (dolbeault β) =
      (2 : ℂ)⁻¹ • (wedgeForms α (Manifold.extDeriv 𝓘(ℝ, E) β) + I • rotateForm I
        (wedgeForms (rotateForm (-I) α) (Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) β)))) := by
    rw [hdol β, wedgeForms_smul_right, wedgeForms_add_right, wedgeForms_smul_right,
      ← wedgeForms_rotateForm, rotateForm_I_neg]
  have hl : dolbeault (wedgeForms α β) x v =
      (2 : ℂ)⁻¹ * (Manifold.extDeriv 𝓘(ℝ, E) (wedgeForms α β) x v +
        I * Manifold.extDeriv 𝓘(ℝ, E) (wedgeForms (rotateForm (-I) α) (rotateForm (-I) β)) x
          (fun l => I • v l)) := by
    rw [wedgeForms_rotateForm]
    rfl
  have h1 := Manifold.DolbeaultSanity.extDeriv_wedgeForms_apply hα hβ x v
  have h2 := Manifold.DolbeaultSanity.extDeriv_wedgeForms_apply (isSmoothForm_rotateForm hα (-I))
    (isSmoothForm_rotateForm hβ (-I)) x (fun l => I • v l)
  have key (a b c d : ℂ) : (2 : ℂ)⁻¹ * ((a + (-1 : ℝ) ^ p • b) + I * (c + (-1 : ℝ) ^ p • d)) =
      (2 : ℂ)⁻¹ * (a + I * c) + (-1 : ℂ) ^ p * ((2 : ℂ)⁻¹ * (b + I * d)) := by
    simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  refine hl.trans ((congrArg₂ (fun s t : ℂ => (2 : ℂ)⁻¹ * (s + I * t)) h1 h2).trans ?_)
  rw [hL, hR]
  exact key _ _ _ _

/-- Let `σ` be a closed form of type `(1, 1)`, such as a Kähler form.  The product with `σ` carries
forms killed by `∂̄` to such forms and `∂̄η` to `∂̄ (σ ∧ η)`, so that it acts on the classes of forms
of every type. -/
theorem wedgeForms_kaehler {σ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ}
    (hσ : IsSmoothForm 𝓘(ℝ, E) σ) (hd : Manifold.extDeriv 𝓘(ℝ, E) σ = 0)
    (hI : ∀ x (v : Fin 2 → E), σ x (fun l => I • v l) = σ x v)
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hη : IsSmoothForm 𝓘(ℝ, E) η) :
    (dolbeault η = 0 → dolbeault (wedgeForms σ η) = 0) ∧
      wedgeForms σ (dolbeault η) = dolbeault (wedgeForms σ η) := by
  have hr : rotateForm (-I) σ = σ := by
    funext x
    refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E) => ?_
    have h : (fun l => I • ((-I) • v l)) = v := funext fun l => by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact (hI x (fun l => (-I) • v l)).symm.trans (congrArg (σ x) h)
  have h0 : dolbeault σ = 0 := by
    funext x
    refine ContinuousAlternatingMap.ext fun (v : Fin 3 → E) => ?_
    change (2 : ℂ)⁻¹ * (Manifold.extDeriv 𝓘(ℝ, E) σ x v +
      I * Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) σ) x (fun l => I • v l)) = 0
    rw [hr, hd]
    change (2 : ℂ)⁻¹ * ((0 : ℂ) + I * 0) = 0
    simp
  have hz : wedgeForms (dolbeault σ) η = 0 := by
    have h := wedgeForms_smul_left (0 : ℂ) (dolbeault σ) η
    rw [zero_smul, zero_smul] at h
    rw [h0]
    exact h
  have hw : wedgeForms σ (dolbeault η) = dolbeault (wedgeForms σ η) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => Eq.symm ?_
    refine (dolbeault_leibniz_any_type hσ hη x v).trans ?_
    rw [hz]
    exact (fun t => by ring : ∀ t : ℂ, (0 : ℂ) + (-1 : ℂ) ^ 2 * t = t) _
  refine ⟨fun h => hw.symm.trans ?_, hw⟩
  have h' := wedgeForms_smul_right (0 : ℂ) σ (dolbeault η)
  rw [zero_smul, zero_smul] at h'
  rw [h]
  exact h'

end AnyType

/-- The form on the torus `ℂ² / ℤ[i]²` with a constant value. -/
private def constForm {k : ℕ} (σ : Coord 2 [⋀^Fin k]→L[ℝ] ℂ) :
    (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin k]→L[ℝ] ℂ :=
  fun _ => σ

/-- The conjugate of a coordinate of `ℂ²`. -/
private def conjCoord (i : Fin 2) : Coord 2 →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ)

/-- The value of the form `dz̄ᵢ`. -/
private def conjForm (i : Fin 2) : Coord 2 [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℂ (0 : Fin 1) (conjCoord i)

/-- On the complex torus `ℂ² / ℤ[i]²` the product of the classes of `dz̄₁` and `dz̄₂` is the class of
the constant form with value `ū₁ v̄₂ - v̄₁ ū₂` on `u` and `v`.  That class is not zero, and the product
in the other order is its negative. -/
theorem exists_isWedgeProduct_torus :
    ∃ (σ : Coord 2 [⋀^Fin 2]→L[ℝ] ℂ) (a b : DolbeaultCohomology (Coord 2) TwoTorus 1)
      (c : DolbeaultCohomology (Coord 2) TwoTorus 2),
      (∀ u v, σ ![u, v] = conj (u 0) * conj (v 1) - conj (v 0) * conj (u 1)) ∧
        IsClassOf (constForm (conjForm 0)) a ∧
        IsClassOf (constForm (conjForm 1)) b ∧
        IsClassOf (constForm σ) c ∧ c ≠ 0 ∧
        IsWedgeProduct a b c ∧ IsWedgeProduct b a (-c) := by
  obtain ⟨a, b, c, ha, hb, hc, h, h0⟩ := TorusProduct.exists_isWedgeProduct_ne_zero
  have key {η θ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ}
      (ha' : IsClassOf η a) (hb' : IsClassOf θ b) (hc' : IsClassOf (wedgeForms η θ) c)
      (hη : η = constForm (conjForm 0)) (hθ : θ = constForm (conjForm 1)) :
      IsClassOf (constForm (conjForm 0)) a ∧ IsClassOf (constForm (conjForm 1)) b ∧
        IsClassOf (wedgeForms (constForm (conjForm 0)) (constForm (conjForm 1))) c := by
    subst hη
    subst hθ
    exact ⟨ha', hb', hc'⟩
  obtain ⟨ha', hb', hc'⟩ := key ha hb hc
    (funext fun x => ContinuousAlternatingMap.ext fun v => rfl)
    (funext fun x => ContinuousAlternatingMap.ext fun v => rfl)
  exact ⟨wedgeAt (E := Coord 2) (q := 1) (conjForm 0) (conjForm 1), a, b, c,
    fun u v => Manifold.DolbeaultSanity.wedgeForms_one_one (conjCoord 0) (conjCoord 1) 0 u v,
    ha', hb', hc', h0, h, by simpa using h.symm⟩

/-- On some complex manifold of dimension two there are forms `η` and `θ` of degree one whose
classes have as their product the class of `η ∧ θ`, which is not zero. -/
theorem exists_isWedgeProduct_ne_zero :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Coord 2) X)
      (_ : IsManifold 𝓘(ℂ, Coord 2) ω X)
      (η θ : (x : X) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ)
      (a b : DolbeaultCohomology (Coord 2) X 1) (c : DolbeaultCohomology (Coord 2) X 2),
      IsClassOf η a ∧ IsClassOf θ b ∧ IsClassOf (wedgeForms η θ) c ∧ IsWedgeProduct a b c ∧
        c ≠ 0 :=
  let ⟨a, b, c, ha, hb, hc, h, h0⟩ := TorusProduct.exists_isWedgeProduct_ne_zero
  ⟨_, _, _, _, _, _, a, b, c, ha, hb, hc, h, h0⟩

end

end Supplements.DolbeaultSanity
