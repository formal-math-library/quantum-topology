import Canon.Lemmas.LanglandsSpectral.LS.Closed.ClosedFromDeformations

/-!
# Functions on the singularities and horizontal sections

At a local system over an algebra the values of the functions on the singularities of a smooth
chart are given by a horizontal section of the coadjoint bundle.  We collect the properties of this
correspondence that do not mention deformations.

## Main definitions

* `LanglandsSpectral.chartFunctions`, `LanglandsSpectral.chartSingularities`: the functions on a
  smooth chart and on its singularities.
* `LanglandsSpectral.IsSectionReading`: the properties of the correspondence.
-/

universe u

open CategoryTheory Simplicial SSet CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.Prestack AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (coadjointComodule)
open SSet (hoObj)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] {Y : Prestack k}

/-- The ring of functions on a smooth chart. -/
abbrev chartFunctions (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Type u :=
  zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1

/-- The ring of functions on the singularities of a smooth chart. -/
abbrev chartSingularities (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Type u :=
  SingularityRing (algebraOf ((dgPoints.algebra Y).app _ y.1)).1

variable [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The relation `R` *reads* the values of functions on the singularities of smooth charts of `Y`
as horizontal coadjoint sections of the local systems `A`, whose points are `σ A`: every map of
functions over a reduced algebra has a section, which is compatible with changes of algebra; over
fields sections and maps determine each other linearly, the points of `N₀` are those with a
nilpotent section, and membership in a support condition depends on the section alone. -/
structure IsSectionReading (N₀ : SupportCondition Y) (σ : BundlePoint H X → Y.points _⦋0⦌)
    (μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B)))
    (R : ∀ (A : BundlePoint H X) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌),
      (hoObj y.1.1.1 ⟶ hoObj (σ A)) → (chartSingularities y →+* A.toBunPoint.algebra) →
        A.horizontalSections (coadjointComodule k H) → Prop) : Prop where
  /-- Every value of a chart is that of a local system. -/
  exists_bundle : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (T : CommAlgCat.{u} k)
    (π : chartFunctions y →ₐ[k] T), ∃ (A : BundlePoint H X) (e : A.toBunPoint.algebra ≃ₐ[k] T)
      (h : hoObj y.1.1.1 ⟶ hoObj (σ A)), dgPoints.IsEvaluationAlong h (e.symm.toAlgHom.comp π)
  /-- Evaluation composes with changes of algebra. -/
  isEvaluationAlong_comp : ∀ {A B : BundlePoint H X} (m : A ⟶ B)
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {θ : chartFunctions y →ₐ[k] A.toBunPoint.algebra}, dgPoints.IsEvaluationAlong h θ →
      dgPoints.IsEvaluationAlong (h ≫ μ m) (m.toBunHom.map.hom.comp θ)
  /-- Over a reduced algebra every map has a section. -/
  exists_section : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {θ : chartFunctions y →ₐ[k] A.toBunPoint.algebra}, dgPoints.IsEvaluationAlong h θ →
      ∀ φ : chartSingularities y →+* A.toBunPoint.algebra,
        φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom → ∃ s, R A y h φ s
  /-- The sections are compatible with changes of algebra. -/
  pullback : ∀ {A B : BundlePoint H X} (m : A ⟶ B) {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj y.1.1.1 ⟶ hoObj (σ A)} {φ : chartSingularities y →+* A.toBunPoint.algebra}
    {s : A.horizontalSections (coadjointComodule k H)}, R A y h φ s →
      R B y (h ≫ μ m) (m.toBunHom.map.hom.toRingHom.comp φ)
        ⟨_, pullbackSection_mem_horizontalSections m _ s⟩
  /-- Over a field every section has a map. -/
  exists_map : ∀ {A : BundlePoint H X} (_ : IsField A.toBunPoint.algebra)
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {θ : chartFunctions y →ₐ[k] A.toBunPoint.algebra}, dgPoints.IsEvaluationAlong h θ →
      ∀ s, ∃ φ : chartSingularities y →+* A.toBunPoint.algebra,
        φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom ∧ R A y h φ s
  /-- Over a field proportional maps have proportional sections. -/
  eq_smul : ∀ {A : BundlePoint H X} (_ : IsField A.toBunPoint.algebra)
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {φ φ' : chartSingularities y →+* A.toBunPoint.algebra} {s s'}, R A y h φ s → R A y h φ' s' →
      φ.comp (algebraMap (chartFunctions y) _) = φ'.comp (algebraMap (chartFunctions y) _) →
        ∀ c : A.toBunPoint.algebra,
          (∀ ξ, φ' (SymmetricAlgebra.ι _ _ ξ) = c * φ (SymmetricAlgebra.ι _ _ ξ)) → s' = c • s
  /-- Over a field the map of the zero section kills the classes of degree two. -/
  map_ι_eq_zero : ∀ {A : BundlePoint H X} (_ : IsField A.toBunPoint.algebra)
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {φ : chartSingularities y →+* A.toBunPoint.algebra}, R A y h φ 0 →
      ∀ ξ, φ (SymmetricAlgebra.ι _ _ ξ) = 0
  /-- The points of `N₀` are those with a nilpotent section. -/
  mem_iff_isNilpotentSection : ∀ {A : BundlePoint H X} (_ : IsField A.toBunPoint.algebra)
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {φ : chartSingularities y →+* A.toBunPoint.algebra} {s}, R A y h φ s →
      ∀ p : PrimeSpectrum (chartSingularities y), p.asIdeal = RingHom.ker φ →
        (p ∈ N₀ y ↔ A.IsNilpotentSection s)
  /-- Membership in a support condition depends on the section alone. -/
  mem_iff_mem : ∀ {N : SupportCondition Y} {A : BundlePoint H X} (_ : IsField A.toBunPoint.algebra)
    {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {h' : hoObj y'.1.1.1 ⟶ hoObj (σ A)} {φ : chartSingularities y →+* A.toBunPoint.algebra}
    {φ' : chartSingularities y' →+* A.toBunPoint.algebra} {s}, R A y h φ s → R A y' h' φ' s →
      ∀ (p : PrimeSpectrum (chartSingularities y)) (p' : PrimeSpectrum (chartSingularities y')),
        p.asIdeal = RingHom.ker φ → p'.asIdeal = RingHom.ker φ' → (p ∈ N y ↔ p' ∈ N y')

end LanglandsSpectral

end
