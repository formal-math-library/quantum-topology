import Canon.Lemmas.LanglandsStatement.HyperbolicVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.AffineSpaceSupport

/-!
# Hyperbolic vanishing for extensions with supports

Let a one-parameter group act on an affine chart by non-zero weights on coordinates identifying it
with affine space, `Y₊` and `Y₋` being the attracting and the repelling subspace. For a monodromic
coherent D-module `M` with dual `N` on the chart, a vanishing of `Ext(N_{Y₋}, O)` gives the complementary one of
`Ext(M_{Y₊}, O)`. This turns upper bounds on repelling subspaces into lower bounds on attracting
ones without base change.

## Main results

* `Semipurity.subsingleton_ext_attractingSubspace`.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))

/-- The coordinates free where those of negative weight vanish are the attracting ones. -/
theorem freeCoordinates_eq_attracting {a : Fin n → ℤ} (ha : ∀ i, a i ≠ 0) {m : ℕ}
    (e : Fin m ↪ Fin n) (he : ∀ i, i ∈ Set.range e ↔ a i < 0) :
    freeCoordinates e = Weyl.attracting a := by
  funext i
  rw [Bool.eq_iff_iff, freeCoordinates_eq_true, he, not_lt, Weyl.attracting, decide_eq_true_iff]
  exact ⟨fun h => lt_of_le_of_ne h (ha i).symm, le_of_lt⟩

/-- The coordinates free where those of positive weight vanish are the repelling ones. -/
theorem freeCoordinates_eq_repelling {a : Fin n → ℤ} {m : ℕ}
    (e : Fin m ↪ Fin n) (he : ∀ i, i ∈ Set.range e ↔ 0 < a i) :
    freeCoordinates e = fun i => !Weyl.attracting a i := by
  funext i
  rw [Bool.eq_iff_iff, freeCoordinates_eq_true, he, Bool.not_eq_true', Weyl.attracting,
    decide_eq_false_iff_not]

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))] [Smooth X.hom]
  [IsNoetherianRing Γ(X.left, U)] {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

include hpoly in
/-- A vanishing of the extensions of the dual with supports in the repelling subspace gives the
complementary one for the module with supports in the attracting subspace. -/
theorem subsingleton_ext_attractingSubspace [Nonempty (Fin n)] {a : Fin n → ℤ}
    (ha : ∀ i, a i ≠ 0) {r s : ℕ} (eneg : Fin s ↪ Fin n) (epos : Fin r ↪ Fin n)
    (heneg : ∀ i, i ∈ Set.range eneg ↔ a i < 0) (hepos : ∀ i, i ∈ Set.range epos ↔ 0 < a i)
    {Yp Ym : Set X.left} (hp : IsLocallyClosed Yp) (hm : IsLocallyClosed Ym)
    (hpeq : Yp = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (eneg j))))
    (hmeq : Ym = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (epos j))))
    (hM : IsCoherentDModule M) (hN : IsChartModule U N)
    (hmono : IsMonodromic k (Weyl.euler fun i => (a i : k))
      ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
    (R : ProjectiveResolution ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
    (R' : ProjectiveResolution
      (Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))))
    {l : ℕ} (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
      (R.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n))))
    (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
      θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
        dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
    [∀ p, Module.Finite (WeylAlgebra k (Fin n)) (R.complex.X p)]
    (hzero : IsZero (R'.complex.X (l + 1))) {p q : ℕ} (hpq : p + q = l)
    (h : Subsingleton (Ext.{u} ((extendByZero hm).obj N) (structureModule X) (r + q))) :
    Subsingleton (Ext.{u} ((extendByZero hp).obj M) (structureModule X) (s + p)) := by
  obtain ⟨E⟩ := nonempty_addEquiv_ext_standard hU c hpoly eneg hp hpeq
    (isChartModule_of_isCoherentDModule U hU hM) p
  obtain ⟨E'⟩ := nonempty_addEquiv_ext_standard hU c hpoly epos hm hmeq hN q
  have h₁ := E'.symm.toEquiv.subsingleton
  rw [freeCoordinates_eq_repelling epos hepos] at h₁
  have := Weyl.subsingleton_ext_transposedModule (k := k) (fun i => !Weyl.attracting a i)
    ((weylRestrict hU c).obj ((sectionsAt U).obj N)) q
  have h₂ := Weyl.subsingleton_ext_attracting ha hmono R R' θ hθ hzero hpq
  rw [← freeCoordinates_eq_attracting ha eneg heneg] at h₂
  exact E.toEquiv.subsingleton

end SatakePackage.Semipurity
