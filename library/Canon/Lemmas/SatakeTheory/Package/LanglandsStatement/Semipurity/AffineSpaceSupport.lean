import Canon.Lemmas.LanglandsStatement.ExtTransport
import Canon.Lemmas.LanglandsStatement.StandardGeneration
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.ChartWeylAlgebra

/-!
# Extensions with supports in a coordinate subspace of affine space

Let `U` be an affine open whose coordinates identify its functions with polynomials and `Y` the
linear subspace where `m` of them vanish. The `m`-th local cohomology of `O` along `Y` is the
standard module of the other coordinates over the Weyl algebra, so for a coherent D-module `M` the
group `Ext^{m+i}(M_Y, O)` is `Ext^i` over the Weyl algebra of the sections of `M` on `U` into the
standard module.

## Main results

* `Semipurity.exists_standardModule_equiv`: local cohomology is the standard module.
* `Semipurity.nonempty_addEquiv_ext_standard`: the comparison.
-/

universe v w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

/-- Recognition of the standard module after restriction along a map from the Weyl algebra. -/
theorem nonempty_iso_restrictScalars_of_support {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {D : Type u} [Ring D] (φ : WeylAlgebra k (Fin n) →+* D) (L : ModuleCat.{u} D)
    (S : Fin n → Bool) (ε : L) (hε : ε ≠ 0) (hD : ∀ i, S i = true → φ (WeylAlgebra.D i) • ε = 0)
    (hX : ∀ i, S i = false → φ (WeylAlgebra.X i) • ε = 0)
    (hnil : ∀ i, S i = false → ∀ ℓ : L, ∃ a : ℕ, φ (WeylAlgebra.X i ^ a) • ℓ = 0)
    (hker : ∀ ℓ : L, (∀ i, S i = false → φ (WeylAlgebra.X i) • ℓ = 0) → ∃ P, φ P • ε = ℓ) :
    Nonempty (Weyl.standardModule (k := k) S ≅ (ModuleCat.restrictScalars φ).obj L) :=
  let : Module (WeylAlgebra k (Fin n)) L := Module.compHom L φ
  (Weyl.exists_equiv_of_support (M := (L : Type u)) S hε hD hX hnil
    fun ℓ hℓ => Submodule.mem_span_singleton.2 (hker ℓ hℓ)).map fun f =>
      (LinearEquiv.toModuleIso (X₁ := Weyl.standardModule (k := k) S)
        (X₂ := (ModuleCat.restrictScalars φ).obj L) f)

/-- Isomorphic objects have the same extensions. -/
def extAddEquivOfIso {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (A : C) {B B' : C}
    (e : B ≅ B') (i : ℕ) : Ext.{w} A B i ≃+ Ext.{w} A B' i :=
  ((Abelian.extFunctorObj A i).mapIso e).addCommGroupIsoToAddEquiv

/-- Restriction of scalars along a bijective ring homomorphism preserves extensions. -/
theorem nonempty_addEquiv_ext_restrictScalars {R S : Type u} [Ring R] [Ring S]
    [HasExt.{u} (ModuleCat.{u} R)] [HasExt.{u} (ModuleCat.{u} S)] {f : R →+* S}
    (hf : Function.Bijective f) (A B : ModuleCat.{u} S) (i : ℕ) :
    Nonempty (Ext.{u} A B i ≃+
      Ext.{u} ((ModuleCat.restrictScalars f).obj A) ((ModuleCat.restrictScalars f).obj B) i) := by
  obtain ⟨e, rfl⟩ : ∃ e : R ≃+* S, e.toRingHom = f := ⟨RingEquiv.ofBijective f hf, rfl⟩
  exact ⟨AddEquiv.ofBijective _ (ext_restrictScalars_bijective e A B i)⟩

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  {m : ℕ} (e : Fin m ↪ Fin n)

/-- The coordinates that are free on the subspace where the chosen ones vanish. -/
def freeCoordinates : Fin n → Bool :=
  open scoped Classical in fun i => decide (i ∉ Set.range e)

theorem freeCoordinates_eq_true {i : Fin n} : freeCoordinates e i = true ↔ i ∉ Set.range e := by
  simp [freeCoordinates]

theorem freeCoordinates_eq_false {i : Fin n} : freeCoordinates e i = false ↔ i ∈ Set.range e := by
  simp [freeCoordinates]

omit [CharZero k] in
include hpoly in
/-- The ideal of a coordinate subspace of affine space is proper. -/
theorem span_coord_ne_top : Ideal.span (Set.range fun j => c.coord (e j)) ≠ ⊤ := by
  intro h
  let ev : Γ(X.left, U) →ₐ[k] k :=
    (MvPolynomial.aeval (fun _ : Fin n => (0 : k))).comp
      (AlgEquiv.ofBijective _ hpoly).symm.toAlgHom
  have hle : Ideal.span (Set.range fun j => c.coord (e j)) ≤ RingHom.ker ev.toRingHom :=
    Ideal.span_le.2 <| by
      rintro _ ⟨j, rfl⟩
      change MvPolynomial.aeval (fun _ : Fin n => (0 : k))
        ((AlgEquiv.ofBijective _ hpoly).symm (c.coord (e j))) = 0
      rw [show (AlgEquiv.ofBijective _ hpoly).symm (c.coord (e j)) = MvPolynomial.X (e j) from
        (AlgEquiv.symm_apply_eq _).2 (MvPolynomial.aeval_X c.coord (e j)).symm,
        MvPolynomial.aeval_X]
  rw [h, top_le_iff] at hle
  exact (RingHom.ker_ne_top ev.toRingHom) hle

/-- The Weyl algebra to the sections of the sheaf of operators, by the coordinates of a chart. -/
def weylSections : WeylAlgebra k (Fin n) →+* (differentialOperatorSheaf X).obj.obj (op U) :=
  homOfEq (sections_semiring_eq X U) (chartWeylHom X hU c).toRingHom

theorem weylSections_X (i : Fin n) :
    weylSections hU c (WeylAlgebra.X i) = functionOperators X U (c.coord i) :=
  chartWeylHom_X X hU c i

theorem weylSections_D (i : Fin n) :
    weylSections hU c (WeylAlgebra.D i) = coordinateOperator X hU c i :=
  chartWeylHom_D X hU c i

include hpoly in
theorem weylSections_bijective : Function.Bijective (weylSections hU c) :=
  homOfEq_bijective (sections_semiring_eq X U) (f := (chartWeylHom X hU c).toRingHom)
    (chartWeylHom_bijective X hU c hpoly)

/-- Modules over the operators of the chart as modules over the Weyl algebra of its coordinates. -/
abbrev weylRestrict :
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)) ⥤
      ModuleCat.{u} (WeylAlgebra k (Fin n)) :=
  ModuleCat.restrictScalars (weylSections hU c)

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] {Y : Set X.left}
  (hY : IsLocallyClosed Y)

include hpoly in
/-- Local cohomology of `O` along a coordinate subspace of affine space is the standard module of
the free coordinates. -/
theorem exists_standardModule_equiv [IsNoetherianRing Γ(X.left, U)]
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    Nonempty (Weyl.standardModule (k := k) (freeCoordinates e) ≅
      (weylRestrict hU c).obj (localModule U hY (structureModule X) m)) := by
  obtain ⟨ε, hnil, hann, hker, hor⟩ := (hasSocle_structureModule X hU c e hY hYeq).2
  have hX (i : Fin n) (hi : freeCoordinates e i = false) :
      c.coord i ∈ Set.range fun j => c.coord (e j) := by
    obtain ⟨j, rfl⟩ := (freeCoordinates_eq_false e).1 hi
    exact ⟨j, rfl⟩
  refine nonempty_iso_restrictScalars_of_support (weylSections hU c)
    (localModule U hY (structureModule X) m) (freeCoordinates e) ε
    (fun h => span_coord_ne_top c hpoly e ((Ideal.eq_top_iff_one _).2 ((hann 1).1 ?_)))
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi ℓ => ?_) (fun ℓ hℓ => ?_)
  · rw [h, smul_zero]
  · rw [weylSections_D]
    exact hor _ ⟨i, (freeCoordinates_eq_true e).1 hi, rfl⟩
  · rw [weylSections_X]
    exact (hann _).2 (Ideal.subset_span (hX i hi))
  · obtain ⟨a, ha⟩ := hnil _ (hX i hi) ℓ
    have h : weylSections hU c (WeylAlgebra.X i ^ a) = functionOperators X U (c.coord i ^ a) := by
      rw [map_pow, weylSections_X, map_pow]
    exact ⟨a, (congrArg (· • ℓ) h).trans ha⟩
  · obtain ⟨a, ha⟩ := hker ℓ fun y hy => by
      obtain ⟨i, hi, rfl⟩ : ∃ i, freeCoordinates e i = false ∧ c.coord i = y :=
        hy.imp' e fun j hj => ⟨(freeCoordinates_eq_false e).2 ⟨j, rfl⟩, hj⟩
      exact (congrArg (· • ℓ) (weylSections_X hU c i)).symm.trans (hℓ i hi)
    obtain ⟨P, hP⟩ := (weylSections_bijective hU c hpoly).2 (functionOperators X U a)
    exact ⟨P, (congrArg (· • ε) hP).trans ha⟩

variable [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [HasExt.{u} (ModuleCat.{u} (WeylAlgebra k (Fin n)))] [Smooth X.hom]

include hpoly in
/-- Extensions with supports in a coordinate subspace of affine space of a chart module, for
instance a coherent D-module, are extensions over the Weyl algebra into the standard module,
shifted by the codimension. -/
theorem nonempty_addEquiv_ext_standard [IsNoetherianRing Γ(X.left, U)]
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) (i : ℕ) :
    Nonempty (Ext.{u} ((extendByZero hY).obj M) (structureModule X) (m + i) ≃+
      Ext.{u} ((weylRestrict hU c).obj ((sectionsAt U).obj M))
        (Weyl.standardModule (k := k) (freeCoordinates e)) i) := by
  obtain ⟨E⟩ := (ext_structureModule hU c e hY hYeq hM).2 i
  obtain ⟨F⟩ := exists_standardModule_equiv hU c hpoly e hY hYeq
  obtain ⟨T⟩ := nonempty_addEquiv_ext_restrictScalars (weylSections_bijective hU c hpoly)
    ((sectionsAt U).obj M) (localModule U hY (structureModule X) m) i
  exact ⟨E.toAddEquiv.trans (T.trans (extAddEquivOfIso _ F.symm i))⟩

end SatakePackage.Semipurity
