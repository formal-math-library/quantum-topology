/-
Systems of orientations that differ by signs at the generators, and the maps between their groups.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Classes
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge
import Canon.Lemmas.StatementNotions.SignedStepMap.SignChanges
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SignedMaps

/-!
# Systems that differ by signs at the generators

Every choice of signs at the generators changes a system of orientations to one that differs by
them, and `x ↦ ε x x` is then an isomorphism of the groups.  Where the circles of a diagram do not
separate the surface, all systems agree over the classes from a generator to itself.

## Main results

* `StatementNotions.exists_hasSignRatio`: the system for given signs.
* `StatementNotions.exists_equiv_of_hasSignRatio`: the isomorphism.
* `StatementNotions.hasSignRatio_one_of_isPreconnected`: circles that do not separate.
* `StatementNotions.IsSignedUpperMap.exists_bijective`: with one generator on both sides, an
  isomorphism for all systems.
-/

open scoped Manifold ContDiff Polynomial
open FarFloer.ContactIndependence FurtherTheory.OrientationSystems FloerAnalysis HeegaardFloer Set
open FloerAnalysis.Orientation (HasSignRatio)

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- **The system for given signs** at the generators. -/
theorem exists_hasSignRatio (o : D.Orientations) (ε : D.Generator → ℤˣ) : ∃ o₁ : D.Orientations,
    ∀ ⦃x y : D.Generator⦄ (φ : DiskClass D x y), HasSignRatio o o₁ φ (ε x * ε y) :=
  have e₁ : ∀ a b c : ℤˣ, a * c = a * b * (b * c) := by decide
  ⟨Orientation.twist o (fun x y _ => ε x * ε y)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e₁ _ _ _) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- The ratio of two systems does not depend on their order. -/
theorem hasSignRatio_symm {o o₁ : D.Orientations} {x y : D.Generator} {φ : DiskClass D x y} {ε : ℤˣ}
    (h : HasSignRatio o o₁ φ ε) : HasSignRatio o₁ o φ ε := fun J r hJ hr b hb => by
  rw [h J r hJ hr b hb, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- **The isomorphism** `x ↦ ε x x` of the groups of two systems that differ by signs. -/
theorem exists_equiv_of_hasSignRatio {o o₁ : D.Orientations} {ε : D.Generator → ℤˣ}
    (h : ∀ ⦃x y : D.Generator⦄ (φ : DiskClass D x y), HasSignRatio o o₁ φ (ε x * ε y))
    (J : D.StructurePath) (f : Flavour) (G : Set D.Generator) :
    ∃ e : D.integralHomology o J f G ≃ₗ[ℤ[X]] D.integralHomology o₁ J f G,
      HasCoefficients (signedPointCoefficient Eq fun x _ => ε x.1) e.toLinearMap ∧
      HasCoefficients (signedPointCoefficient Eq fun x _ => ε x.1) e.symm.toLinearMap := by
  have hr : (fun x y : G => x.1.1 = y.1.1) = Eq := funext₂ fun x y => propext
    ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩
  obtain ⟨e, he⟩ := DifferBySigns.exists_equiv (G := G) (o := o) (o' := o₁)
    (fun x _ y _ φ J r b hJ hr hb => h φ J r hJ hr b hb) J f
  obtain ⟨e', he'⟩ := DifferBySigns.exists_equiv (G := G) (o := o₁) (o' := o)
    (fun x _ y _ φ J r b hJ hr hb => (hasSignRatio_symm (h φ)) J r hJ hr b hb) J f
  have hee : e'.toLinearMap ∘ₗ e.toLinearMap = .id := (he'.comp he).unique
    ((congrArg (InducesOnHomology · LinearMap.id) (hr ▸ levelMap_sign_comp_self _)).mpr .id)
  refine ⟨e, hr ▸ he, ?_⟩
  rw [show e.symm = e' from LinearEquiv.ext fun a => by
    rw [← e.apply_symm_apply a, e.symm_apply_apply]
    exact (LinearMap.congr_fun hee _).symm]
  exact hr ▸ he'

/-- **Circles that do not separate**: all systems of orientations agree over the classes from a
generator to itself. -/
theorem hasSignRatio_one_of_isPreconnected (hg : 0 < D.genus) (hc : IsPreconnected (offDiagram D))
    (o o₁ : D.Orientations) {x : D.Generator} (φ : DiskClass D x x) : HasSignRatio o o₁ φ 1 := by
  have hP : IsPeriodicBasis D (b := 0) Fin.elim0 := ⟨fun i => i.elim0, fun f hf => ⟨0, fun p hp =>
    (Isotopy.eq_of_isPeriodicDomain hf hc subset_rfl basepoint_mem hp).trans (hf.2.1 _ rfl),
    fun _ _ => Subsingleton.elim _ _⟩⟩
  rw [← ratio_eq_one_of_basis (or := o) (or₂ := o₁) hg hP (φ := fun i => i.elim0) (c := Fin.elim0)
    (fun i => i.elim0) (fun i => i.elim0) φ]
  exact hasSignRatio_ratio hg o o₁ φ

section OneGenerator

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {o : D.Orientations} {o' : D'.Orientations} [Subsingleton D.Generator]

/-- With one generator and circles that do not separate, all systems of orientations agree. -/
theorem hasSignRatio_one_of_subsingleton (hg : 0 < D.genus) (hc : IsPreconnected (offDiagram D))
    (o o₁ : D.Orientations) ⦃x y : D.Generator⦄ (φ : DiskClass D x y) :
    HasSignRatio o o₁ φ 1 := by
  obtain rfl := Subsingleton.elim x y
  exact hasSignRatio_one_of_isPreconnected hg hc o o₁ φ

variable [Subsingleton D'.Generator]

/-- With one generator on both sides and circles that do not separate, a change of the upper circles
that has an isomorphism for some systems of orientations has one for all. -/
theorem IsSignedUpperMap.exists_bijective {σ : UpperTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedUpperMap σ o o' e)
    (hb : Function.Bijective e) (h0 : e ≠ 0) (hg : 0 < D.genus) (hc : IsPreconnected (offDiagram D))
    (hg' : 0 < D'.genus) (hc' : IsPreconnected (offDiagram D')) (o₁ : D.Orientations)
    (o₁' : D'.Orientations) :
    ∃ e : D.integralHomology o₁ J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o₁' J' f (D'.spinGenerators s),
      IsSignedUpperMap σ o₁ o₁' e ∧ Function.Bijective e ∧ e ≠ 0 := by
  have h := hasSignRatio_one_of_subsingleton hg hc o o₁
  have h' := hasSignRatio_one_of_subsingleton hg' hc' o' o₁'
  obtain ⟨e₀, -, h₀⟩ := exists_equiv_of_hasSignRatio (ε := 1) h J f (D.spinGenerators s)
  obtain ⟨e₁, h₁, -⟩ := exists_equiv_of_hasSignRatio (ε := 1) h' J' f (D'.spinGenerators s)
  exact ⟨_, he.signs (ε := 1) (ε' := 1) h h' h₀ h₁, e₁.bijective.comp (hb.comp e₀.symm.bijective),
    (LinearEquiv.arrowCongr e₀ e₁).map_ne_zero_iff.2 h0⟩

/-- The same for a change of the lower circles. -/
theorem IsSignedLowerMap.exists_bijective {σ : LowerTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedLowerMap σ o o' e)
    (hb : Function.Bijective e) (h0 : e ≠ 0) (hg : 0 < D.genus) (hc : IsPreconnected (offDiagram D))
    (hg' : 0 < D'.genus) (hc' : IsPreconnected (offDiagram D')) (o₁ : D.Orientations)
    (o₁' : D'.Orientations) :
    ∃ e : D.integralHomology o₁ J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o₁' J' f (D'.spinGenerators s),
      IsSignedLowerMap σ o₁ o₁' e ∧ Function.Bijective e ∧ e ≠ 0 := by
  have h := hasSignRatio_one_of_subsingleton hg hc o o₁
  have h' := hasSignRatio_one_of_subsingleton hg' hc' o' o₁'
  obtain ⟨e₀, -, h₀⟩ := exists_equiv_of_hasSignRatio (ε := 1) h J f (D.spinGenerators s)
  obtain ⟨e₁, h₁, -⟩ := exists_equiv_of_hasSignRatio (ε := 1) h' J' f (D'.spinGenerators s)
  exact ⟨_, he.signs (ε := 1) (ε' := 1) h h' h₀ h₁, e₁.bijective.comp (hb.comp e₀.symm.bijective),
    (LinearEquiv.arrowCongr e₀ e₁).map_ne_zero_iff.2 h0⟩

end OneGenerator

end StatementNotions

end
