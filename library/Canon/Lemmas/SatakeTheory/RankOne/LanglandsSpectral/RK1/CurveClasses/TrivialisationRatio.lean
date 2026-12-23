import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.UnitDifference

/-!
# The ratio of two trivialisations of a point of the classifying stack

A trivialisation of a point of the classifying stack of `𝔾ₘ` over an algebra is a morphism over
the identity from the trivial point. Two of them differ by an automorphism of the trivial point,
hence by a unit of the algebra, which is multiplicative, natural, and unchanged by isomorphisms
of the point over the identity.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: Stacks Project, Tag 036Z.

## Main definitions

* `LanglandsSpectral.CurveClasses.IsTrivialisation α`, `trivialisationRatio`.

## Main results

* `trivialisationRatio_trans`, `trivialisationRatio_comp`, `trivialisationRatio_restrict`.
* `exists_restriction`: trivialisations restrict.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite
  DerivedGeometry ClassicalLanglands
open SatakeTheory.RankOne.LanglandsStatement.RankOne (gmPointsEquiv functionUnitsEquiv)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm trivialPointGm autTrivialPointGmEquiv
  IsTrivialised verticalScalar verticalScalar_comp verticalScalar_natural)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

variable {k : CommRingCat.{u}}

/-- The trivial point is trivialised. -/
theorem isTrivialised_trivialPointGm (R : CommAlgCat.{u} k) :
    IsTrivialised ((trivialPointGm k).obj R) :=
  ⟨Scheme.Modules.pullbackUnitIso ((algSpec k).obj (op R)).hom⟩

/-- The unit of an automorphism over the identity of the trivial point. -/
def trivialUnit (R : CommAlgCat.{u} k) (v : (trivialPointGm k).obj R ⟶ (trivialPointGm k).obj R)
    (hv : (classifyingGm k).p.map v = 𝟙 _) : Rˣ :=
  gmPointsEquiv R (autTrivialPointGmEquiv R ⟨v, hv⟩)

/-- The unit is the scalar of the automorphism. -/
theorem trivialUnit_eq_verticalScalar (R : CommAlgCat.{u} k)
    (v : (trivialPointGm k).obj R ⟶ (trivialPointGm k).obj R)
    (hv : (classifyingGm k).p.map v = 𝟙 _) :
    trivialUnit R v hv = verticalScalar (isTrivialised_trivialPointGm R) ⟨v, hv⟩ :=
  ((gmPointsEquiv R).apply_symm_apply _).trans
    (congrArg (functionUnitsEquiv R) (Scheme.Modules.trivialisationScalar_eq _ _ _).symm)

/-- A morphism from the trivial point over the identity of the algebra. -/
def IsTrivialisation {R : CommAlgCat.{u} k} {y : (classifyingGm k).obj}
    (α : (trivialPointGm k).obj R ⟶ y) : Prop :=
  ∃ h : (classifyingGm k).p.obj ((trivialPointGm k).obj R) = (classifyingGm k).p.obj y,
    (classifyingGm k).p.map α = eqToHom h

variable {R S : CommAlgCat.{u} k} {y y' : (classifyingGm k).obj}

/-- Trivialisations are isomorphisms. -/
theorem IsTrivialisation.isIso {α : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α) :
    IsIso α := by
  obtain ⟨h, hα⟩ := hα
  have := (classifyingGm k).isStronglyCocartesian α
  have : IsIso ((classifyingGm k).p.map α) := hα ▸ inferInstance
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (classifyingGm k).p
    ((classifyingGm k).p.map α) α

/-- An isomorphism over the identity moves trivialisations. -/
theorem IsTrivialisation.comp {α : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α)
    {θ : y ⟶ y'} {h : (classifyingGm k).p.obj y = (classifyingGm k).p.obj y'}
    (hθ : (classifyingGm k).p.map θ = eqToHom h) : IsTrivialisation (α ≫ θ) := by
  obtain ⟨h', hα⟩ := hα
  exact ⟨h'.trans h, by rw [Functor.map_comp, hα, hθ, eqToHom_trans]⟩

/-- Two trivialisations differ by an automorphism over the identity. -/
theorem exists_comparison {α β : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α)
    (hβ : IsTrivialisation β) :
    ∃ v : (trivialPointGm k).obj R ⟶ (trivialPointGm k).obj R,
      (classifyingGm k).p.map v = 𝟙 _ ∧ v ≫ α = β := by
  have := hα.isIso
  obtain ⟨h, hα⟩ := hα
  obtain ⟨h', hβ⟩ := hβ
  refine ⟨β ≫ inv α, ?_, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  rw [Functor.map_comp, Functor.map_inv, hβ, IsIso.comp_inv_eq, hα, Category.id_comp]

/-- The unit by which the second trivialisation differs from the first. -/
def trivialisationRatio {α β : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α)
    (hβ : IsTrivialisation β) : Rˣ :=
  trivialUnit R (exists_comparison hα hβ).choose (exists_comparison hα hβ).choose_spec.1

/-- The ratio is the unit of any automorphism carrying the first to the second. -/
theorem trivialisationRatio_eq {α β : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α)
    (hβ : IsTrivialisation β) (v : (trivialPointGm k).obj R ⟶ (trivialPointGm k).obj R)
    (hv : (classifyingGm k).p.map v = 𝟙 _) (h : v ≫ α = β) :
    trivialisationRatio hα hβ = trivialUnit R v hv := by
  have := hα.isIso
  have e : (exists_comparison hα hβ).choose = v :=
    (cancel_mono α).1 ((exists_comparison hα hβ).choose_spec.2.trans h.symm)
  unfold trivialisationRatio
  congr 1

/-- **The ratios multiply.** -/
theorem trivialisationRatio_trans {α β γ : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α)
    (hβ : IsTrivialisation β) (hγ : IsTrivialisation γ) :
    trivialisationRatio hα hγ = trivialisationRatio hα hβ * trivialisationRatio hβ hγ := by
  obtain ⟨v, hv, e⟩ := exists_comparison hα hβ
  obtain ⟨w, hw, e'⟩ := exists_comparison hβ hγ
  have hwv : (classifyingGm k).p.map (w ≫ v) = 𝟙 _ := by
    rw [Functor.map_comp, hv, hw, Category.comp_id]
  rw [trivialisationRatio_eq hα hβ v hv e, trivialisationRatio_eq hβ hγ w hw e',
    trivialisationRatio_eq hα hγ (w ≫ v) hwv (by rw [Category.assoc, e, e']),
    trivialUnit_eq_verticalScalar, trivialUnit_eq_verticalScalar, trivialUnit_eq_verticalScalar]
  exact (verticalScalar_comp _ w v hw hv hwv).trans (mul_comm _ _)

/-- A trivialisation has ratio one with itself. -/
theorem trivialisationRatio_self {α : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α) :
    trivialisationRatio hα hα = 1 :=
  left_eq_mul.1 (trivialisationRatio_trans hα hα hα)

/-- **Isomorphisms over the identity keep the ratio.** -/
theorem trivialisationRatio_comp {α β : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α)
    (hβ : IsTrivialisation β) {θ : y ⟶ y'}
    {h : (classifyingGm k).p.obj y = (classifyingGm k).p.obj y'}
    (hθ : (classifyingGm k).p.map θ = eqToHom h) :
    trivialisationRatio (hα.comp hθ) (hβ.comp hθ) = trivialisationRatio hα hβ := by
  obtain ⟨v, hv, e⟩ := exists_comparison hα hβ
  rw [trivialisationRatio_eq hα hβ v hv e,
    trivialisationRatio_eq (hα.comp hθ) (hβ.comp hθ) v hv (by rw [← Category.assoc, e])]

/-- **Trivialisations restrict** along a morphism of points. -/
theorem exists_restriction {α : (trivialPointGm k).obj R ⟶ y} (f : R ⟶ S)
    (m : y ⟶ y') (hS : (classifyingGm k).p.obj ((trivialPointGm k).obj S) =
      (classifyingGm k).p.obj y')
    (hm : (classifyingGm k).p.map α ≫ (classifyingGm k).p.map m =
      (classifyingGm k).p.map ((trivialPointGm k).map f) ≫ eqToHom hS) :
    ∃ α' : (trivialPointGm k).obj S ⟶ y',
      IsTrivialisation α' ∧ (trivialPointGm k).map f ≫ α' = α ≫ m := by
  obtain ⟨α', ⟨h₁, h₂⟩, -⟩ := ClassicalPrestack.existsUnique_factor (classifyingGm k)
    ((trivialPointGm k).map f) (α ≫ m) (eqToHom hS) (by
      rw [Functor.map_comp]
      exact hm.symm)
  exact ⟨α', ⟨hS, h₁⟩, h₂⟩

/-- **The ratios are natural.** -/
theorem trivialisationRatio_restrict {α β : (trivialPointGm k).obj R ⟶ y}
    {α' β' : (trivialPointGm k).obj S ⟶ y'} (hα : IsTrivialisation α) (hβ : IsTrivialisation β)
    (hα' : IsTrivialisation α') (hβ' : IsTrivialisation β') (f : R ⟶ S) (m : y ⟶ y')
    (e : (trivialPointGm k).map f ≫ α' = α ≫ m) (e' : (trivialPointGm k).map f ≫ β' = β ≫ m) :
    trivialisationRatio hα' hβ' =
      Units.map f.hom.toRingHom.toMonoidHom (trivialisationRatio hα hβ) := by
  obtain ⟨v, hv, h⟩ := exists_comparison hα hβ
  obtain ⟨v', hv', h'⟩ := exists_comparison hα' hβ'
  have hc : (trivialPointGm k).map f ≫ v' = v ≫ (trivialPointGm k).map f := by
    have := hα'.isIso
    refine (cancel_mono α').1 ?_
    rw [Category.assoc, Category.assoc, h', e', e, ← Category.assoc, h]
  rw [trivialisationRatio_eq hα' hβ' v' hv' h', trivialisationRatio_eq hα hβ v hv h,
    trivialUnit_eq_verticalScalar, trivialUnit_eq_verticalScalar]
  exact verticalScalar_natural _ _ ((trivialPointGm k).map f) v hv v' hv' hc

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses
