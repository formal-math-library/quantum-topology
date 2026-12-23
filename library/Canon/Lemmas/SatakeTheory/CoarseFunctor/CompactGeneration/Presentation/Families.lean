import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack

/-!
# Bundles over algebras as families on two charts

For a two-chart cover of a curve a bundle is given by its restrictions to the charts: the maps of
bundles are the maps of the families of torsors on the two charts.

## Main definitions

* `SatakeTheory.CoarseFunctor.Presentation.Restriction`: a bundle restricted to the charts.
* `SatakeTheory.CoarseFunctor.Presentation.Restriction.hom`: the restriction of a map of bundles.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.Restriction.exists_hom_eq`,
  `SatakeTheory.CoarseFunctor.Presentation.Restriction.eq_of_hom_eq`: it is fully faithful.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian (IsBaseChange)
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (ChartFamily chartFamilies)

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- A choice of the restrictions of a bundle to the charts. -/
structure Restriction (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) where
  /-- The family on the two charts. -/
  family : TwoChartTorsor H C.toTwoChartCurve b.algebra
  /-- The map over the first chart. -/
  map₀ : family.P₀.torsor.tot ⟶ b.torsor.tot
  /-- The map over the second chart. -/
  map₁ : family.P₁.torsor.tot ⟶ b.torsor.tot
  /-- The family consists of the restrictions. -/
  isRealisation : IsRealisation b.torsor family map₀ map₁

/-- The restrictions of a bundle to the charts. -/
def restriction (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) : Restriction C b :=
  let h := exists_isRealisation_family C b.torsor
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

variable {C} {a b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
/-- A map of bundles is a base change along the map of spectra. -/
theorem isBaseChange_torsor (m : a ⟶ b) :
    BeilinsonDrinfeldGrassmannian.IsBaseChange b.torsor a.torsor (X ◁ algHomEquivSpec m.map.hom)
      m.torsor.hom :=
  ⟨m.torsor.isPullback, m.torsor.act_hom⟩

/-- The map of the restrictions given by a map of bundles. -/
theorem Restriction.existsUnique_hom (A : Restriction C a) (B : Restriction C b) (m : a ⟶ b) :
    ∃! φ : TwoChartTorsor.Hom m.map.hom A.family B.family,
      φ.hom₀.specMap ≫ A.map₀ = B.map₀ ≫ m.torsor.hom ∧
        φ.hom₁.specMap ≫ A.map₁ = B.map₁ ≫ m.torsor.hom :=
  A.isRealisation.existsUnique_hom B.isRealisation (isBaseChange_torsor m)

/-- The map of the restrictions given by a map of bundles. -/
def Restriction.hom (A : Restriction C a) (B : Restriction C b) (m : a ⟶ b) :
    TwoChartTorsor.Hom m.map.hom A.family B.family :=
  (A.existsUnique_hom B m).choose

/-- The map of the restrictions is the one compatible with the map of bundles. -/
theorem Restriction.hom_spec (A : Restriction C a) (B : Restriction C b) (m : a ⟶ b) :
    (A.hom B m).hom₀.specMap ≫ A.map₀ = B.map₀ ≫ m.torsor.hom ∧
      (A.hom B m).hom₁.specMap ≫ A.map₁ = B.map₁ ≫ m.torsor.hom :=
  (A.existsUnique_hom B m).choose_spec.1

/-- Every compatible map is the map of the restrictions. -/
theorem Restriction.eq_hom (A : Restriction C a) (B : Restriction C b) (m : a ⟶ b)
    {φ : TwoChartTorsor.Hom m.map.hom A.family B.family}
    (h₀ : φ.hom₀.specMap ≫ A.map₀ = B.map₀ ≫ m.torsor.hom)
    (h₁ : φ.hom₁.specMap ≫ A.map₁ = B.map₁ ≫ m.torsor.hom) : A.hom B m = φ :=
  (A.existsUnique_hom B m).unique (A.hom_spec B m) ⟨h₀, h₁⟩

/-- The map of the restrictions of the identity. -/
theorem Restriction.hom_id (A : Restriction C a) : A.hom A (𝟙 a) = .id A.family :=
  A.eq_hom A (𝟙 a)
    (((congrArg (· ≫ A.map₀) algHomEquivSpec_id).trans (Category.id_comp _)).trans
      (Category.comp_id A.map₀).symm)
    (((congrArg (· ≫ A.map₁) algHomEquivSpec_id).trans (Category.id_comp _)).trans
      (Category.comp_id A.map₁).symm)

/-- The map of the restrictions of a composite. -/
theorem Restriction.hom_comp (A : Restriction C a) (B : Restriction C b) (D : Restriction C d)
    (f : a ⟶ b) (g : b ⟶ d) : A.hom D (f ≫ g) = (B.hom D g).comp (A.hom B f) := by
  obtain ⟨f₀, f₁⟩ := A.hom_spec B f
  obtain ⟨g₀, g₁⟩ := B.hom_spec D g
  refine A.eq_hom D (f ≫ g) ?_ ?_
  · refine (congrArg (· ≫ A.map₀) (algHomEquivSpec_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f₀).trans ?_)
    exact (reassoc_of% g₀) f.torsor.hom
  · refine (congrArg (· ≫ A.map₁) (algHomEquivSpec_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f₁).trans ?_)
    exact (reassoc_of% g₁) f.torsor.hom

/-- Each map of restrictions comes from a map of bundles. -/
theorem Restriction.exists_hom_eq (A : Restriction C a) (B : Restriction C b)
    {f : a.algebra ⟶ b.algebra} (φ : TwoChartTorsor.Hom f.hom A.family B.family) :
    ∃ t, A.hom B ⟨f, t⟩ = φ := by
  obtain ⟨u, ⟨hu, h₀, h₁⟩, -⟩ := A.isRealisation.existsUnique_map B.isRealisation φ
  exact ⟨⟨u, hu.isPullback, hu.act⟩, A.eq_hom B _ h₀.symm h₁.symm⟩

/-- Maps of bundles with equal maps of restrictions are equal. -/
theorem Restriction.eq_of_hom_eq (A : Restriction C a) (B : Restriction C b)
    {f : a.algebra ⟶ b.algebra} {t t' : SchemeTorsor.MapOver _ b.torsor a.torsor}
    (h : A.hom B ⟨f, t⟩ = A.hom B ⟨f, t'⟩) : (⟨f, t⟩ : a ⟶ b) = ⟨f, t'⟩ := by
  obtain ⟨h₀, h₁⟩ := A.hom_spec B ⟨f, t⟩
  obtain ⟨h₀', h₁'⟩ := A.hom_spec B ⟨f, t'⟩
  rw [← h] at h₀' h₁'
  exact BunPoint.Hom.ext rfl
    ((A.isRealisation.existsUnique_map B.isRealisation (A.hom B ⟨f, t⟩)).unique
      ⟨isBaseChange_torsor ⟨f, t⟩, h₀.symm, h₁.symm⟩
      ⟨isBaseChange_torsor ⟨f, t'⟩, h₀'.symm, h₁'.symm⟩)

end SatakeTheory.CoarseFunctor.Presentation

end
