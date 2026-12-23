/-
Segal diagrams with one object as monoidal bicategories.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Algebraic
import Canon.Lemmas.StatementNotions.Tricategory.Indiscrete
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Segal diagrams with one object are monoidal bicategories

A tricategory in Segal form has an equivalent algebraic form whose identities are constant
pseudofunctors. With one object, this is a monoidal bicategory.

* `RefinedNotions.SegalForm.exists_monoidalBicategory`: for every Segal diagram with one object there
  is a monoidal bicategory with an equivalence from the diagram to it.
-/

universe w v u uO w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie LabelledSimplex
open AlgebraicTricategory (pt)
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

section Point

variable {H : Type u} [Bicategory.{w, v} H] (J : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ H)

/-- The values on 2-cells are identities. -/
theorem map₂_point (η : 𝟙 pt ⟶ 𝟙 pt) : J.map₂ η = 𝟙 (J.map (𝟙 pt)) := by
  rw [Subsingleton.elim η (𝟙 (𝟙 pt)), J.map₂_id]

/-- The comparison with composites is determined by the comparison with the identity. -/
theorem mapComp_point : (J.mapComp (𝟙 pt) (𝟙 pt)).hom =
    (λ_ (J.map (𝟙 pt))).inv ≫ (J.mapId pt).inv ▷ J.map (𝟙 pt) := by
  have h : (J.mapComp (𝟙 pt) (𝟙 pt)).hom ≫ (J.mapId pt).hom ▷ J.map (𝟙 pt) ≫
      (λ_ (J.map (𝟙 pt))).hom = 𝟙 (J.map (𝟙 pt)) :=
    (J.map₂_left_unitor (𝟙 pt)).symm.trans (map₂_point J _)
  rw [← cancel_mono ((J.mapId pt).hom ▷ J.map (𝟙 pt) ≫ (λ_ (J.map (𝟙 pt))).hom)]
  refine h.trans ?_
  simp
  rfl

/-- The transformation to a pseudofunctor out of the terminal bicategory from the constant one at
its value; its components are identities. -/
def ofConstant : Pseudofunctor.constPt (J.obj pt) ⟶ J where
  app _ := 𝟙 (J.obj pt)
  naturality _ := whiskerLeftIso (𝟙 (J.obj pt)) (J.mapId pt).symm
  naturality_naturality {a b f g} η := by
    have h (x : 𝟙 (J.obj pt) ≫ 𝟙 (J.obj pt) ⟶ 𝟙 (J.obj pt) ≫ J.map (𝟙 pt))
        (y : J.map (𝟙 pt) ⟶ J.map (𝟙 pt)) (hy : y = 𝟙 _) :
        𝟙 (𝟙 (J.obj pt)) ▷ 𝟙 (J.obj pt) ≫ x = x ≫ 𝟙 (J.obj pt) ◁ y := by
      simp [hy]
    exact h (𝟙 (J.obj pt) ◁ (J.mapId pt).inv) (J.map₂ η) (map₂_point J η)
  naturality_id a := by
    change 𝟙 (J.obj pt) ◁ (J.mapId pt).inv ≫ 𝟙 (J.obj pt) ◁ (J.mapId pt).hom =
      𝟙 (𝟙 (J.obj pt)) ▷ 𝟙 (J.obj pt) ≫ (λ_ (𝟙 (J.obj pt))).hom ≫ (ρ_ (𝟙 (J.obj pt))).inv
    simp [unitors_equal]
  naturality_comp {a b c} f g := by
    change 𝟙 (J.obj pt) ◁ (J.mapId pt).inv ≫ 𝟙 (J.obj pt) ◁ (J.mapComp (𝟙 pt) (𝟙 pt)).hom =
      (ρ_ (𝟙 (J.obj pt))).inv ▷ 𝟙 (J.obj pt) ≫ (α_ _ _ _).hom ≫
        𝟙 (J.obj pt) ◁ 𝟙 (J.obj pt) ◁ (J.mapId pt).inv ≫ (α_ _ _ _).inv ≫
          (𝟙 (J.obj pt) ◁ (J.mapId pt).inv) ▷ J.map (𝟙 pt) ≫ (α_ _ _ _).hom
    rw [mapComp_point]
    generalize (J.mapId pt).inv = t
    bicategory

end Point

section Copies

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
  [Bicategory.{w₂, v₂} C]

/-- Adjoint equivalences out of a copy of a pseudofunctor come from adjoint equivalences out of the
pseudofunctor. -/
theorem copyEquivalence_surjective {F G : B ⥤ᵖ C} {mapId' : ∀ a : B, F.map (𝟙 a) ≅ 𝟙 (F.obj a)}
    {mapComp' : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), F.map (f ≫ g) ≅ F.map f ≫ F.map g}
    (hId : ∀ a, mapId' a = F.mapId a)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), mapComp' f g = F.mapComp f g) :
    Function.Surjective (Pseudofunctor.copyEquivalence (G := G) hId hComp) := by
  obtain rfl : mapId' = F.mapId := funext hId
  obtain rfl : @mapComp' = @F.mapComp := by
    funext a b c f g
    exact hComp f g
  exact Function.surjective_id

/-- Every adjoint equivalence out of `throughLeft T x` comes from one out of `y ↦ T (x, y)`. -/
theorem constantLeft_surjective {T : A × B ⥤ᵖ C} {x : A} {G : B ⥤ᵖ C} :
    Function.Surjective (constantLeft (T := T) (x := x) (G := G)) :=
  copyEquivalence_surjective (throughLeft_mapId T x) (throughLeft_mapComp T x)

/-- Every adjoint equivalence out of `throughRight T x` comes from one out of `y ↦ T (y, x)`. -/
theorem constantRight_surjective {T : B × A ⥤ᵖ C} {x : A} {G : B ⥤ᵖ C} :
    Function.Surjective (constantRight (T := T) (x := x) (G := G)) :=
  copyEquivalence_surjective (throughRight_mapId T x) (throughRight_mapComp T x)

end Copies

/-- A tricategory with one object whose identity is a constant pseudofunctor is a monoidal
bicategory. -/
theorem exists_eq_indiscreteTricategory (𝒯 : AlgebraicTricategory.{w, v, u, 0})
    (h𝒯 : 𝒯.Obj = PUnit) (hid : ∀ a, ∃ x, 𝒯.id a = Pseudofunctor.constPt x) :
    ∃ (B : Type u) (_ : Bicategory.{w, v} B) (M : MonoidalBicategory B),
      𝒯 = indiscreteTricategory PUnit M := by
  obtain ⟨Obj, Hom, comp, id, assoc, l, r, π, hπ, μ, hμ, lam, hlam, ρ, hρ, ha, hu⟩ := 𝒯
  dsimp only at h𝒯 hid
  subst h𝒯
  choose x hx using hid
  obtain rfl : id = fun a => Pseudofunctor.constPt (x a) := funext hx
  choose l' hl using fun a b => constantLeft_surjective (l a b)
  obtain rfl : (fun a b => constantLeft (l' a b)) = l := funext₂ hl
  choose r' hr using fun a b => constantRight_surjective (r a b)
  obtain rfl : (fun a b => constantRight (r' a b)) = r := funext₂ hr
  exact ⟨Hom PUnit.unit PUnit.unit, inferInstance,
    { tensor := comp _ _ _
      associator := assoc _ _ _ _
      pentagonator := ⟨π, hπ⟩
      associahedron := fun A B C D E => ha A B C D E
      tensorUnit := ⟨x _, l' _ _, r' _ _⟩
      twoUnitors := TwoUnitors.ofInverse lam hlam μ hμ ρ hρ
      unitPrism₂ := fun A C D => hu.1 A C D
      unitPrism₃ := fun A A' D => hu.2 A A' D }, rfl⟩

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}

/-- The identities of a Segal diagram can be chosen as constant pseudofunctors. -/
theorem exists_constant_identity (hD : IsSegal D) :
    ∃ (x : ∀ a : O, Arrow D a a)
      (ι : ∀ a, identityOf (fun a => Pseudofunctor.constPt (x a)) (D.obj (op (point a))) a ⟶
        arrow D (point a) 0 0),
      ∀ a τ, Bicategory.IsEquivalence ((ι a).app τ) := by
  obtain ⟨id, ι, hι⟩ := exists_identity hD
  exact ⟨fun a => (id a).obj pt, fun a => (ofConstant (id a)).preWhisker _ ≫ ι a,
    fun a τ => IsEquivalence.comp (IsEquivalence.id _) (hι a τ)⟩

/-- A Segal diagram has an algebraic form whose identities are constant pseudofunctors. -/
theorem exists_constant_isTriequivalence (hD : IsSegal D) :
    ∃ (𝒯 : AlgebraicTricategory.{w, v, u, uO}) (E : Trifunctor D 𝒯), E.IsTriequivalence ∧
      𝒯.Obj = O ∧ ∀ a, ∃ x, 𝒯.id a = Pseudofunctor.constPt x := by
  obtain ⟨comp, χ₀, hχ₀⟩ := exists_composition hD
  obtain ⟨x, ι₀, hι₀⟩ := exists_constant_identity hD
  obtain ⟨χ, hχ, χ_restrict⟩ := exists_composites χ₀ hχ₀
  obtain ⟨ι, hι, ι_restrict⟩ := exists_units ι₀ hι₀
  obtain ⟨associator, ω₀, hω₀⟩ := exists_associator χ hD hχ
  obtain ⟨leftUnitor, γ₀, hγ₀⟩ := exists_leftUnitor χ ι hχ hι
  obtain ⟨rightUnitor, δ₀, hδ₀⟩ := exists_rightUnitor χ ι hχ hι
  obtain ⟨ω, hω, ω_restrict⟩ := exists_assocCells associator χ_restrict ω₀ hω₀
  obtain ⟨γ, hγ, γ_restrict⟩ := exists_leftCells leftUnitor χ_restrict ι_restrict γ₀ hγ₀
  obtain ⟨δ, hδ, δ_restrict⟩ := exists_rightCells rightUnitor χ_restrict ι_restrict δ₀ hδ₀
  let T : TricategoryData D := ⟨comp, _, associator, leftUnitor, rightUnitor, χ, hχ, χ_restrict, ι,
    hι, ι_restrict, ω, hω, ω_restrict, γ, hγ, γ_restrict, δ, hδ, δ_restrict⟩
  obtain ⟨π, hπ⟩ := T.exists_pentagonator hD
  obtain ⟨μ, hμ⟩ := T.exists_middleUnit hD
  obtain ⟨ℓ, hℓ⟩ := T.exists_leftUnit hD
  obtain ⟨ρ, hρ⟩ := T.exists_rightUnit hD
  exact ⟨_, T.trifunctor hD hπ hμ hℓ hρ,
    TricategoryData.isTriequivalence_trifunctor hD hπ hμ hℓ hρ, rfl, fun a => ⟨x a, rfl⟩⟩

/-- **A Segal diagram with one object is a monoidal bicategory**: there are a monoidal bicategory
and an equivalence of tricategories from the diagram to it. -/
theorem exists_monoidalBicategory {D : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ Bicat.{w, v, u}}
    (hD : IsSegal D) :
    ∃ (B : Type u) (_ : Bicategory.{w, v} B) (M : MonoidalBicategory B)
      (E : Trifunctor D (indiscreteTricategory PUnit.{1} M)), E.IsTriequivalence := by
  obtain ⟨𝒯, E, hE, h𝒯, hid⟩ := exists_constant_isTriequivalence hD
  obtain ⟨B, _, M, rfl⟩ := exists_eq_indiscreteTricategory 𝒯 h𝒯 hid
  exact ⟨B, _, M, E, hE⟩

end RefinedNotions.SegalForm
