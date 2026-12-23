import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryExact
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Equivalences between stable subcategories

A triangulated subcategory of the homotopy category of a stable infinity-category spans a stable
full subcategory.  A functor that preserves colimits restricts to an equivalence between two full
subcategories as soon as it does so on homotopy categories.

## Main results

* `SatakeTheory.StableHomotopy.exists_isEquivalence_fullSubcomplex`
-/

universe w u

open CategoryTheory Limits Pretriangulated Opposite Simplicial SSet InfinityCat MonoidalCategory

noncomputable section

namespace SatakeTheory.StableHomotopy

variable {C D : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D}

/-- A pullback square with a zero corner gives a triangle on the other corners. -/
theorem exists_distTriang (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hp : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ T ∈ distTriang (StableHomotopy hC),
      T.obj₁ = hoObj (z.app _ (unitSquareVertex 0 0)) ∧
      T.obj₂ = hoObj (z.app _ (unitSquareVertex 1 0)) ∧
      T.obj₃ = hoObj (z.app _ (unitSquareVertex 1 1)) := by
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hC.quasicategory
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨p, q, r, hT⟩ := exists_distTriang_of_isPullbackSquare hC (fun _ => Iff.rfl) _ _ hz hp
  exact ⟨_, hT, rfl, rfl, rfl⟩

variable (Q : ObjectProperty (StableHomotopy hC)) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

/-- A triangulated subcategory of the homotopy category spans a stable full subcategory, with exact
inclusion. -/
theorem isStableCategory_fullSubcomplex {P : Set (C _⦋0⦌)}
    (hP : ∀ x, x ∈ P ↔ Q (hoObj x)) :
    IsStableCategory (InfinityCat.fullSubcomplex C P : SSet.{u}) ∧
      SSet.IsRightExact (InfinityCat.fullSubcomplex C P).ι := by
  have hiso : ∀ {x y : C _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ P → y ∈ P := fun e hx =>
    (hP _).2 (Q.prop_of_iso e ((hP _).1 hx))
  have := hC.quasicategory
  have h₀ : ∃ v ∈ P, IsZeroVertex C v := by
    obtain ⟨v, hv⟩ := hC.exists_zero
    exact ⟨v, (hP v).2 (Q.prop_of_isZero (isZero_hoObj hv)), hv⟩
  have hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ P → z.app _ (unitSquareVertex 1 0) ∈ P →
      z.app _ (unitSquareVertex 1 1) ∈ P := fun z hz h h0 h1 => by
    obtain ⟨T, hT, e₁, e₂, e₃⟩ := exists_distTriang (hC := hC) z hz
      ((isPullbackSquare_iff_isPushoutSquare hC z hz).2 h)
    refine (hP _).2 (e₃ ▸ Q.ext_of_isTriangulatedClosed₃ T hT ?_ ?_)
    · exact e₁ ▸ (hP _).1 h0
    · exact e₂ ▸ (hP _).1 h1
  have hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ P → z.app _ (unitSquareVertex 1 1) ∈ P →
      z.app _ (unitSquareVertex 0 0) ∈ P := fun z hz h h1 h2 => by
    obtain ⟨T, hT, e₁, e₂, e₃⟩ := exists_distTriang (hC := hC) z hz h
    refine (hP _).2 (e₁ ▸ Q.ext_of_isTriangulatedClosed₁ T hT ?_ ?_)
    · exact e₂ ▸ (hP _).1 h1
    · exact e₃ ▸ (hP _).1 h2
  exact ⟨InfinityCat.isStableCategory_fullSubcomplex hC h₀ hiso hcof hfib,
    (isExact_fullSubcomplex_ι hC h₀ hiso hcof hfib).1⟩

/-- **A right exact functor restricts to an equivalence** between a stable subcategory and a full
subcategory as soon as it is bijective on the maps of the homotopy category and reaches all
objects. -/
theorem exists_isEquivalence_fullSubcomplex {c : C ⟶ D} (hc : SSet.IsRightExact c)
    {P : Set (C _⦋0⦌)} (hP : ∀ x, x ∈ P ↔ Q (hoObj x)) {R : Set (D _⦋0⦌)}
    (hR : ∀ x ∈ P, c.app _ x ∈ R)
    (hff : ∀ x ∈ P, ∀ y ∈ P, Function.Bijective ((map hC hD c).map :
      ((hoObj x : StableHomotopy hC) ⟶ hoObj y) → _))
    (hs : ∀ r ∈ R, ∃ x ∈ P, Nonempty ((hoObj (c.app _ x) : StableHomotopy hD) ≅ hoObj r)) :
    ∃ f : (InfinityCat.fullSubcomplex C P : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex D R : SSet.{u}),
      f ≫ (InfinityCat.fullSubcomplex D R).ι = (InfinityCat.fullSubcomplex C P).ι ≫ c ∧
        InfinityCat.IsEquivalence f := by
  obtain ⟨hS, hι⟩ := isStableCategory_fullSubcomplex Q hP
  have := hD.quasicategory
  have := hC.quasicategory
  have := hS.quasicategory
  let f : (InfinityCat.fullSubcomplex C P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex D R : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex C P).ι ≫ c) (by
      rintro d _ ⟨x, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      exact hR _ (x.2 v))
  have hf : f ≫ (InfinityCat.fullSubcomplex D R).ι = (InfinityCat.fullSubcomplex C P).ι ≫ c :=
    Subcomplex.lift_ι _ _
  refine ⟨f, hf, ?_⟩
  let F : hoFunctor.obj (InfinityCat.fullSubcomplex C P : SSet.{u}) ⥤
      hoFunctor.obj (InfinityCat.fullSubcomplex D R : SSet.{u}) := (hoFunctor.map f).toFunctor
  let i : hoFunctor.obj (InfinityCat.fullSubcomplex C P : SSet.{u}) ⥤ hoFunctor.obj C :=
    (hoFunctor.map (InfinityCat.fullSubcomplex C P).ι).toFunctor
  let j : hoFunctor.obj (InfinityCat.fullSubcomplex D R : SSet.{u}) ⥤ hoFunctor.obj D :=
    (hoFunctor.map (InfinityCat.fullSubcomplex D R).ι).toFunctor
  let G : hoFunctor.obj C ⥤ hoFunctor.obj D := (hoFunctor.map c).toFunctor
  have hFj : F ⋙ j = i ⋙ G := by
    have := congrArg (fun φ => (hoFunctor.map φ).toFunctor) hf
    simp only [Functor.map_comp, Cat.Hom.comp_toFunctor] at this
    exact this
  have hj (a b) : Function.Bijective (j.map : (a ⟶ b) → _) := by
    obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    exact bijective_map_ι_fullSubcomplex a b
  have hi (a b) : Function.Bijective ((i ⋙ G).map : (a ⟶ b) → _) := by
    obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    exact (hff a.1 ((vertex_mem_fullSubcomplex_iff _).1 a.2) b.1
      ((vertex_mem_fullSubcomplex_iff _).1 b.2)).comp (bijective_map_ι_fullSubcomplex a b)
  have : j.Faithful := ⟨fun h => (hj _ _).1 h⟩
  have : j.Full := ⟨fun m => (hj _ _).2 m⟩
  have h₁ : (F ⋙ j).Faithful := hFj ▸ ⟨fun h => (hi _ _).1 h⟩
  have h₂ : (F ⋙ j).Full := hFj ▸ ⟨fun m => (hi _ _).2 m⟩
  have : F.Faithful := Functor.Faithful.of_comp F j
  have : F.Full := Functor.Full.of_comp_faithful F j
  have : F.EssSurj := ⟨fun b => by
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨x, hx, ⟨e⟩⟩ := hs b.1 ((vertex_mem_fullSubcomplex_iff _).1 b.2)
    exact ⟨Truncated.HomotopyCategory.mk ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩,
      ⟨j.preimageIso e⟩⟩⟩
  exact isEquivalence_of_homotopyCategory (C := ⟨_, hS.quasicategory⟩)
    (D := ⟨_, quasicategory_fullSubcomplex R⟩) (ObjectProperty.homMk f)
    (fun n => hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hS) _)
    (fun n h x hh => isColimitCocone_of_comp_fullSubcomplex_ι _ _ (by
      have := (isRightExact_iff_isColimitCocone _).1 hc _ _ _
        ((isRightExact_iff_isColimitCocone _).1 hι _ _ _ hh)
      rwa [Category.assoc, ← hf, ← Category.assoc] at this)) (show F.IsEquivalence from {})

end SatakeTheory.StableHomotopy

end
