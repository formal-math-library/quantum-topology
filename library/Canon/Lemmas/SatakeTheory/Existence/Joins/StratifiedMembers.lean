import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions
import Canon.Lemmas.SatakeTheory.Existence.Joins.Stratified
import Canon.Lemmas.SatakeTheory.Existence.StratumMaps

/-!
# Restrictions of tuples and of their colours

Let a functor on the tuples with separate labels have families as values: its value at a tuple is
the family of its values at the colours.  Then a map of stratified objects respects all restrictions
if it respects those that start with one position.

## Main definitions and results

* `SatakeTheory.IsExteriorFunctor P K`: the values of `K` are families.
* `SatakeTheory.StratifiedObject.isMap_of_colours`.
* `SatakeTheory.StratifiedObject.exists_isMap_of_members`: maps from their members.
-/

universe w v u

open CategoryTheory LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {K : SeparateTuple.{w} ⥤ 𝒳}

/-- One of the colours of a tuple with separate labels. -/
abbrev separateColour (U : SeparateTuple.{w}) (b : Fin U.obj.index.card) :
    SeparateTuple.{w} :=
  ⟨single (U.obj.colour b), fun _ => U.property b⟩

/-- Steps with one label have separate labels. -/
abbrev separateSteps (m : ℕ) : SeparateTuple.{w} :=
  ⟨steps m, fun _ => Setoid.ext fun _ _ =>
    iff_of_true trivial (Subsingleton.elim (α := Fin 1) _ _)⟩

variable (P K) in
/-- A functor on the tuples with separate labels whose values are the families of their members. -/
structure IsExteriorFunctor : Prop where
  /-- It is a functor over the operators. -/
  isHomLift_map {U V : SeparateTuple.{w}} (g : U ⟶ V) :
    P.IsHomLift g.hom (K.map g)
  /-- Values at tuples have the values at their colours as members. -/
  isStronglyCocartesian_map (U : SeparateTuple.{w}) (b : Fin U.obj.index.card) :
    P.IsStronglyCocartesian (positionMap U.obj b)
      (K.map (ObjectProperty.homMk (Y := separateColour U b) (positionMap U.obj b)))
  /-- Values at some of several steps are their universal images. -/
  isStronglyCocartesian_select {p q : ℕ} (g : Fin q ↪ Fin p) :
    P.IsStronglyCocartesian (selectSteps g)
      (K.map (ObjectProperty.homMk (X := separateSteps p) (Y := separateSteps q) (selectSteps g)))

theorem IsExteriorFunctor.obj_eq (hK : IsExteriorFunctor P K)
    (U : SeparateTuple.{w}) : P.obj (K.obj U) = U.obj :=
  have : P.IsHomLift ((ObjectProperty.ι IsSeparate).map (𝟙 U)) (K.map (𝟙 U)) :=
    hK.isHomLift_map (𝟙 U)
  IsHomLift.domain_eq P ((ObjectProperty.ι IsSeparate).map (𝟙 U)) (K.map (𝟙 U))

variable {X Y : FactorisationOperad.{w}} {A : StratifiedObject P K X} {B : StratifiedObject P K Y}

namespace StratifiedObject

/-- Restrictions to a tuple are known from its positions. -/
theorem comp_restrict_of_positions (hP : HasMembers P) (hK : IsExteriorFunctor P K) {f : X ⟶ Y}
    {φ : A.obj ⟶ B.obj} [P.IsHomLift f φ] {U : SeparateTuple.{w}}
    (r : Y ⟶ U.obj) (h : ∀ b, φ ≫ B.restrict (U := separateColour U b) (r ≫ positionMap U.obj b) =
      A.restrict (U := separateColour U b) (f ≫ r ≫ positionMap U.obj b)) :
    φ ≫ B.restrict r = A.restrict (f ≫ r) := by
  have := B.isHomLift_restrict r
  have := A.isHomLift_restrict (f ≫ r)
  have hpos : ∀ b, P.IsHomLift ((f ≫ r) ≫ positionMap U.obj b)
      (A.restrict (U := separateColour U b) (f ≫ r ≫ positionMap U.obj b)) := fun b => by
    rw [Category.assoc]
    exact A.isHomLift_restrict (U := separateColour U b) _
  refine (hP (f ≫ r) (IsHomLift.domain_eq P f φ) (IsHomLift.codomain_eq P r (B.restrict r)) _
    (hK.isStronglyCocartesian_map U) _ hpos).unique ⟨inferInstance, fun b => ?_⟩
      ⟨inferInstance, fun b => ?_⟩
  · rw [Category.assoc, B.restrict_map]
    exact h b
  · exact (A.restrict_map _ _).trans (congrArg _ (Category.assoc _ _ _))

/-- **Maps respect all restrictions** if they respect those that start with one position. -/
theorem isMap_of_colours (hP : HasMembers P) (hK : IsExteriorFunctor P K) {f : X ⟶ Y}
    {φ : A.obj ⟶ B.obj} [P.IsHomLift f φ]
    (h : ∀ (b : Fin Y.index.card) (U : SeparateTuple.{w})
      (s : single (Y.colour b) ⟶ U.obj),
      φ ≫ B.restrict (positionMap Y b ≫ s) = A.restrict (f ≫ positionMap Y b ≫ s)) :
    IsMap A B f φ where
  isHomLift := inferInstance
  comp_restrict {U} r := by
    refine comp_restrict_of_positions hP hK r fun b => ?_
    obtain ⟨V, f', g, e, hf, hg⟩ := exists_unary_separate (r ≫ positionMap U.obj b)
      (c := (0 : Fin 1)) ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, U.property b⟩
    let V' : SeparateTuple.{w} := ⟨V, hg.cluster_eq⟩
    have key : φ ≫ B.restrict (U := V') f' = A.restrict (U := V') (f ≫ f') := by
      refine comp_restrict_of_positions hP hK (U := V') f' fun c => ?_
      obtain ⟨a, -, ha⟩ := hf.existsUnique c
      have hb : ∀ a' c', (f' ≫ positionMap V c).index a' = some c' → a' = a := fun a' c' h => by
        obtain ⟨x, hx, hx'⟩ := exists_of_comp_eq_some h
        exact ha a' (hx.trans (congrArg some (eq_of_positionIndex hx')))
      exact positionMap_comp_ofPosition (f' ≫ positionMap V c) hb ▸ h a (separateColour V' c) _
    rw [← e]
    have eB := B.restrict_map (U := V') (V := separateColour U b) f' (ObjectProperty.homMk g)
    have eA := A.restrict_map (U := V') (V := separateColour U b) (f ≫ f') (ObjectProperty.homMk g)
    calc φ ≫ B.restrict (U := separateColour U b) (f' ≫ g)
        = φ ≫ B.restrict (U := V') f' ≫ K.map (ObjectProperty.homMk g) := congrArg (φ ≫ ·) eB.symm
      _ = A.restrict (U := V') (f ≫ f') ≫ K.map (ObjectProperty.homMk g) := by
          rw [← Category.assoc, key]
      _ = _ := eA.trans (congrArg _ (Category.assoc _ _ _))

/-- **Maps from their members**: a map over each position that respects restrictions. -/
theorem exists_isMap_of_members (hP : HasMembers P) (hK : IsExteriorFunctor P K) {f : X ⟶ Y}
    (hA : P.obj A.obj = X) (hB : P.obj B.obj = Y) {F : Fin Y.index.card → 𝒳}
    {μ : ∀ b, B.obj ⟶ F b} (hμ : ∀ b, P.IsStronglyCocartesian (positionMap Y b) (μ b))
    {φ : ∀ b, A.obj ⟶ F b} (hφ : ∀ b, P.IsHomLift (f ≫ positionMap Y b) (φ b))
    (h : ∀ (b : Fin Y.index.card) (U : SeparateTuple.{w})
      (s : single (Y.colour b) ⟶ U.obj) (κ : F b ⟶ K.obj U), P.IsHomLift s κ →
      μ b ≫ κ = B.restrict (positionMap Y b ≫ s) →
        φ b ≫ κ = A.restrict (f ≫ positionMap Y b ≫ s)) :
    ∃ θ, IsMap A B f θ := by
  obtain ⟨θ, ⟨hθ, hm⟩, -⟩ := hP f hA hB μ hμ φ hφ
  refine ⟨θ, isMap_of_colours hP hK fun b U s => ?_⟩
  have := B.isHomLift_restrict (positionMap Y b ≫ s)
  have := hμ b
  obtain ⟨κ, ⟨hκ, e⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P
    (positionMap Y b) (μ b) s _ rfl (B.restrict (positionMap Y b ≫ s))
  rw [← e, ← Category.assoc, hm]
  exact h b U s κ hκ e

end StratifiedObject

end SatakeTheory
