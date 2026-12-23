import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataTwist
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.ValueComparison

/-!
# Values of all colours under a map of embedded families

Let a map between two families agree with their maps to the sections of colours, and let it carry
the value of the trivial colour in the first family to that in the second one.  Then it does so for
every colour, and is bijective on the morphisms out of these values: a colour acts as itself on the
value of the trivial one.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main results

* `SatakeTheory.ColourEmbedding.nonempty_value_iso`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory CategoryTheory.SegalAction
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.ColourEmbedding

open LabelledOperator

variable {R E₁ E₂ : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {q₁ : E₁ ⟶ nerve PlainOperator.{w}} {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂)

/-- **Values of colours under a map of families**: let colours over `T` give the colours `V₀` when
those beside the module are forgotten and the colours `V` along an operation `f`.  If the values of
`V₀` correspond and have commuting endomorphisms, the values of `V` correspond, and the map is
bijective on the morphisms out of them. -/
theorem nonempty_value_iso (hr : IsCoCartesianFibration r)
    (hq₁ : IsCoCartesianFibration q₁) (hq₂ : IsCoCartesianFibration q₂)
    (hcol₁ : col₁ ≫ r = q₁ ≫ nerveMap PlainOperator.colours)
    (hcol₂ : col₂ ≫ r = q₂ ≫ nerveMap PlainOperator.colours)
    (hcc₁ : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge r (col₁.app _ e))
    (hcc₂ : ∀ e, IsCoCartesianEdge q₂ e → IsCoCartesianEdge r (col₂.app _ e))
    (hid₁ : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q₁ (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q₁ (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol₁ _) F))
    (hid₂ : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q₂ (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q₂ (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol₂ _) F))
    (hR : ∀ X : LabelledOperator.{w},
      ∃ (T : (fibre r (nerveEquiv.symm (colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T'))
    {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (h : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y₂.map) Y₁.map)
    {T Z : LabelledOperator.{w}}
    {K : SSet.{w}} {a : K ⟶ fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm T)}
    {V₀ : K ⟶ fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm T.moduleAlone)}
    (hV₀ : Carries (pullback.snd r (nerveMap colours)) T.toModuleAlone a V₀) {f : T ⟶ Z}
    {V : K ⟶ fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm Z)}
    (hV : Carries (pullback.snd r (nerveMap colours)) f a V) {l : K _⦋0⦌}
    -- the two colours at one place
    {U₀ : (fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm T.moduleAlone) : SSet) _⦋0⦌}
    (hU₀ : V₀.app _ l = U₀)
    {U : (fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm Z) : SSet.{w}) _⦋0⦌}
    (hU : V.app _ l = U)
    (i : (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).obj
        ((mapHo (fibreMap Y₁.orbit Y₁.orbit_comp _)).obj (HomotopyCategory.mk U₀)) ≅
      (mapHo (fibreMap Y₂.orbit Y₂.orbit_comp _)).obj (HomotopyCategory.mk U₀))
    (hi : ∀ f g : (mapHo (fibreMap Y₂.orbit Y₂.orbit_comp _)).obj (HomotopyCategory.mk U₀) ⟶
      (mapHo (fibreMap Y₂.orbit Y₂.orbit_comp _)).obj (HomotopyCategory.mk U₀), f ≫ g = g ≫ f) :
    Nonempty ((mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).obj
        ((mapHo (fibreMap Y₁.orbit Y₁.orbit_comp _)).obj (HomotopyCategory.mk U)) ≅
      (mapHo (fibreMap Y₂.orbit Y₂.orbit_comp _)).obj (HomotopyCategory.mk U)) ∧
    ∀ z, Function.Bijective fun g :
      (mapHo (fibreMap Y₁.orbit Y₁.orbit_comp _)).obj (HomotopyCategory.mk U) ⟶ z =>
        (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).map g := by
  subst hU₀ hU
  have hpR : IsCoCartesianFibration (pullback.snd r (nerveMap colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have h₁ : IsCoCartesianFibration (pullback.snd q₁ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₁
  have h₂ : IsCoCartesianFibration (pullback.snd q₂ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₂
  have := hpR.1
  have := h₁.1
  have := h₂.1
  have := quasicategory_of_innerFibration (pullback.snd r (nerveMap colours))
  have := quasicategory_of_innerFibration (pullback.snd q₁ (nerveMap relabel))
  have := quasicategory_of_innerFibration (pullback.snd q₂ (nerveMap relabel))
  obtain ⟨w, hw₀, hw⟩ := exists_valueComparison Y₁ Y₂ hr hq₁ hq₂
    (fun X => Y₁.keeps_toLabelled hq₁ hr hcol₁ hcc₁ hid₁ hR X)
    (fun X => Y₂.keeps_toLabelled hq₂ hr hcol₂ hcc₂ hid₂ hR X) hΦ hc h
  obtain ⟨φ, hφ⟩ := hV.exists_isStronglyCocartesian l
  obtain ⟨ψ, hψ⟩ := hV₀.exists_isStronglyCocartesian l
  -- values in a fibre
  have key {S : LabelledOperator.{w}}
      (U : (fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌) :
      ∃ m : (mapHo (fibreMap Y₂.orbit Y₂.orbit_comp _)).obj (HomotopyCategory.mk U) ⟶
        (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).obj
          ((mapHo (fibreMap Y₁.orbit Y₁.orbit_comp _)).obj (HomotopyCategory.mk U)),
        (∀ z, Function.Bijective fun g => m ≫
          (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).map g (Y := z)) ∧
        (IsIso m ↔ IsIso (w.app (HomotopyCategory.mk U.1))) := by
    have hU : (indexFunctor (pullback.snd r (nerveMap colours))).obj (HomotopyCategory.mk U.1) =
        S := (congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 U.2)).trans
      (Equiv.apply_symm_apply _ _)
    have e : mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) (nerveEquiv.symm S)) ⋙
        fibreHo (pullback.snd q₂ (nerveMap relabel)) S =
          fibreHo (pullback.snd q₁ (nerveMap relabel)) S ⋙ mapHo (relabelledMap Φ hΦ) :=
      (mapHo_comp _ _).symm.trans ((congrArg mapHo (Subcomplex.lift_ι _ _)).trans (mapHo_comp _ _))
    have hw₁ := hw₀ (HomotopyCategory.mk U.1)
    rw [hU] at hw₁
    exact Functor.IsFibreModel.exists_universal
      (isFibreModel_fibreHo (p := pullback.snd q₁ (nerveMap relabel)) S)
      (isFibreModel_fibreHo (p := pullback.snd q₂ (nerveMap relabel)) S)
      (Φ := mapHo (relabelledMap Φ hΦ)) (by rw [mapHo_comp_indexFunctor, relabelledMap_snd])
      e
      (a := (mapHo (fibreMap Y₁.orbit Y₁.orbit_comp _)).obj (HomotopyCategory.mk U))
      (b := (mapHo (fibreMap Y₂.orbit Y₂.orbit_comp _)).obj (HomotopyCategory.mk U))
      (w := w.app (HomotopyCategory.mk U.1)) hw₁ (hw (HomotopyCategory.mk U.1))
  -- the trivial colour
  obtain ⟨m₀, hm₀, hm₀'⟩ := key (V₀.app _ l)
  have h₃ := isIso_comparison_of_toModuleAlone Y₁ Y₂ hr hq₁ hq₂ hcol₁ hcol₂
    (isTensored_besideColours hq₁ hr hcol₁ hcc₁ hid₁ T)
    (isTensored_besideColours hq₂ hr hcol₂ hcc₂ hid₂ T) hΦ hc
    (areNaturallyEquivalentOver_colours hr hcol₁ hcol₂ hcc₁ hcc₂ Y₁ Y₂ h) hw₀ hw ψ hψ
    (hm₀'.1 (Functor.isIso_of_universal_of_comm (hm₀ _).2 i hi))
  -- the colour
  obtain ⟨m, hm, hm'⟩ := key (V.app _ l)
  have hx : (indexFunctor (pullback.snd r (nerveMap colours))).obj
      (HomotopyCategory.mk (a.app _ l).1) = T := IsHomLift.domain_eq _ f φ
  have hy : (indexFunctor (pullback.snd r (nerveMap colours))).obj
      (HomotopyCategory.mk (V.app _ l).1) = Z := IsHomLift.codomain_eq _ f φ
  have hwx := hw₀ (HomotopyCategory.mk (a.app _ l).1)
  have hwy := hw₀ (HomotopyCategory.mk (V.app _ l).1)
  rw [hx] at hwx
  rw [hy] at hwy
  have k₁ := isStronglyCocartesian_map h₁ (relabelledMap Φ hΦ) (relabelledMap_snd hΦ)
    (fun e => isCoCartesianEdge_relabelledMap hq₁ hΦ hc) f _
      (isStronglyCocartesian_map hpR Y₁.orbit Y₁.orbit_comp
        (fun e => Y₁.isCoCartesianEdge_orbit) f φ hφ)
  have k₂ := isStronglyCocartesian_map hpR Y₂.orbit Y₂.orbit_comp
    (fun e => Y₂.isCoCartesianEdge_orbit) f φ hφ
  have hmi : IsIso m := hm'.2 (isIso_of_isStronglyCocartesian k₂ k₁ h₃ hwx hwy (w.naturality φ))
  refine ⟨⟨(asIso m).symm⟩, fun z => ?_⟩
  exact (Function.Bijective.of_comp_iff' (asIso m).symm.homFromEquiv.bijective _).1 (hm z)

end SatakeTheory.ColourEmbedding

end
