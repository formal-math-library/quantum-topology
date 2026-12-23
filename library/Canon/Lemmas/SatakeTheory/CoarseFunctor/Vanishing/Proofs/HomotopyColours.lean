import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.MateWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ColourArrows
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.PartArrows

/-!
# Colours and modules on homotopy categories

Let the objects of a family of modules be given by their colours and by a module.  Then this also
holds on homotopy categories.  Representations over pairs of colours are given by their parts.

## Main results

* `SatakeTheory.isColouring_mapHo`: objects given by their colours and a module.
* `SatakeTheory.exists_natIso_mapHo`: equivalent maps.
* `SatakeTheory.OrbitEmbedding.exists_besideColours`: colours beside one object.
* `SatakeTheory.splitsColours_representationFamily`: representations over pairs of colours.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {A R : SSet.{w}} {q : A ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {c : A ⟶ R}

/-- **Objects given by their colours and a module** are so on homotopy categories. -/
theorem isColouring_mapHo (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hc : c ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (c.app _ e))
    (h : ∀ X : PlainOperator.{w}, ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
      fibre q (nerveEquiv.symm (PlainOperator.moduleObject X.size)),
        IsAssociatedFunctor q (nerve.edgeMk X.toModule) F ∧
          InfinityCat.IsEquivalence (lift (colourMap hc _) F)) :
    IsColouring (indexFunctor r) (indexFunctor q) (mapHo c) where
  toKeepsLifts :=
    have := hq.1
    have := hr.1
    have := quasicategory_of_innerFibration q
    have := quasicategory_of_innerFibration r
    keepsLifts_mapHo hq hc fun {e} => hcc e
  exists_lift {X Y} f a ha := by
    have := hq.1
    have := quasicategory_of_innerFibration q
    subst ha
    exact hq.exists_isStronglyCocartesian a f
  existsUnique {X a v m} hm T f z γ hγ b hb :=
    existsUnique_homLift_of_colours hq hr hc hcc (h X) hm f hγ hb
  exists_pair X v hv K hK := exists_of_colours hq hc (h X) hv hK

/-- Maps that are equivalent over the base are isomorphic over it on homotopy categories. -/
theorem exists_natIso_mapHo {O : Type w} [Category.{0} O] {K A : SSet.{w}} [Quasicategory A]
    {q : A ⟶ nerve O} {f g : K ⟶ A} (h : AreNaturallyEquivalentOver q f g) :
    ∃ e : mapHo f ≅ mapHo g, ∀ x, (indexFunctor q).IsHomLift
      (𝟙 ((indexFunctor (f ≫ q)).obj x)) (e.hom.app x) := by
  obtain ⟨H, H₀, H₁, hH, hi⟩ := h.exists_invertibleTransformation
  have hx (x) : IsIso ((homotopyHo H H₀ H₁).app x) := by
    obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective x
    exact (MapEdge.isInvertibleTransformation_iff H H₀ H₁).1 hi k
  exact ⟨NatIso.ofComponents (fun x => asIso ((homotopyHo H H₀ H₁).app x))
    fun φ => (homotopyHo H H₀ H₁).naturality φ,
      fun x => CoarseFunctor.isHomLift_homotopyHo H₀ H₁ hH x⟩

/-- The colours beside an object are the given ones. -/
theorem OrbitEmbedding.exists_besideColours {A R : SSet.{w}} [Quasicategory R]
    {q : A ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {c : A ⟶ R}
    {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
    (Y : OrbitEmbedding q r c y) : ∃ β : mapHo Y.beside ⋙ mapHo c ≅ 𝟭 _,
      ∀ K, (indexFunctor r).IsHomLift (𝟙 ((indexFunctor r).obj K)) (β.hom.app K) := by
  obtain ⟨e, he⟩ := exists_natIso_mapHo Y.beside_colours
  have h₁ := SegalFibration.mapHo_comp Y.beside c
  have h₂ : mapHo (𝟙 R) = 𝟭 _ := congrArg Cat.Hom.toFunctor (hoFunctor.map_id R)
  refine ⟨eqToIso h₁.symm ≪≫ e ≪≫ eqToIso h₂, fun K => ?_⟩
  have h : (eqToIso h₁.symm ≪≫ e ≪≫ eqToIso h₂).hom.app K = e.hom.app K := by
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hK := he K
  obtain ⟨K, rfl⟩ := HomotopyCategory.mk_surjective K
  rw [h]
  have h' : (indexFunctor ((Y.beside ≫ c) ≫ r)).obj (HomotopyCategory.mk K) =
      (indexFunctor r).obj (HomotopyCategory.mk K) :=
    (IsHomLift.codomain_eq (indexFunctor r) (𝟙 ((indexFunctor ((Y.beside ≫ c) ≫ r)).obj
      (HomotopyCategory.mk K))) (e.hom.app (HomotopyCategory.mk K))).symm
  rwa [h'] at hK

/-- **Representations over pairs of colours** are given by their parts. -/
theorem splitsColours_representationFamily {k : Type u} [Field k] [CharZero k]
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : DerivedGeometry.Prestack k) :
    SplitsColours (indexFunctor (representationFamily.proj X W)) where
  exists_parts Z A B hA hB := by
    have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
    let v : Fin 2 → hoFunctor.obj (representationFamily X W) := fun i =>
      match i with
      | 0 => A
      | 1 => B
    obtain ⟨T, a, ha⟩ := exists_parts_of_splitsFibre hr (splitsFibre_keepColour X W Z) (v := v)
      fun i =>
        match i with
        | 0 => hA
        | 1 => hB
    exact ⟨T, a 0, a 1, ha 0, ha 1⟩
  existsUnique {Z T A B a b} ha hb P f T' a' b' ha' hb' := by
    have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
    let v : Fin 2 → hoFunctor.obj (representationFamily X W) := fun i =>
      match i with
      | 0 => A
      | 1 => B
    let p : ∀ i, T ⟶ v i := fun i =>
      match i with
      | 0 => a
      | 1 => b
    let p' : ∀ i, T' ⟶ v i := fun i =>
      match i with
      | 0 => a'
      | 1 => b'
    obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := existsUnique_homLift_of_splitsFibre hr
      (splitsFibre_keepColour X W Z) (a := p)
      (fun i =>
        match i with
        | 0 => ha
        | 1 => hb) f (b := p') fun i =>
        match i with
        | 0 => ha'
        | 1 => hb'
    exact ⟨k, ⟨hk, hk' 0, hk' 1⟩, fun k' ⟨h, h₀, h₁⟩ => hu k' ⟨h, fun i =>
      match i with
      | 0 => h₀
      | 1 => h₁⟩⟩

end SatakeTheory

end
