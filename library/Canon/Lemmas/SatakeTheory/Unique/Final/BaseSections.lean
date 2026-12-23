import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.SatakeTheory.Unique.Linear.LinearExtension
import Canon.Lemmas.SatakeTheory.Unique.StepSections

/-!
# Maps of sections at tuples of base colours

Let two sections over the operators of the factorisation operad, with exterior products as values,
be equal on the tuples of colours of base kind.  A map between them that lies over the identities
is the identity there: on the strata the value at such a tuple comes from the empty tuple, and the
maps to the value at the empty tuple are unique.

## Main results

* `SatakeTheory.nerveHoFunctor_map_eqToHom`: functors that agree on tuples of base colours.
* `SatakeTheory.IsExteriorSection.app_eq_eqToHom`: the maps of sections there.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Simplicial SSet Opposite InfinityCat LanglandsStatement
  FactorisationOperad
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- The colours of base kind go to such colours. -/
theorem isHecke_eq_false_of_hom {X Y : FactorisationOperad.{w}} (f : X ⟶ Y)
    (hX : ∀ a, (X.colour a).isHecke = false) (b : Fin Y.index.card) :
    (Y.colour b).isHecke = false := by
  by_contra h
  obtain ⟨a, -, -, ha, -⟩ := f.exists_eq_label b (by simpa using h) 0
  exact absurd (ha.symm.trans (hX a)) (by decide)

/-- **Maps of the operators that agree on those between tuples of base colours** give functors that
agree there. -/
theorem nerveHoFunctor_map_eqToHom {A : SSet.{w}} {φ ψ : nerve FactorisationOperad.{w} ⟶ A}
    (h : BesideBase.baseOperators.ι ≫ φ = BesideBase.baseOperators.ι ≫ ψ) :
    ∃ e : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
        (nerveHoFunctor φ).obj X = (nerveHoFunctor ψ).obj X,
      ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) (hX : ∀ a, (X.colour a).isHecke = false)
        (hY : ∀ a, (Y.colour a).isHecke = false),
          (nerveHoFunctor φ).map f ≫ eqToHom (e Y hY) =
            eqToHom (e X hX) ≫ (nerveHoFunctor ψ).map f := by
  have key : ∀ {d : SimplexCategoryᵒᵖ} (x : (nerve FactorisationOperad.{w}).obj d),
      x ∈ BesideBase.baseOperators.obj d → φ.app d x = ψ.app d x := fun x hx =>
    congrArg (fun f : (BesideBase.baseOperators : SSet.{w}) ⟶ A => f.app _ ⟨x, hx⟩) h
  have hv : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      φ.app (op ⦋0⦌) (nerveEquiv.symm X) = ψ.app (op ⦋0⦌) (nerveEquiv.symm X) := fun X hX =>
    key _ ((vertex_mem_fullSubcomplex_iff _).2 hX)
  refine ⟨fun X hX => congrArg HomotopyCategory.mk (hv X hX), fun {X Y} f hX hY => ?_⟩
  have hf : (nerve.edgeMk f).edge ∈ BesideBase.baseOperators.obj (op ⦋1⦌) :=
    mem_fullSubcomplex_of_edge (nerve.edgeMk f) hX hY
  exact (comp_eqToHom_iff _ _ _).2 ((homMk_congr ((nerve.edgeMk f).map φ) ((nerve.edgeMk f).map ψ)
    (hv X hX) (hv Y hY).symm (key _ hf)).trans (Category.assoc _ _ _).symm)

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {M : S.Realisation P} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}
  {H H' : FactorisationOperad.{w} ⥤ 𝒳}

/-- **Maps of sections at tuples of base colours** are identities if the sections agree there. -/
theorem IsExteriorSection.app_eq_eqToHom (hP : HasMembers P) (hH : IsExteriorSection P H)
    (hH' : IsExteriorSection P H') (h : S.IsSeparated 𝒥 𝒩 IsSeparate)
    (hc : M.IsCovered H joinLabels 𝒥 𝒩 IsSeparate) (hc' : M.IsLocal H' 𝒩 IsSeparate) {β : H ⟶ H'}
    (hβ : ∀ X, P.IsHomLift (𝟙 X) (β.app X))
    (e : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) → H.obj X = H'.obj X)
    (he : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) (hX : ∀ a, (X.colour a).isHecke = false)
      (hY : ∀ a, (Y.colour a).isHecke = false),
        H.map f ≫ eqToHom (e Y hY) = eqToHom (e X hX) ≫ H'.map f) {X : FactorisationOperad.{w}}
    (hX : ∀ a, (X.colour a).isHecke = false) : β.app X = eqToHom (e X hX) := by
  have hobj := fun X => IsHomLift.domain_eq P (𝟙 X) (β.app X)
  have hid : ∀ X hX, P.IsHomLift (𝟙 X) (eqToHom (e X hX)) := fun X hX =>
    IsHomLift.eqToHom_domain_lift_id (e X hX) (hobj X)
  obtain ⟨B, i, hi, hB⟩ := hc'.target X
  refine hc.eq_of_strata h (𝟙 X) i hi hB (hβ X) (hid X hX) fun {U} r hr hU =>
    ⟨H'.obj U, H'.map r, hc'.isStronglyCocartesian r hr (h.of_isStratum hU), ?_⟩
  have hUb := isHecke_eq_false_of_hom r hX
  rw [← β.naturality, ← he r hX hUb]
  refine congrArg (H.map r ≫ ·) ?_
  have h₀ : IsEmpty (Fin (labelCount U)) := ⟨fun c => by
    exact absurd ((isHecke_labelPosition U c).symm.trans (hUb _)) (by decide)⟩
  have hN : ∀ a, ((steps.{w} (labelCount U)).colour a).isHecke = false := fun a => h₀.elim a
  have := hH.isHomLift_map (joinLabels U)
  refine eq_of_factor (hH.isStronglyCocartesian_join (h.of_isStratum hU)) (hβ U) (hid U hUb) ?_
  rw [β.naturality, he (joinLabels U) hN hUb]
  refine congrArg (· ≫ H'.map (joinLabels U)) ?_
  exact (hH'.existsUnique_steps hP (𝟙 _) (hobj _) isEmptyElim isEmptyElim).unique
    ⟨hβ _, isEmptyElim⟩ ⟨hid _ hN, isEmptyElim⟩

end SatakeTheory
