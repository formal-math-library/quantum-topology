import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.SatakeTheory.Existence.Proofs.FunctorSections
import Canon.Lemmas.SatakeTheory.Existence.Strata.DiscreteObjects
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfJoins
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableFibres

/-!
# Sections of families of stable infinity-categories with strata

A functor from the operators of the factorisation operad to the homotopy category of a family comes
from a section of the family when its values have discrete mapping spaces.  This is so for functors
that are stratified by a class of objects without negative extensions.

## Main results

* `SatakeTheory.exists_nerveHoFunctor_eq`: sections from functors.
* `SatakeTheory.Stratification.Realisation.IsStratified.exists_section`: stratified functors.
-/

universe v u

open CategoryTheory Limits Pretriangulated Simplicial SSet InfinityCat LanglandsStatement Functor
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

/-- **Sections from functors** whose values have discrete mapping spaces. -/
theorem exists_nerveHoFunctor_eq {B : Type u} [Category.{v} B] {D : SSet.{max u v}}
    [Quasicategory D] (q : D ⟶ nerve B) (F : B ⥤ ((truncation 2).obj D).HomotopyCategory)
    (hF : ∀ {b b' : B} (m : b ⟶ b'), (indexFunctor q).IsHomLift m (F.map m))
    (hfill : ∀ (b b' : B) (x y : D _⦋0⦌), F.obj b = HomotopyCategory.mk x →
      F.obj b' = HomotopyCategory.mk y → ∀ (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ D.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β) :
    ∃ S : nerve B ⟶ D, S ≫ q = 𝟙 _ ∧ nerveHoFunctor S = F := by
  obtain ⟨S, hS, h₀, h₁⟩ := exists_section_of_functor q F hF hfill
  have h (b : B) : (nerveHoFunctor S).obj b = F.obj b :=
    (h₀ _).trans (congrArg F.obj (nerveEquiv.apply_symm_apply b))
  refine ⟨S, hS, CategoryTheory.Functor.ext h fun b b' f => ?_⟩
  exact ((Arrow.mk_eq_mk_iff _ _).1 ((h₁ (nerve.edgeMk f)).trans
    (congrArg (fun g => Arrow.mk (F.map g)) (nerve.homEquiv_edgeMk f)))).2.2

variable {E : SSet.{u}} {q : E ⟶ nerve FactorisationOperad.{u}} [InnerFibration q]
  {hq : IsCoCartesianFibration q}
  {hst : ∀ X : FactorisationOperad.{u}, IsStableCategory (fibreQCat q X).obj}
  {h : HasColourStrata fun {X Y} => fibreTransport hq hst (X := X) (Y := Y)}

/-- **Functors that are stratified by a class without negative extensions** come from sections. -/
theorem Stratification.Realisation.IsStratified.exists_section [Quasicategory E]
    {𝒩 : ∀ X, ObjectProperty (StableHomotopy (hst X))}
    (h𝒩 : ∀ {X : FactorisationOperad.{u}} (N), 𝒩 X N → 𝒩 X (N⟦(-1 : ℤ)⟧))
    {K : FactorisationOperad.{u} ⥤ ((truncation 2).obj E).HomotopyCategory}
    (hK : h.realisation.IsStratified 𝒩 K) :
    ∃ G : nerve FactorisationOperad.{u} ⟶ E, G ≫ q = 𝟙 _ ∧ nerveHoFunctor G = K := by
  refine exists_nerveHoFunctor_eq q K hK.isHomLift fun X Y x y hx hy n β => ?_
  have hP (X : FactorisationOperad.{u}) : (indexFunctor q).obj (K.obj X) = X :=
    have := hK.isHomLift (𝟙 X)
    IsHomLift.domain_eq (indexFunctor q) (𝟙 X) (K.map (𝟙 X))
  obtain ⟨a, ha⟩ := (isFibreModel_fibreHo (p := q) X).exists_obj_eq (K.obj X) (hP X)
  obtain ⟨b, hb⟩ := (isFibreModel_fibreHo (p := q) Y).exists_obj_eq (K.obj Y) (hP Y)
  refine exists_filler_mapSpace_of_negShift hq hst (𝒩 := 𝒩 Y) h𝒩 (fun f N hN φ => ?_) ?_
    (hx.symm.trans ha) (hy.symm.trans hb) n β
  · exact hK.eq_zero f (eqToIso ha) (IsHomLift.eqToHom_domain_lift_id ha (hP X)) hN φ
  · exact ObjectProperty.le_isoClosure _ _ (hK.target (eqToIso hb)
      (IsHomLift.eqToHom_domain_lift_id hb (hP Y)))

end SatakeTheory
