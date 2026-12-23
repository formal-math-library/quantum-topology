import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.UniversalPairs

/-!
# Families of colours acting on modules

Colours act on the modules of a family.  On homotopy categories the values are natural: maps of the
family give maps of the values.

## Main results

* `SatakeTheory.MainEquivalence.exists_moduleActions`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat LanglandsStatement
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {A R K : SSet.{u + 1}} {q : A ⟶ nerve PlainOperator.{u + 1}}
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} {c : A ⟶ R} {n s t : ℕ} {e : Fin (n + 1) → Fin t}
  {l : Fin s → Fin t}

/-- **Families of values**: if colours act on a family of modules, then on homotopy categories the
values are natural in the colours and modules. -/
theorem exists_moduleActions [Quasicategory K] (hq : InnerFibration q) (hr : InnerFibration r)
    {c' : (fibre q (nerveEquiv.symm (⟨wholeObj.{u} n, s⟩ : PlainOperator)) : SSet.{u + 1}) ⟶
      fibre r (nerveEquiv.symm (wholeObj.{u} n))}
    (hc : c' ≫ (fibre _ _).ι = (fibre _ _).ι ≫ c)
    {v : K ⟶ (fibre r (nerveEquiv.symm (wholeObj.{u} n)) : SSet.{u + 1})}
    {m : K ⟶ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject s)) : SSet.{u + 1})}
    {a : K ⟶ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject t)) : SSet.{u + 1})}
    {g : K ⟶ (fibre q (nerveEquiv.symm (⟨wholeObj.{u} n, s⟩ : PlainOperator)) : SSet.{u + 1})}
    (hv : AreNaturallyEquivalent (g ≫ c') v)
    (hm : Carries q (PlainOperator.toModule ⟨wholeObj.{u} n, s⟩) g m)
    (ha : Carries q (actAt e l) g a) :
    ∃ E : ∀ x, ModuleAction (indexFunctor r) (indexFunctor q) (mapHo c) e l
        ((mapHo (v ≫ (fibre _ _).ι)).obj x) ((mapHo (m ≫ (fibre _ _).ι)).obj x)
          ((mapHo (a ≫ (fibre _ _).ι)).obj x),
      ∀ {x y} (f : x ⟶ y), (E x).IsMap (E y) ((mapHo _).map f) ((mapHo _).map f)
        ((mapHo _).map f) := by
  have := quasicategory_of_innerFibration r
  have := quasicategory_fibre r (nerveEquiv.symm (wholeObj.{u} n))
  obtain ⟨σ, hσ⟩ := hm.exists_natTrans_ι hq
  obtain ⟨τ, hτ⟩ := ha.exists_natTrans_ι hq
  obtain ⟨i⟩ := hv.nonempty_iso_hoFunctor
  obtain ⟨γ, hγ⟩ : ∃ γ : mapHo (g ≫ (fibre _ _).ι) ⋙ mapHo c ≅ mapHo (v ≫ (fibre _ _).ι),
      ∀ x, (indexFunctor r).IsHomLift (𝟙 (wholeObj.{u} n)) (γ.hom.app x) := by
    let γ := Functor.isoWhiskerRight i
      (fibreToFiber r (nerveEquiv.symm (wholeObj.{u} n)) ⋙ Functor.Fiber.fiberInclusion)
    have e₁ : mapHo (g ≫ c') ⋙ mapHo (fibre r (nerveEquiv.symm (wholeObj.{u} n))).ι =
        mapHo (g ≫ (fibre _ _).ι) ⋙ mapHo c := by
      rw [← mapHo_comp, ← mapHo_comp, Category.assoc, Category.assoc, hc]
    have e₂ : mapHo v ⋙ mapHo (fibre r (nerveEquiv.symm (wholeObj.{u} n))).ι =
        mapHo (v ≫ (fibre _ _).ι) := (mapHo_comp _ _).symm
    exact e₁ ▸ e₂ ▸ ⟨γ, fun _ => ((fibreToFiber r (nerveEquiv.symm _)).map (i.hom.app _)).2⟩
  refine ⟨fun x => ⟨(mapHo (g ≫ (fibre _ _).ι)).obj x, γ.app x, hγ x, σ.app x, hσ x, τ.app x,
    hτ x⟩, fun {x y} f => ⟨(mapHo (g ≫ (fibre _ _).ι)).map f, ?_, γ.hom.naturality f,
      (σ.naturality f), (τ.naturality f).symm⟩⟩
  have key {F} (hF : F = mapHo g ⋙ mapHo (fibre q _).ι) :
      (indexFunctor q).IsHomLift (𝟙 (⟨wholeObj.{u} n, s⟩ : PlainOperator)) (F.map f) := by
    subst hF
    exact ((fibreToFiber q (nerveEquiv.symm ⟨wholeObj.{u} n, s⟩)).map ((mapHo g).map f)).2
  exact key (mapHo_comp _ _)

end SatakeTheory.MainEquivalence

end
