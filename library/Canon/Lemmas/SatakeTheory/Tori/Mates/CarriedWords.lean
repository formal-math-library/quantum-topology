import Canon.Lemmas.InfinityCat.HoProduct
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.Tori.Mates.WordFamilies
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyValues

/-!
# Transports compute the action of words

Let a family over a category be one of pairs.  A family of pairs that is carried to its second parts
is carried, along another map, to the values of the words given by its first parts.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.nonempty_wordAction_iso`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  SegalAction
open InfinityCat.SegalFibration
open SSet.Truncated.HomotopyCategory (BinaryProduct.inverse_comp_functor)

noncomputable section

namespace SatakeTheory

variable {D : Type w} [Category.{0} D] {A M : SSet.{w}} {p : A ⟶ nerve D} {r : M ⟶ A}

/-- A family that is carried along a map has cocartesian arrows to its end. -/
theorem Carries.exists_natTrans (hr : InnerFibration (r ≫ p)) {K : SSet.{w}} {d o : D} {f : d ⟶ o}
    {g : K ⟶ (fibre (r ≫ p) (nerveEquiv.symm d) : SSet.{w})}
    {a : K ⟶ (fibre (r ≫ p) (nerveEquiv.symm o) : SSet.{w})} (h : Carries (r ≫ p) f g a) :
    ∃ σ : (mapHo g ⋙ fibreHoAt p r (nerveEquiv.symm d)) ⋙ Functor.Fiber.fiberInclusion ⟶
        (mapHo a ⋙ fibreHoAt p r (nerveEquiv.symm o)) ⋙ Functor.Fiber.fiberInclusion,
      ∀ x, (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian f (σ.app x) := by
  have := quasicategory_of_innerFibration (r ≫ p)
  obtain ⟨H, hH, h₀, h₁⟩ := h
  obtain ⟨σ, hσ, -⟩ := exists_natTrans_of_coCartesianHomotopy hH
    (F := (mapHo g ⋙ fibreHoAt p r (nerveEquiv.symm d)) ⋙ Functor.Fiber.fiberInclusion)
    (G := (mapHo a ⋙ fibreHoAt p r (nerveEquiv.symm o)) ⋙ Functor.Fiber.fiberInclusion)
    ((mapHo_comp g _).symm.trans (congrArg mapHo h₀.symm))
    ((mapHo_comp a _).symm.trans (congrArg mapHo h₁.symm))
  exact ⟨σ, fun x => Eq.mpr (congrArg (fun P => P.IsStronglyCocartesian f (σ.app x))
    (mapHo_comp_indexFunctor p r)) (hσ x)⟩

/-- A carried family has cocartesian arrows to its end. -/
theorem Carries.exists_natTrans_fibreToFiber (hp : InnerFibration p) {K : SSet.{w}} {d o : D}
    {f : d ⟶ o} {g : K ⟶ (fibre p (nerveEquiv.symm d) : SSet.{w})}
    {a : K ⟶ (fibre p (nerveEquiv.symm o) : SSet.{w})} (h : Carries p f g a) :
    ∃ σ : (mapHo g ⋙ fibreToFiber p (nerveEquiv.symm d)) ⋙ Functor.Fiber.fiberInclusion ⟶
        (mapHo a ⋙ fibreToFiber p (nerveEquiv.symm o)) ⋙ Functor.Fiber.fiberInclusion,
      ∀ x, (indexFunctor p).IsStronglyCocartesian f (σ.app x) := by
  have := quasicategory_of_innerFibration p
  obtain ⟨H, hH, h₀, h₁⟩ := h
  obtain ⟨σ, hσ, -⟩ := exists_natTrans_of_coCartesianHomotopy hH
    (F := (mapHo g ⋙ fibreToFiber p (nerveEquiv.symm d)) ⋙ Functor.Fiber.fiberInclusion)
    (G := (mapHo a ⋙ fibreToFiber p (nerveEquiv.symm o)) ⋙ Functor.Fiber.fiberInclusion)
    ((mapHo_comp g _).symm.trans (congrArg mapHo h₀.symm))
    ((mapHo_comp a _).symm.trans (congrArg mapHo h₁.symm))
  exact ⟨σ, hσ⟩

theorem hoPair_comp_fst (A B : SSet.{w}) :
    hoPair A B ⋙ mapHo (fst A B) = CategoryTheory.Prod.fst _ _ :=
  congrArg (· ⋙ CategoryTheory.Prod.fst _ _)
    (BinaryProduct.inverse_comp_functor ((truncation 2).obj A) ((truncation 2).obj B))

theorem hoPair_comp_snd (A B : SSet.{w}) :
    hoPair A B ⋙ mapHo (snd A B) = CategoryTheory.Prod.snd _ _ :=
  congrArg (· ⋙ CategoryTheory.Prod.snd _ _)
    (BinaryProduct.inverse_comp_functor ((truncation 2).obj A) ((truncation 2).obj B))

/-- The parts in `A` of a family of objects of a fibre. -/
theorem mapHo_comp_fibreHoAt_comp_fiberMap {K : SSet.{w}} {s : (nerve D) _⦋0⦌}
    (g : K ⟶ (fibre (r ≫ p) s : SSet.{w})) : (mapHo g ⋙ fibreHoAt p r s) ⋙
      fiberMap (mapHo r) (indexFunctor p) (nerveEquiv s) =
        mapHo (g ≫ fibreMap r rfl s) ⋙ fibreToFiber p s := by
  rw [Functor.assoc, fibreHoAt_comp_fiberMap, mapHo_comp, Functor.assoc]

/-- **Transports of pairs compute the action of words.** -/
theorem nonempty_wordAction_iso (hp : InnerFibration p) (hr : InnerFibration (r ≫ p)) {o d : D}
    {T : ∀ ⦃d : D⦄, (d ⟶ o) → Prop} (hten : IsTensored (indexFunctor p) (mapHo r) o T)
    {s t : d ⟶ o} (ht : T t) {C B : SSet.{w}} [Quasicategory C] [Quasicategory B]
    {v : C ⟶ (fibre p (nerveEquiv.symm d) : SSet.{w})}
    {J : B ⟶ (fibre (r ≫ p) (nerveEquiv.symm o) : SSet.{w})}
    {g : C ⊗ B ⟶ (fibre (r ≫ p) (nerveEquiv.symm d) : SSet.{w})}
    {a : C ⊗ B ⟶ (fibre (r ≫ p) (nerveEquiv.symm o) : SSet.{w})}
    (hi : AreNaturallyEquivalent (g ≫ fibreMap r rfl _) (fst _ _ ≫ v))
    (hπ : Carries (r ≫ p) t g (snd _ _ ≫ J)) (hc : Carries (r ≫ p) s g a) :
    Nonempty (hoPair C B ⋙ mapHo a ⋙ fibreHoAt p r (nerveEquiv.symm o) ≅
      wordAction (o := o) hten ((mapHo v ⋙ fibreToFiber p (nerveEquiv.symm d)) ⋙ fibreWord s ht)
        (mapHo J ⋙ fibreHoAt p r (nerveEquiv.symm o))) := by
  have := quasicategory_fibre p (nerveEquiv.symm d)
  have := quasicategory_tensorObj C B
  obtain ⟨σ, hσ⟩ := hπ.exists_natTrans hr
  obtain ⟨c, hc'⟩ := hc.exists_natTrans hr
  obtain ⟨i⟩ := hi.nonempty_iso_hoFunctor
  have e : hoPair C B ⋙ mapHo (snd C B ≫ J) ⋙ fibreHoAt p r (nerveEquiv.symm o) =
      CategoryTheory.Prod.snd _ _ ⋙ mapHo J ⋙ fibreHoAt p r (nerveEquiv.symm o) := by
    rw [mapHo_comp, Functor.assoc, ← Functor.assoc, hoPair_comp_snd]
  obtain ⟨π, hπ'⟩ : ∃ π : (hoPair C B ⋙ mapHo g ⋙ fibreHoAt p r (nerveEquiv.symm d)) ⋙
        Functor.Fiber.fiberInclusion ⟶ (CategoryTheory.Prod.snd _ _ ⋙ mapHo J ⋙
          fibreHoAt p r (nerveEquiv.symm o)) ⋙ Functor.Fiber.fiberInclusion,
      ∀ x, (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian t (π.app x) :=
    e ▸ ⟨Functor.whiskerLeft (hoPair C B) σ, fun x => hσ _⟩
  have e₁ := congrArg (hoPair C B ⋙ ·)
    (mapHo_comp_fibreHoAt_comp_fiberMap (p := p) (r := r) (s := nerveEquiv.symm d) g)
  have e₂ : hoPair C B ⋙ mapHo (fst C B ≫ v) ⋙ fibreToFiber p (nerveEquiv.symm d) =
      CategoryTheory.Prod.fst _ _ ⋙ mapHo v ⋙ fibreToFiber p (nerveEquiv.symm d) := by
    rw [mapHo_comp, Functor.assoc, ← Functor.assoc, hoPair_comp_fst]
  obtain ⟨j⟩ : Nonempty ((hoPair C B ⋙ mapHo g ⋙ fibreHoAt p r (nerveEquiv.symm d)) ⋙
      fiberMap (mapHo r) (indexFunctor p) (nerveEquiv (nerveEquiv.symm d)) ≅
        CategoryTheory.Prod.fst _ _ ⋙ mapHo v ⋙ fibreToFiber p (nerveEquiv.symm d)) :=
    e₁ ▸ e₂ ▸ ⟨Functor.isoWhiskerLeft (hoPair C B)
      (Functor.isoWhiskerRight i (fibreToFiber p (nerveEquiv.symm d)))⟩
  exact exists_wordAction_iso hten ht j π hπ' (Functor.whiskerLeft (hoPair C B) c) fun x => hc' _

end SatakeTheory
