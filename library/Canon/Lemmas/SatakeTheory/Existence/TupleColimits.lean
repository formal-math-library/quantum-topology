import Canon.Lemmas.SatakeTheory.Existence.ConservativeTransports
import Canon.Lemmas.SatakeTheory.Existence.ProductFibre
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Colimits

/-!
# Colimits over a tuple are found at its members

Let transports along some arrows out of an object identify its fibre with the product of the fibres
at their ends.  A map of families over the base preserves small colimits in this fibre when it does
so in the fibres at the ends and keeps the transports to them.

## Main results

* `SatakeTheory.KeepsTransports.carries`
* `SatakeTheory.preservesSmallColimits_fibreMap_of_members`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type u} [Category.{0} O] {A B K : SSet.{u}} {p : A ⟶ nerve O} {q : B ⟶ nerve O}
  {Φ : A ⟶ B} {X Y : O}

/-- Maps that keep the coCartesian edges over an arrow keep what is carried along it. -/
theorem KeepsTransports.carries (hΦ : Φ ≫ q = p) {f : X ⟶ Y} (hf : KeepsTransports p q Φ f)
    {a : K ⟶ (fibre p (nerveEquiv.symm X) : SSet.{u})}
    {b : K ⟶ (fibre p (nerveEquiv.symm Y) : SSet.{u})} (h : Carries p f a b) :
    Carries q f (a ≫ fibreMap Φ hΦ _) (b ≫ fibreMap Φ hΦ _) := by
  obtain ⟨h, ⟨hp, hk⟩, h₀, h₁⟩ := h
  refine ⟨h ≫ Φ, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hΦ, hp]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine hf _ ?_ (hk k)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hp, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
    rfl
  · rw [← Category.assoc, h₀, Category.assoc, Category.assoc]
    exact a ≫= (Subcomplex.lift_ι _ _).symm
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
    exact b ≫= (Subcomplex.lift_ι _ _).symm

/-- **A map preserves small colimits over a tuple** when it does so over its members and keeps the
transports to them. -/
theorem preservesSmallColimits_fibreMap_of_members (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) [InnerFibration q] (hΦ : Φ ≫ q = p) {I : Type*} {Y : I → O}
    {f : ∀ i, X ⟶ Y i} (h : HasProductFibre q f)
    (hB : SSet.IsCocomplete.{w} (fibre q (nerveEquiv.symm X) : SSet.{u}))
    (hpf : ∀ i F, IsAssociatedFunctor p (nerve.edgeMk (f i)) F → SSet.PreservesSmallColimits.{w} F)
    (hqf : ∀ i F, IsAssociatedFunctor q (nerve.edgeMk (f i)) F → SSet.PreservesSmallColimits.{w} F)
    (hk : ∀ i, KeepsTransports p q Φ (f i))
    (hΦf : ∀ i, SSet.PreservesSmallColimits.{w} (fibreMap Φ hΦ (nerveEquiv.symm (Y i)))) :
    SSet.PreservesSmallColimits.{w} (fibreMap Φ hΦ (nerveEquiv.symm X)) := by
  have := hp.1
  have := fun Z : O => quasicategory_fibre p (nerveEquiv.symm Z)
  have := fun Z : O => quasicategory_fibre q (nerveEquiv.symm Z)
  have : ∀ Z, Quasicategory (fibreQCat q Z).obj := fun Z => (fibreQCat q Z).property
  obtain ⟨t, ht⟩ := h
  have ha := fun i => (⟨(t i).homotopy, (t i).isCoCartesian, (t i).ι₀_homotopy,
    (t i).ι₁_homotopy⟩ : IsAssociatedFunctor q (nerve.edgeMk (f i)) (t i).functor.hom)
  refine preservesSmallColimits_of_jointlyConservative
    (Z := fun i => (fibre q (nerveEquiv.symm (Y i)) : SSet.{u})) (fun i => (t i).functor.hom)
    (fun {x y} e he => ?_) hB (fun i => hqf i _ (ha i)) fun i => ?_
  · refine (isInvertibleEdge_iff_isIso_class e).2 ?_
    refine (isIso_iff_of_reflects_iso _ (Functor.pi' fun i => HoCat.functor (t i).functor)).1 ?_
    exact (isIso_pi_iff _).2 fun i =>
      (isInvertibleEdge_iff_isIso_class (e.map (t i).functor.hom)).1 (he i)
  · obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk (f i))
    have h₁ := (hk i).carries hΦ (carries_comp hF (𝟙 _))
    rw [Category.id_comp, Category.id_comp] at h₁
    have h₂ : AreNaturallyEquivalent (fibreMap Φ hΦ (nerveEquiv.symm X) ≫ (t i).functor.hom)
        (F ≫ fibreMap Φ hΦ (nerveEquiv.symm (Y i))) :=
      (carries_comp (ha i) _).unique hq h₁
    exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h₂).2
      (PresentableObj.preservesSmallColimits_comp (hpf i F hF) (hΦf i))

end SatakeTheory
