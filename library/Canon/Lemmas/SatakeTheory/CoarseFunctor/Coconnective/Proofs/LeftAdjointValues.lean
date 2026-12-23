import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.LeftAdjoints
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Left adjoints from values

Let the objects of a stable infinity-category have values, and let these preserve colimits, have
left adjoints and detect isomorphisms.  A functor to it that preserves colimits has a left adjoint
on homotopy categories if its values do.

## Main results

* `SatakeTheory.StableHomotopy.isRightAdjoint_of_values`
* `SatakeTheory.StableHomotopy.isRightAdjoint_hoFunctor_map`: right adjoints up to equivalence.
-/

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.StableHomotopy

/-- A functor that is a right adjoint, an equivalence and a right adjoint is a right adjoint. -/
theorem isRightAdjoint_hoFunctor_map {A B C D : SSet.{u}} [Quasicategory A] [Quasicategory D]
    {f : A ⟶ D} {a : A ⟶ B} {g : A ⟶ C} {m : C ⟶ B} {r : B ⟶ D}
    (hf : f = a ≫ r) (h : AreNaturallyEquivalent a (g ≫ m))
    (hg : (hoFunctor.map g).toFunctor.IsRightAdjoint) (hm : InfinityCat.IsEquivalence m)
    (hr : (hoFunctor.map r).toFunctor.IsRightAdjoint) :
    (hoFunctor.map f).toFunctor.IsRightAdjoint := by
  subst hf
  have := isEquivalence_hoFunctor_map hm
  obtain ⟨i⟩ := (h.comp_right r).nonempty_iso_hoFunctor
  refine @Functor.isRightAdjoint_of_iso _ _ _ _ _ _ i.symm ?_
  rw [hoFunctor.map_comp, hoFunctor.map_comp]
  exact inferInstanceAs (((hoFunctor.map g).toFunctor ⋙ (hoFunctor.map m).toFunctor) ⋙
    (hoFunctor.map r).toFunctor).IsRightAdjoint

variable {C D : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D} {ι : Type w}
  {B F : ι → SSet.{u}} {hB : ∀ a, IsStableCategory (B a)}

/-- **A functor has a left adjoint if its values do.** -/
theorem isRightAdjoint_of_values [UnivLE.{w, u}] (hCc : SSet.IsCocomplete.{w} C)
    (hDc : SSet.IsCocomplete.{w} D) {c : D ⟶ C} (hc : SSet.PreservesSmallColimits.{w} c)
    {V : ∀ a, B a ⟶ F a} (hV : ∀ a, InfinityCat.IsEquivalence (V a))
    {v : ∀ a, C ⟶ F a} (hv : ∀ a, SSet.PreservesSmallColimits.{w} (v a))
    (hv₀ : ∀ {x y : C _⦋0⦌} (e : Edge x y), (∀ a, IsInvertibleEdge (e.map (v a))) →
      IsInvertibleEdge e)
    {W : ∀ a, C ⟶ B a} (hW : ∀ a, AreNaturallyEquivalent (W a ≫ V a) (v a))
    (hWa : ∀ a, (map hC (hB a) (W a)).IsRightAdjoint)
    {W' : ∀ a, D ⟶ B a} (hW' : ∀ a, AreNaturallyEquivalent (W' a ≫ V a) (c ≫ v a))
    (hWa' : ∀ a, (map hD (hB a) (W' a)).IsRightAdjoint) : (map hD hC c).IsRightAdjoint := by
  have := hC.quasicategory
  have := hD.quasicategory
  have (a : ι) := (hB a).quasicategory
  have (a : ι) := (hV a).2.1
  refine isRightAdjoint_of_forall_comp hCc hDc hc (W := W) (fun a => ?_) hWa (fun e he => ?_)
    fun a => ?_
  · exact preservesSmallColimits_of_comp_isEquivalence (hV a)
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (hW a)).2 (hv a))
  · exact hv₀ e fun a => (isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hW a) e).1
      ((he a).map (V a))
  · have h : AreNaturallyEquivalent (W' a) (c ≫ W a) := (hV a).cancel_right
      ((hW' a).trans ((congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _)).mpr
        ((hW a).symm.comp_left c)))
    obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
    have := hWa' a
    exact Functor.isRightAdjoint_of_iso (F := map hD (hB a) (W' a)) i

end SatakeTheory.StableHomotopy

end
