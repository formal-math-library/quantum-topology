import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.SatakeTheory.Existence.SplitFibre
import Canon.Lemmas.SatakeTheory.Existence.TupleColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitFibres

/-!
# Colimits and transports that split a fibre

If transports along some transformations split the fibre over a value, then a family of objects over
it preserves small colimits as soon as its transports do.

## Main results

* `SatakeTheory.IsTransportOf.preservesSmallColimits`
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

namespace SatakeTheory

variable {D O : Type u} [Category.{0} D] [Category.{0} O] {M K : SSet.{u}} {q : M ⟶ nerve O}
  {I : Type} {F : D ⥤ O} {G : I → (D ⥤ O)} {α : ∀ i, F ⟶ G i} {t : K ⟶ nerve D} {s : K ⟶ M}
  {e : I → (K ⟶ M)}

/-- **A family of objects preserves small colimits on a fibre if its transports do**, when these
split the fibre over the value. -/
theorem IsTransportOf.preservesSmallColimits [InnerFibration t] (hq : IsCoCartesianFibration q)
    (hs : ∀ i, IsTransportOf q (α i) t s (e i)) {X : D}
    (h : SplitsFibre q fun i => (α i).app X)
    {a : (fibre t (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (F.obj X))}
    (ha : a ≫ (fibre q _).ι = (fibre t _).ι ≫ s)
    {b : ∀ i, (fibre t (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm ((G i).obj X))}
    (hb : ∀ i, b i ≫ (fibre q _).ι = (fibre t _).ι ≫ e i)
    (hc : ∀ i, SSet.PreservesSmallColimits.{w} (b i)) : SSet.PreservesSmallColimits.{w} a := by
  have := hq.1
  have := quasicategory_fibre t (nerveEquiv.symm X)
  have := fun Y : O => quasicategory_fibre q (nerveEquiv.symm Y)
  obtain ⟨T, hT, hTe⟩ := h
  have ha' := fun i => (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    ((hs i).areNaturallyEquivalent_fibre hq X (hT i) ha (hb i))).1 (hc i)
  refine (preservesSmallColimits_iff _).2 fun L hL g x hg =>
    (hTe.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const a hg.1)).1 ?_
  have := preservesColimitsOfShape_pi_lift (K := L) (fun i => a ≫ T i)
    (fun i => (preservesSmallColimits_iff _).1 (ha' i) L hL) g x hg
  rwa [show (Pi.lift fun i => a ≫ T i) = a ≫ Pi.lift T from Pi.hom_ext _ _ fun i => by simp,
    ← Category.assoc] at this

/-- A map to a fibre preserves small colimits if it does so as a map to the fibre over an equal
vertex. -/
theorem preservesSmallColimits_fibre_congr {L S : SSet.{u}} {q : M ⟶ S} {y y' : S _⦋0⦌}
    (h : y = y') {a : L ⟶ (fibre q y : SSet.{u})} {a' : L ⟶ (fibre q y' : SSet.{u})}
    (e : a ≫ (fibre q y).ι = a' ≫ (fibre q y').ι) (ha : SSet.PreservesSmallColimits.{w} a) :
    SSet.PreservesSmallColimits.{w} a' := by
  subst h
  exact (cancel_mono (fibre q y).ι).1 e ▸ ha

/-- The same for the maps on the fibre over an operator. -/
theorem IsTransportOf.preservesSmallColimits_fibreMapOver [InnerFibration t]
    (hq : IsCoCartesianFibration q) (hs : ∀ i, IsTransportOf q (α i) t s (e i)) {X : D}
    (h : SplitsFibre q fun i => (α i).app X) (ht : s ≫ q = t ≫ nerveMap F)
    (hc : ∀ i, SSet.PreservesSmallColimits.{w}
      (fibreMapOver (nerveMap (G i)) (e i) (hs i).comp_eq (nerveEquiv.symm X))) :
    SSet.PreservesSmallColimits.{w} (fibreMapOver (nerveMap F) s ht (nerveEquiv.symm X)) := by
  have hv : ∀ F : D ⥤ O, (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm X) =
    nerveEquiv.symm (F.obj X) := fun F => ComposableArrows.ext₀ rfl
  have key : ∀ {F : D ⥤ O} {s : K ⟶ M} (ht : s ≫ q = t ≫ nerveMap F),
      ∃ a : (fibre t (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (F.obj X)),
        a ≫ (fibre q _).ι = (fibre t _).ι ≫ s := fun {F s} ht =>
    hv F ▸ ⟨fibreMapOver (nerveMap F) s ht (nerveEquiv.symm X), Subcomplex.lift_ι _ _⟩
  obtain ⟨a, ha⟩ := key ht
  choose b hb using fun i => key (hs i).comp_eq
  exact preservesSmallColimits_fibre_congr (hv F).symm (ha.trans (Subcomplex.lift_ι _ _).symm)
    (IsTransportOf.preservesSmallColimits hq hs h ha hb fun i =>
      preservesSmallColimits_fibre_congr (hv _) ((Subcomplex.lift_ι _ _).trans (hb i).symm) (hc i))

end SatakeTheory
