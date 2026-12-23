import Canon.InfinityCat.Dualisable
import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions
import Canon.Lemmas.SatakeTheory.Existence.SplitFibre

/-!
# Tuples of colours and their members

The maps that exhibit an object of the operad of moving tuples as a tuple are, up to isomorphisms of
their targets, those to its single colours.  So a family split by these is split by every such
system of maps.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main results

* `SatakeTheory.exists_iso_of_isStronglyCocartesian`: an inert map to one colour.
* `SatakeTheory.SplitsFibre.of_isOperatorTuple`: the fibre over a tuple.
-/

universe w

open CategoryTheory Limits SSet Simplicial InfinityCat LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {X Y : FactorisationOperad.{w}}

/-- A map out of one colour comes from the map out of the tuple that it induces. -/
theorem ofPosition_positionMap_comp (b : Fin X.index.card) (g : single (X.colour b) ⟶ Y)
    (hb : ∀ a c, (positionMap X b ≫ g).index a = some c → a = b) :
    ofPosition (positionMap X b ≫ g) hb = g := by
  refine hom_ext_of_before (funext fun (a : Fin 1) => ?_) (fun (a : Fin 1) c h h' i => ?_)
    fun _ _ _ _ h => h.elim
  · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
    change (positionIndex b b).bind g.index = g.index (0 : Fin 1)
    rw [positionIndex_self b 0]
    rfl
  · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
    exact Hom.comp_label (positionMap X b) g (positionIndex_self b 0) h' i

/-- Maps out of one colour are equal if they are so on the tuple. -/
theorem eq_of_positionMap_comp {b : Fin X.index.card} {g g' : single (X.colour b) ⟶ Y}
    (h : positionMap X b ≫ g = positionMap X b ≫ g') : g = g' := by
  have hb : ∀ a c, (positionMap X b ≫ g).index a = some c → a = b := fun a c ha => by
    obtain ⟨d, hd, -⟩ := exists_of_comp_eq_some (f := (positionMap X b).index) (g := g.index) ha
    exact eq_of_positionIndex hd
  have hb' : ∀ a c, (positionMap X b ≫ g').index a = some c → a = b := h ▸ hb
  rw [← ofPosition_positionMap_comp b g hb, ← ofPosition_positionMap_comp b g' hb']
  congr 1

/-- **An inert map to one colour** is the map to the colour at its position, followed by an
isomorphism. -/
theorem exists_iso_of_isStronglyCocartesian {b : Fin X.index.card} {f : X ⟶ Y}
    (hf : toFinPtd.IsStronglyCocartesian (FinPtd.rho.{w} X.index.card b) f) :
    ∃ e : Y ≅ single (X.colour b), f ≫ e.hom = positionMap X b := by
  obtain ⟨I, c⟩ := Y
  obtain rfl : I = FinPtd.of 1 := IsHomLift.codomain_eq toFinPtd (FinPtd.rho.{w} X.index.card b) f
  have hi : f.index = FinPtd.rho.{w} X.index.card b :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ toFinPtd X ⟨FinPtd.of 1, c⟩
      (FinPtd.rho.{w} X.index.card b) f hf.toIsHomLift).symm
  have hb : ∀ a d, f.index a = some d → a = b := fun a d h => by
    rw [hi] at h
    by_contra hab
    cases (if_neg hab).symm.trans h
  have hp : toFinPtd.map (positionMap X b) = FinPtd.rho.{w} X.index.card b := rfl
  have hl : toFinPtd.IsHomLift (FinPtd.rho.{w} X.index.card b) (positionMap X b) :=
    hp ▸ IsHomLift.map toFinPtd (positionMap X b)
  let g : (⟨FinPtd.of 1, c⟩ : FactorisationOperad.{w}) ⟶ single (X.colour b) :=
    Functor.IsStronglyCocartesian.map toFinPtd (FinPtd.rho.{w} X.index.card b) f
      (Category.comp_id _).symm (positionMap X b)
  have hg : f ≫ g = positionMap X b := Functor.IsStronglyCocartesian.fac _ _ _ _ _
  refine ⟨⟨g, ofPosition f hb, ?_, eq_of_positionMap_comp ?_⟩, hg⟩
  · have h₁ : toFinPtd.map (ofPosition f hb) = 𝟙 (FinPtd.of.{w} 1) := funext fun (a : Fin 1) => by
      obtain rfl : a = 0 := Subsingleton.elim _ _
      exact (congrFun hi b).trans (if_pos rfl)
    have : toFinPtd.IsHomLift (𝟙 (FinPtd.of.{w} 1)) (ofPosition f hb) :=
      h₁ ▸ IsHomLift.map toFinPtd (ofPosition f hb)
    have : toFinPtd.IsHomLift (𝟙 (FinPtd.of.{w} 1)) (𝟙 (⟨FinPtd.of 1, c⟩ : FactorisationOperad)) :=
      IsHomLift.id rfl
    exact Functor.IsStronglyCocartesian.ext toFinPtd (FinPtd.rho.{w} X.index.card b) f (𝟙 _) (by
      rw [← Category.assoc, hg, positionMap_comp_ofPosition, Category.comp_id])
  · rw [← Category.assoc, positionMap_comp_ofPosition, hg, Category.comp_id]

/-- **The fibre over a tuple of colours is split by every system of maps that exhibits the
tuple.** -/
theorem SplitsFibre.of_isOperatorTuple {M : SSet.{w}} {q : M ⟶ nerve FactorisationOperad.{w}}
    (hq : IsCoCartesianFibration q) (h : SplitsFibre q (positionMap X))
    {Y : Fin X.index.card → FactorisationOperad.{w}} {f : ∀ i, X ⟶ Y i}
    (hf : IsOperatorTuple toFinPtd f) : SplitsFibre q f := by
  choose e he using fun i => exists_iso_of_isStronglyCocartesian (hf i)
  have := hq.1
  refine SplitsFibre.of_comp hq (J := fun _ => Fin 1) (g := fun i _ => (e i).hom) (fun i => ?_) h
    (Equiv.sigmaUnique _ _) (fun x => Iso.refl _) fun x => ?_
  · obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
      (nerve.edgeMk (e i).hom)
    have hE := hF.isEquivalence_of_isInvertibleEdge hq
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_edgeMk_of_isIso _))
    let V : SSet.{w} := fibre q (nerveEquiv.symm (single (X.colour i)))
    have : Quasicategory V := quasicategory_fibre q _
    have : IsIso (Pi.lift fun _ : Fin 1 => 𝟙 V) :=
      ⟨Pi.π _ 0, Pi.lift_π _ _, Pi.hom_ext _ _ fun j => by
        rw [Category.assoc, Pi.lift_π, Category.id_comp, Category.comp_id, Subsingleton.elim j 0]⟩
    refine ⟨fun _ => F, fun _ => hF, ?_⟩
    rw [show (Pi.lift fun _ : Fin 1 => F) = F ≫ Pi.lift fun _ : Fin 1 => 𝟙 V from
      Pi.hom_ext _ _ fun j => by rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.comp_id]]
    exact hE.comp (isEquivalence_of_isIso _)
  · exact (Category.comp_id _).trans (he x.1).symm

end SatakeTheory
