import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitOrbit
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# Existence of the embedding of a family by an orbit

All choices behind the embedding of a family of modules in the sections of its colours exist for
given values of colours, once these have a right adjoint for a single colour and the fibres are
products.  In particular this holds for the values of colours on a module `y`.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `SatakeTheory.exists_colourEmbedding`: given values of colours.
* `SatakeTheory.nonempty_orbitEmbedding`: the values on a module.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

namespace LabelledOperator

/-- The module of an operator alone, with the new labels. -/
def moduleAlone (X : LabelledOperator.{w}) : LabelledOperator.{w} :=
  ⟨PlainOperator.moduleObject X.operator.size, X.card, X.label⟩

/-- The colours beside the module are forgotten. -/
def toModuleAlone (X : LabelledOperator.{w}) : X ⟶ X.moduleAlone :=
  { operator := ModuleFibre.forgetColours X.operator.points X.operator.size
    label := id
    surjective := Function.surjective_id
    comm := fun _ => rfl : Hom X X.moduleAlone }

end LabelledOperator

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R}

/-- **Values of colours give an embedding** when they keep the other colours, the fibres of the
family and of its colours are products and, for one colour, the values have a right adjoint. -/
theorem exists_colourEmbedding (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
    (hR : ∀ X : LabelledOperator.{w},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T'))
    {P : newColours r ⟶ relabelled q} (hP : P ≫ pullback.snd _ _ = pullback.snd _ _)
    (hPc : ∀ e, IsCoCartesianEdge (pullback.snd r _) e → IsCoCartesianEdge (pullback.snd q _)
      (P.app _ e)) {κ : newColours r ⟶ R}
    (hκ : IsTransportOf r (Functor.whiskerRight LabelledOperator.act PlainOperator.colours)
      (pullback.snd _ _) (pullback.fst _ _) κ)
    (hPκ : AreNaturallyEquivalentOver r (P ≫ pullback.fst _ _ ≫ col) κ)
    (hadj : ∀ X : LabelledOperator.{w}, ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
      (G : (⟨_, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap P hP (nerveEquiv.symm X.moduleAlone))) G)) :
    ∃ Y : ColourEmbedding q r col, Y.orbit = P := by
  have sR := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  have sE := IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel.{w})
  obtain ⟨restrict, L, hr₀, hL, hL₀, hL₁, hLe, hrc⟩ :=
    SectionFamily.exists_transport hq LabelledOperator.toRelabel.{w} sE
  have := (hr.of_isPullback sR).1
  have := (hq.of_isPullback sE).1
  have hQR : Quasicategory (newColours r) := quasicategory_of_innerFibration (pullback.snd r _)
  have hQE : Quasicategory (relabelled q) := quasicategory_of_innerFibration (pullback.snd q _)
  obtain ⟨ρ, adj, hover, hρ⟩ := exists_adjunction_of_colours hq hr hcol sR sE hP hPc hκ hPκ
    LabelledOperator.toModuleAlone hR (fun X =>
      hid (LabelledOperator.relabel.map X.toModuleAlone) (fun _ => rfl) Function.bijective_id)
    hadj hQR hQE
  exact ⟨⟨P, hP, hPc _, restrict, hr₀, ⟨L, hL, hL₀, hL₁, hLe⟩, hrc, hQR, hQE, ρ, adj, hover, κ, hκ,
    hPκ, hρ⟩, rfl⟩

/-- **The embedding of a family by an orbit exists** when the fibres of the family and of its
colours are products and, for one colour, acting on the module has a right adjoint. -/
theorem nonempty_orbitEmbedding (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
    (hR : ∀ X : LabelledOperator.{w},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T'))
    (y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌)
    (hadj : ∀ (m : ℕ) (s : (fibre r (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)) :
          SSet.{w}) ⟶
        fibre q (nerveEquiv.symm ⟨withModule ⟨FinPtd.of 0, Fin.elim0⟩ m, 0⟩))
      (F : (fibre q (nerveEquiv.symm ⟨withModule ⟨FinPtd.of 0, Fin.elim0⟩ m, 0⟩) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)))
      (T : (fibre q (nerveEquiv.symm ⟨withModule ⟨FinPtd.of 0, Fin.elim0⟩ m, 0⟩) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject (m + 1)))),
      IsAssociatedFunctor q (nerve.edgeMk (PlainOperator.forgetColours.app _)) F →
      IsAssociatedFunctor q (nerve.edgeMk (actFirst ⟨FinPtd.of 0, Fin.elim0⟩ m :
        (⟨withModule ⟨FinPtd.of 0, Fin.elim0⟩ m, 0⟩ : PlainOperator.{w}) ⟶
          PlainOperator.moduleObject (m + 1))) T →
      AreNaturallyEquivalentOver r (s ≫ (fibre q _).ι ≫ col) (fibre r _).ι →
      AreNaturallyEquivalent (s ≫ F) (SSet.const y) →
      ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _) (G : (⟨_, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, h₁⟩),
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (s ≫ T)) G)) :
    Nonempty (OrbitEmbedding q r col y) := by
  have hJ : PlainOperator.besideModule ⋙ PlainOperator.colours = 𝟭 FactorisationOperad.{w} := rfl
  obtain ⟨beside, hb, hbe, hbc, H, g, hH, hH₀, hH₁, hHe, hg⟩ :=
    exists_constantModule hcol hJ PlainOperator.forgetColours hq hr hcc
      (fun c => hid (PlainOperator.forgetColours.app c) (fun _ => rfl) Function.bijective_id) y
  have sR := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  have sE := IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel.{w})
  obtain ⟨orbit, K, ho, hK, hK₀, hK₁, hKe, hoc⟩ :=
    exists_orbit hq hr hb hbe LabelledOperator.act sR sE
  have hPt : IsTransportOf q LabelledOperator.act.{w} (pullback.snd _ _) (pullback.fst r _ ≫ beside)
      (orbit ≫ pullback.fst _ _) := ⟨K, hK, hK₀, hK₁, hKe⟩
  obtain ⟨κ, hκ⟩ := exists_isTransportOf hr
    (Functor.whiskerRight LabelledOperator.act.{w} PlainOperator.colours)
    (pullback.fst r (nerveMap LabelledOperator.colours.{w})) (pullback.snd _ _) sR.w
  have hPκ : AreNaturallyEquivalentOver r (orbit ≫ pullback.fst _ _ ≫ col) κ :=
    areNaturallyEquivalentOver_orbit_colours (ν := LabelledOperator.colours)
      (J := PlainOperator.besideModule)
      (θ := Functor.whiskerRight LabelledOperator.act PlainOperator.colours) hr hcol hcc hbc
      (nerveHomotopy_comp_nerveMap_eq_whiskerRight LabelledOperator.act.{w} PlainOperator.colours)
      hPt hκ
  obtain ⟨Y, rfl⟩ := exists_colourEmbedding hq hr hcol hid hR ho hoc hκ hPκ
    fun X => exists_rightAdjoint_fibreMap_orbit hq hb sR sE ho hPt X.moduleAlone fun a T ha hT => by
      obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
        (nerve.edgeMk (PlainOperator.forgetColours.{w}.app
          (LabelledOperator.colours.obj X.moduleAlone)))
      refine hadj X.card a F T hF hT ?_ ?_
      · have h := CatTransfer.areNaturallyEquivalentOver_comp_left (fibre r
          (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))).ι hbc
        rwa [← Category.assoc, ← ha, Category.assoc, Category.comp_id] at h
      · have h := IsTransportOf.areNaturallyEquivalent_fibre hq ⟨H, hH, hH₀, hH₁, hHe⟩
          (LabelledOperator.colours.obj X.moduleAlone) hF ha (b := (fibre r _).ι ≫ g)
          (Category.assoc _ _ _)
        have := hq.1
        have := quasicategory_fibre q (nerveEquiv.symm (PlainOperator.moduleObject.{w} 0))
        have h' : AreNaturallyEquivalent ((fibre r (nerveEquiv.symm
          (LabelledOperator.colours.obj X.moduleAlone))).ι ≫ g) (a ≫ F) := h
        exact h'.symm.trans (hg.comp_left _)
  exact ⟨⟨Y, beside, hb, hbe _, hbc, g, ⟨H, hH, hH₀, hH₁, hHe⟩, hg, hPt⟩⟩

end SatakeTheory
