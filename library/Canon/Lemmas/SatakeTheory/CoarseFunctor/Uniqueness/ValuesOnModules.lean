import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FamiliesOfPairs
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.GlueTransports

/-!
# Values of colours on modules

In a family over the operators, colours with new labels act on modules without labels: the colours
stand beside the modules, and then they act.  The value is a module with the new labels.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.ActsWithValues`: the values of colours on modules.
* `SatakeTheory.CoarseFunctor.exists_actsWithValues`: they exist.
* `SatakeTheory.CoarseFunctor.ActsWithValues.equivalent`: they depend on the modules only.
* `SatakeTheory.CoarseFunctor.ActsWithValues.comp_over`: they are kept by maps that keep the colours.
* `SatakeTheory.CoarseFunctor.actsWithValues_orbit`: orbits are values on one module.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open SatakeTheory.ColourEmbedding (relabelledMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {E R K : SSet.{w}}

/-- The colours `v` **act on the modules** `m` without labels with the values `z`: they stand beside
these modules, and then the colours for the new labels act on them. -/
structure ActsWithValues (q : E ⟶ nerve PlainOperator.{w}) (r : R ⟶ nerve FactorisationOperad.{w})
    (col : E ⟶ R) (v : K ⟶ newColours r) (m : K ⟶ E) (z : K ⟶ relabelled q) : Prop where
  comp_eq : z ≫ pullback.snd _ _ = v ≫ pullback.snd _ _
  exists_beside : ∃ b : K ⟶ E,
    IsTransportOf q PlainOperator.forgetColours (v ≫ pullback.fst _ _ ≫ r) b m ∧
      AreNaturallyEquivalentOver r (b ≫ col) (v ≫ pullback.fst _ _) ∧
        IsTransportOf q LabelledOperator.act (v ≫ pullback.snd _ _) b (z ≫ pullback.fst _ _)

variable {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}
  {v : K ⟶ newColours r} {m m' : K ⟶ E} {z z' : K ⟶ relabelled q}

namespace ActsWithValues

/-- Values of families with other parameters. -/
theorem comp_left {L : SSet.{w}} (k : L ⟶ K) (h : ActsWithValues q r col v m z) :
    ActsWithValues q r col (k ≫ v) (k ≫ m) (k ≫ z) := by
  obtain ⟨h, b, hb, hc, ha⟩ := h
  refine ⟨by rw [Category.assoc, h, Category.assoc], k ≫ b, ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using hb.comp_left k
  · simpa only [Category.assoc] using CatTransfer.areNaturallyEquivalentOver_comp_left k hc
  · simpa only [Category.assoc] using ha.comp_left k

variable (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ P : FactorisationOperad.{w}, ∃ F : (fibre q (nerveEquiv.symm
      (PlainOperator.besideModule.obj P)) : SSet.{w}) ⟶
      fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)),
    IsAssociatedFunctor q (nerve.edgeMk (PlainOperator.forgetColours.app P)) F ∧
      IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))

include hq hr hcc hid

/-- Equivalent modules have equivalent values. -/
theorem equivalent (h : ActsWithValues q r col v m z) (h' : ActsWithValues q r col v m' z')
    (e : AreNaturallyEquivalentOver q m m') :
    AreNaturallyEquivalentOver (pullback.snd _ _) z z' := by
  obtain ⟨h, b, hb, hc, ha⟩ := h
  obtain ⟨h', b', hb', hc', ha'⟩ := h'
  refine areNaturallyEquivalentOver_of_isPullback (.of_hasPullback _ _) hq (h.trans h'.symm)
    (ha.equivalent hq ha' ?_)
  exact areNaturallyEquivalentOver_of_isTransportOf (σ := PlainOperator.besideModule)
    (ρ := (Functor.const _).obj (PlainOperator.moduleObject 0)) hcol hq hr hcc hid hb hb'
    (CatTransfer.areNaturallyEquivalentOver_trans hr hc
      (CatTransfer.areNaturallyEquivalentOver_symm hr hc')) e

omit hq hr hcc hid in
/-- The value has the kept colours. -/
theorem kept (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    {κ : newColours r ⟶ R} (hκ : IsTransportOf r
      (Functor.whiskerRight LabelledOperator.act PlainOperator.colours) (pullback.snd _ _)
        (pullback.fst _ _) κ) (h : ActsWithValues q r col v m z) :
    AreNaturallyEquivalentOver r (z ≫ pullback.fst _ _ ≫ col) (v ≫ κ) := by
  obtain ⟨h, b, hb, hc, ha⟩ := h
  have h₁ := (ha.comp_right hcol hcc).equivalent hr (hκ.comp_left v) hc
  rwa [Category.assoc] at h₁

end ActsWithValues

/-- **Colours act on modules.** -/
theorem exists_actsWithValues (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hid : ∀ P : FactorisationOperad.{w}, ∃ F : (fibre q (nerveEquiv.symm
        (PlainOperator.besideModule.obj P)) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      IsAssociatedFunctor q (nerve.edgeMk (PlainOperator.forgetColours.app P)) F ∧
        IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))
    (v : K ⟶ newColours r) (m : K ⟶ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) :
      SSet.{w})) : ∃ z, ActsWithValues q r col v (m ≫ (fibre q _).ι) z := by
  have hm : (m ≫ (fibre q _).ι) ≫ q = (v ≫ pullback.fst _ _ ≫ r) ≫
      nerveMap ((Functor.const _).obj (PlainOperator.moduleObject 0)) := by
    refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (fibre_ι_comp q _)).trans ?_)
    ext
    rfl
  have hs : r ≫ nerveMap (PlainOperator.besideModule.{w} ⋙ PlainOperator.colours) = r := by
    ext; rfl
  obtain ⟨b, hb, hbc, -⟩ := exists_isTransportOf_of_colours (σ := PlainOperator.besideModule)
    (ρ := (Functor.const _).obj (PlainOperator.moduleObject 0)) (δ := PlainOperator.forgetColours)
    hcol hq hr hcc hid (c := v ≫ pullback.fst _ _) (t := v ≫ pullback.fst _ _ ≫ r)
    (by rw [Category.assoc, Category.assoc, Category.assoc, hs]) hm
  have hb' : b ≫ q = (v ≫ pullback.snd _ _) ≫
      nerveMap (LabelledOperator.colours ⋙ PlainOperator.besideModule) := by
    obtain ⟨H, hH, rfl, -⟩ := hb
    rw [Category.assoc, hH, ι₀_comp_assoc, ι₀_nerveHomotopy, Category.assoc, Category.assoc,
      pullback.condition_assoc, Category.assoc]
    rfl
  obtain ⟨z, hz⟩ := exists_isTransportOf hq LabelledOperator.act b (v ≫ pullback.snd _ _) hb'
  exact ⟨pullback.lift z _ hz.comp_eq, pullback.lift_snd _ _ _, b, hb, hbc, by
    rwa [pullback.lift_fst]⟩

/-- A map that keeps the colours keeps the values. -/
theorem ActsWithValues.comp_over {E' : SSet.{w}} {q' : E' ⟶ nerve PlainOperator.{w}} {col' : E' ⟶ R}
    (hr : IsCoCartesianFibration r) {Φ : E ⟶ E'} (hΦ : Φ ≫ q' = q)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (Φ.app _ e))
    (hΦc : AreNaturallyEquivalentOver r (Φ ≫ col') col) (h : ActsWithValues q r col v m z) :
    ActsWithValues q' r col' v (m ≫ Φ) (z ≫ relabelledMap Φ hΦ) := by
  obtain ⟨h, b, hb, hbc, ha⟩ := h
  refine ⟨?_, b ≫ Φ, hb.comp_over hΦ hc, ?_, ?_⟩
  · rw [Category.assoc, relabelledMap, pullback.lift_snd, h]
  · rw [Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_trans hr
      (CatTransfer.areNaturallyEquivalentOver_comp_left b hΦc) hbc
  · have := ha.comp_over hΦ hc
    rw [Category.assoc] at this ⊢
    rwa [relabelledMap, pullback.lift_fst]

/-- The values of an orbit embedding. -/
theorem actsWithValues_orbit (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
    (Y : OrbitEmbedding q r col y) :
    ActsWithValues q r col (𝟙 _) (SSet.const y ≫ (fibre q _).ι) Y.orbit := by
  have := hq.1
  have := hr.1
  refine ⟨by rw [Y.orbit_comp, Category.id_comp], pullback.fst _ _ ≫ Y.beside, ?_, ?_, ?_⟩
  · rw [Category.id_comp]
    have h := Y.isTransportOf_module.comp_left (pullback.fst r (nerveMap LabelledOperator.colours))
    refine h.congr_right hq (CatTransfer.areNaturallyEquivalentOver_comp_left _
      Y.module_equivalent.comp_fibre_ι)
  · rw [Category.assoc, Category.id_comp]
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (pullback.fst r (nerveMap LabelledOperator.colours)) Y.beside_colours
    rwa [Category.comp_id] at h
  · rw [Category.id_comp]
    exact Y.isTransportOf_orbit

end SatakeTheory.CoarseFunctor

end
