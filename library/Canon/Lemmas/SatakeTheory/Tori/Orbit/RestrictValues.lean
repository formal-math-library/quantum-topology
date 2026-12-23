import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# The pullback of modules to new labels

In the part without scalars of a family over the operators of Hecke actions, the pullback of the
modules of an embedding by orbits to new labels is what transport in the whole family gives.

## Main results

* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_pairValue`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.ColourEmbedding

variable {A R K : SSet.{w}} {Q : A ⟶ nerve HeckeActionOperad.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : pullback Q (nerveMap PlainOperator.toHecke) ⟶ R}
  (Y : ColourEmbedding (pullback.snd Q (nerveMap PlainOperator.toHecke)) r col)

/-- **The pullback of modules to new labels** is known from transport along the map of labels. -/
theorem areNaturallyEquivalent_pairValue (hQ : IsCoCartesianFibration Q) {T : LabelledOperator.{w}}
    {d : (fibre (nerveMap LabelledOperator.proj)
      (nerveEquiv.symm (LabelledOperator.proj.obj T)) : SSet.{w}) _⦋0⦌}
    (hd : (fibre _ _).ι.app _ d = nerveEquiv.symm T)
    {a : K ⟶ fibre (pullback.snd Q (nerveMap PlainOperator.toHecke)) (nerveEquiv.symm _)}
    {b : K ⟶ fibre (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)) ((fibre _ _).ι.app _ d)}
    {a' : K ⟶ fibre Q (nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.proj.obj T)))}
    {b' : K ⟶ fibre Q
      (nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj T)))}
    (ha : a ≫ (fibre _ _).ι ≫ pullback.fst _ _ = a' ≫ (fibre _ _).ι)
    (hb : b ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = b' ≫ (fibre _ _).ι)
    (h : Carries Q (PlainOperator.toHecke.map (LabelledOperator.toRelabel.app T)) a' b') :
    AreNaturallyEquivalent (a ≫ SectionFamily.pairValue d Y.restrict Y.restrict_comp) b := by
  have sq := IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke)
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz sq)
    (s := (fibre _ _).ι.app _ d)
    (v := nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj T)))
    ((congrArg _ hd).trans (ComposableArrows.ext₀ rfl))
  have h₁ := ((((Y.isTransportOf_restrict.comp_left (SectionFamily.fibrePairs d _)).comp_right
    sq.w fun _ => hQ.isCoCartesianEdge_app_of_isPullback sq).comp_left a).of_eq
    (t' := SSet.const (nerveEquiv.symm T)) (s' := a' ≫ (fibre _ _).ι)
    (e' := (a ≫ SectionFamily.pairValue d Y.restrict Y.restrict_comp ≫ e.hom) ≫ (fibre _ _).ι)
    ?_ ?_ ?_).carries
  · refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp ((h₁.unique hQ h).comp_right e.inv)
    · rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · refine (Iso.comp_inv_eq e).2 ((cancel_mono (fibre _ _).ι).1 ?_)
      rw [Category.assoc, he, hb]
  · exact (congrArg (a ≫ ·) (SectionFamily.fibrePairs_snd d)).trans
      ((comp_const _ _).trans (congrArg SSet.const hd))
  · rw [← ha]
    exact congrArg (a ≫ · ≫ _) (SectionFamily.fibrePairs_fst d)
  · have h₂ : CommSq (SectionFamily.pairValue d Y.restrict Y.restrict_comp) _ _ _ :=
      ⟨SectionFamily.pairValue_ι _ _ _⟩
    exact (congrArg (a ≫ ·) (h₂.horiz_comp ⟨he⟩).w.symm).trans (Category.assoc _ _ _).symm

end SatakeTheory.ColourEmbedding

end
