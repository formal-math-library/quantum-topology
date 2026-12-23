import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.OneColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RestrictedOrbits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Sections of colours and operators with one colour

Two families over the operators of Hecke actions are isomorphic over the operators with at most one
colour.  Then the parts over a map `S` of colours give the same sections of colours at the objects
over the module without labels.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isPullback_plainPart`: the part of a family over a map of colours
  and some operators.
* `SatakeTheory.CoarseFunctor.equivalent_sections_of_iso`: the sections of colours.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {A A' Q R N : SSet.{w}} {QA : A ⟶ nerve HeckeActionOperad.{w}}
  {QA' : A' ⟶ nerve HeckeActionOperad.{w}} {cA : A ⟶ Q} {cA' : A' ⟶ Q} {S : R ⟶ Q}
  {r : R ⟶ nerve FactorisationOperad.{w}}

/-- The part of a family over a map of colours, over some of the operators without scalars. -/
theorem exists_isPullback_plainPart {A₁ E₀ : SSet.{w}} {P : ObjectProperty PlainOperator.{w}}
    {p₁ : A₁ ⟶ A} {π₁ : A₁ ⟶ nerve P.FullSubcategory} {f : E₀ ⟶ A₁} {g : E₀ ⟶ R}
    (s₁ : IsPullback p₁ π₁ QA (nerveMap (P.ι ⋙ PlainOperator.toHecke)))
    (s₀ : IsPullback f g (p₁ ≫ cA) S) :
    ∃ a : E₀ ⟶ plainPart (pullback.fst cA S ≫ QA),
      a ≫ pullback.fst _ _ ≫ pullback.fst _ _ = f ≫ p₁ ∧
        a ≫ pullback.fst _ _ ≫ pullback.snd _ _ = g ∧
          IsPullback a (f ≫ π₁) (plainProj (pullback.fst cA S ≫ QA)) (nerveMap P.ι) := by
  have s := (IsPullback.of_hasPullback cA S).flip
  have t := IsPullback.of_hasPullback (pullback.fst cA S ≫ QA) (nerveMap PlainOperator.toHecke.{w})
  refine ⟨_, ?_, ?_, .of_right' (((IsPullback.of_right' s₀.flip s).paste_vert s₁ :)) t⟩
  · exact (t.lift_fst_assoc _ _ _ _).trans (s.lift_snd _ _ _)
  · exact (t.lift_fst_assoc _ _ _ _).trans (s.lift_fst _ _ _)

/-- **The sections of colours at the objects over the module without labels** agree for two families
that agree over the operators with at most one colour. -/
theorem equivalent_sections_of_iso (hr : IsCoCartesianFibration r)
    (hQ : IsCoCartesianFibration (pullback.fst cA S ≫ QA))
    (hQ' : IsCoCartesianFibration (pullback.fst cA' S ≫ QA'))
    (hcol : pullback.snd cA S ≫ r =
      (pullback.fst cA S ≫ QA) ≫ nerveMap HeckeActionOperad.algebraPart)
    (hcc : ∀ e, IsCoCartesianEdge (pullback.fst cA S ≫ QA) e →
      IsCoCartesianEdge r ((pullback.snd cA S).app _ e))
    (hid : ∀ P : FactorisationOperad.{w}, ∃ F : (fibre (plainProj (pullback.fst cA S ≫ QA))
          (nerveEquiv.symm (PlainOperator.besideModule.obj P)) : SSet.{w}) ⟶
        fibre (plainProj (pullback.fst cA S ≫ QA)) (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      IsAssociatedFunctor (plainProj (pullback.fst cA S ≫ QA))
          (nerve.edgeMk (PlainOperator.forgetColours.app P)) F ∧
        IsEquivalence (lift (colourMap (plainPart_colours hcol) _) F))
    {e : pullback QA (nerveMap oneColourToHecke) ≅ pullback QA' (nerveMap oneColourToHecke)}
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (hec : e.hom ≫ pullback.fst _ _ ≫ cA' = pullback.fst _ _ ≫ cA)
    {i : N ⟶ fibre (plainProj (pullback.fst cA S ≫ QA))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {i' : N ⟶ fibre (plainProj (pullback.fst cA' S ≫ QA'))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : ∀ z : N ⟶ pullback QA (nerveMap oneColourToHecke),
      z ≫ pullback.fst _ _ = i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ →
        z ≫ e.hom ≫ pullback.fst _ _ =
          i' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    (hm : Mono ((fibre (plainProj (pullback.fst cA' S ≫ QA'))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _))
    {x : N _⦋0⦌}
    (Y : OrbitEmbedding (plainProj (pullback.fst cA S ≫ QA)) r
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ x))
    (Y' : OrbitEmbedding (plainProj (pullback.fst cA' S ≫ QA')) r
      (pullback.fst _ _ ≫ pullback.snd _ S) (i'.app _ x)) :
    AreNaturallyEquivalent (i ≫ fibreMap Y.map Y.map_proj _)
      (i' ≫ fibreMap Y'.map Y'.map_proj _) := by
  have s₁ := IsPullback.of_hasPullback QA (nerveMap oneColourToHecke.{w})
  have s₁' : IsPullback (e.hom ≫ pullback.fst _ _) (pullback.snd QA _) QA'
      (nerveMap oneColourToHecke.{w}) := by
    have h := (IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩).paste_horiz
      (.of_hasPullback QA' (nerveMap oneColourToHecke.{w}))
    rwa [Category.id_comp] at h
  have s₀ := IsPullback.of_hasPullback (pullback.fst QA (nerveMap oneColourToHecke.{w}) ≫ cA) S
  have s₀' : IsPullback (pullback.fst (pullback.fst QA _ ≫ cA) S) (pullback.snd _ _)
      ((e.hom ≫ pullback.fst _ _) ≫ cA') S := by
    rw [Category.assoc, hec]
    exact s₀
  obtain ⟨a, ha, hac, s⟩ := exists_isPullback_plainPart s₁ s₀
  obtain ⟨a', ha', hac', s'⟩ := exists_isPullback_plainPart s₁' s₀'
  have h₀ : IsOneColour (PlainOperator.moduleObject.{w} 0) := Nat.zero_le _
  have hi₀ := (Category.assoc i (fibre _ _).ι (plainProj (pullback.fst cA S ≫ QA))).trans
    ((congrArg (i ≫ ·) (fibre_ι_comp _ _)).trans ((comp_const _ _).trans (const_nerveMap h₀).symm))
  refine equivalent_sections s s' h₀ (fun _ => Nat.le_refl 1) (fun _ => Nat.zero_le _)
    (.of_isPullback (.of_hasPullback _ _) hQ) (.of_isPullback (.of_hasPullback _ _) hQ') hr
    (plainPart_colours hcol) (isCoCartesianEdge_plainPart_colours hQ hcc) hid
    (hac.trans hac'.symm) (i₀ := s.lift _ _ hi₀) (s.lift_fst _ _ _) ?_ (s.lift_snd _ _ _) Y Y'
  have h : (s.lift _ _ hi₀ ≫ a') ≫ plainProj (pullback.fst cA' S ≫ QA') =
      SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)) := by
    rw [Category.assoc, s'.w, s.lift_snd_assoc]
    exact const_nerveMap h₀
  have h' := Subcomplex.lift_ι _ (range_le_fibre _ _ _ h)
  refine h'.symm.trans (congrArg (· ≫ _) (hm.right_cancellation _ _ ?_))
  rw [reassoc_of% h', ha', ← Category.assoc]
  exact hi _ (by rw [Category.assoc, ← ha, s.lift_fst_assoc, Category.assoc])

end SatakeTheory.CoarseFunctor

end
