import Canon.Lemmas.SatakeTheory.Tori.Orbit.Exists

/-!
# Universal colours and the colours beside a module

The universal colours with an arrow from their value to a module keep the colours beside it: the
counit of the adjunction behind an embedding in the sections of colours is invertible there.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `SatakeTheory.CoarseFunctor.isInvertibleTransformation_counit_of_factors`: the counit of a right
  adjoint over the base of a map that keeps a factor of the fibres.
* `SatakeTheory.ColourEmbedding.isInvertibleTransformation_counit`: the counit on colours.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory LanglandsStatement

noncomputable section

namespace SatakeTheory

section Factors

variable {S : SSet.{u}} {M N : SSet.QCat.{u}} {C : SSet.{u}} {pM : M.obj ⟶ S}
  {pN : N.obj ⟶ S} {pC : C ⟶ S} {κ : M.obj ⟶ C} {γ : N.obj ⟶ C} {P : M ⟶ N} {ρ : N ⟶ M}

/-- **The counit keeps a factor.**  Let a map over the base keep a structure, and let the fibres be
products of it and of the fibres at ends, by transport.  Then the counit of every adjunction over
the base with this map is invertible on the structure. -/
theorem CoarseFunctor.isInvertibleTransformation_counit_of_factors
    (adj : InfinityCat.Adjunction P ρ) (hadj : adj.IsOver pM pN) (hM : IsCoCartesianFibration pM)
    (hN : IsCoCartesianFibration pN) (hC : IsCoCartesianFibration pC)
    (hPc : ∀ e, IsCoCartesianEdge pM e → IsCoCartesianEdge pN (P.hom.app _ e))
    (hκ : κ ≫ pC = pM) (hγ : γ ≫ pC = pN) (hκγ : AreNaturallyEquivalentOver pC (P.hom ≫ γ) κ)
    (hsplit : ∀ s : S _⦋0⦌, ∃ (t : S _⦋0⦌) (g : SSet.Edge s t)
      (a : (fibre pM s : SSet.{u}) ⟶ fibre pM t) (b : (fibre pN s : SSet.{u}) ⟶ fibre pN t),
      IsAssociatedFunctor pM g a ∧ IsAssociatedFunctor pN g b ∧
      IsEquivalence (lift (fibreMap κ hκ s) a) ∧ IsEquivalence (lift (fibreMap γ hγ s) b)) :
    IsInvertibleTransformation (adj.counit ≫ γ) := by
  have := hM.1
  have := hN.1
  have := hC.1
  have hP : P.hom ≫ pN = pM := hadj.1
  intro k
  let s := pN.app _ k
  obtain ⟨t, g, a, b, ha, hb, hA, hB⟩ := hsplit s
  have hMs := hA.1
  have hNs := hB.1
  have hMt := quasicategory_fibre pM t
  have hNt := quasicategory_fibre pN t
  have := quasicategory_fibre pC s
  have h₁ : AreNaturallyEquivalent (fibreMap P.hom hP s ≫ fibreMap γ hγ s) (fibreMap κ hκ s) := by
    have h := hκγ.fibreMap (p := pM) (hF := by rw [Category.assoc, hγ, hP]) (hG := hκ) s
    convert h using 1
    rw [← cancel_mono (fibre pC s).ι]
    simp [Straightening.fibreMap_ι, Straightening.fibreMap_ι_assoc]
  obtain ⟨-, hρ, hη, hε, hσ, hτ⟩ := id hadj
  obtain ⟨adj', hadj'⟩ := exists_adjunction_fibreMap hP hρ adj hη hε hσ hτ s
  have h := isInvertibleTransformation_counit_of_factor (A := ⟨(fibre pM s : SSet.{u}), hMs⟩)
    (B := ⟨(fibre pN s : SSet.{u}), hNs⟩) (A₀ := ⟨(fibre pM t : SSet.{u}), hMt⟩)
    (B₀ := ⟨(fibre pN t : SSet.{u}), hNt⟩) (L := ObjectProperty.homMk (fibreMap P.hom hP s))
    (L₀ := ObjectProperty.homMk (fibreMap P.hom hP t)) hA hB h₁
    (ha.areNaturallyEquivalent_comp_fibreMap hN P.hom hP hPc hb).symm adj'
  refine isInvertibleEdge_of_edge_eq ?_
    ((h ⟨k, mem_fibre_of_app_eq (𝟙 _) (by simp [s])⟩).map (fibre pC _).ι)
  change (fibre pC _).ι.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
  rw [← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  rw [Category.assoc, Category.assoc, Straightening.fibreMap_ι, reassoc_of% hadj',
    lift_whiskerRight_assoc]
  exact congrArg (fun c : Δ[1] ⟶ N.obj => lift c (𝟙 Δ[1]) ≫ adj.counit ≫ γ)
    (const_comp _ (fibre pN _).ι)

end Factors

section Colours

variable {O C D : Type u} [Category.{0} O] [Category.{0} C] [Category.{0} D] {A : O ⥤ C}
  {E R R' E' : SSet.{u}} {q : E ⟶ nerve O} {r : R ⟶ nerve C} {col : E ⟶ R} {ν : D ⥤ C} {w : D ⥤ O}
  {aR : R' ⟶ R} {pR : R' ⟶ nerve D} {aE : E' ⟶ E} {pE : E' ⟶ nerve D} {θ : ν ⟶ w ⋙ A}

/-- **The counit of values of colours keeps the other colours** when the fibres of both families are
products. -/
theorem CoarseFunctor.isInvertibleTransformation_counit_of_colours (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap A)
    (sR : IsPullback aR pR r (nerveMap ν)) (sE : IsPullback aE pE q (nerveMap w))
    {hR' : Quasicategory R'} {hE' : Quasicategory E'} {P : R' ⟶ E'} {ρ : E' ⟶ R'}
    (adj : InfinityCat.Adjunction (C := (⟨R', hR'⟩ : SSet.QCat.{u})) (D := ⟨E', hE'⟩)
      (ObjectProperty.homMk P) (ObjectProperty.homMk ρ)) (hadj : adj.IsOver pR pE)
    (hPc : ∀ e, IsCoCartesianEdge pR e → IsCoCartesianEdge pE (P.app _ e)) {κ : R' ⟶ R}
    (hκ : IsTransportOf r θ pR aR κ) (hPκ : AreNaturallyEquivalentOver r (P ≫ aE ≫ col) κ)
    {Y : D → D} (g : ∀ X, X ⟶ Y X)
    (hR : ∀ X, ∃ (T : (fibre r (nerveEquiv.symm (ν.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm ((w ⋙ A).obj X)))
        (T' : (fibre r (nerveEquiv.symm (ν.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm (ν.obj (Y X)))),
      IsAssociatedFunctor r (nerve.edgeMk (θ.app X)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (ν.map (g X))) T' ∧ IsEquivalence (lift T T'))
    (hE : ∀ X, ∃ F : (fibre q (nerveEquiv.symm (w.obj X)) : SSet.{u}) ⟶
          fibre q (nerveEquiv.symm (w.obj (Y X))),
      IsAssociatedFunctor q (nerve.edgeMk (w.map (g X))) F ∧
        IsEquivalence (lift (colourMap hcol _) F)) :
    IsInvertibleTransformation (adj.counit ≫ aE ≫ col) := by
  have sC := IsPullback.of_hasPullback r (nerveMap (w ⋙ A))
  have hpR : IsCoCartesianFibration pR := .of_isPullback sR hr
  have hpE : IsCoCartesianFibration pE := .of_isPullback sE hq
  have hpC : IsCoCartesianFibration (pullback.snd r (nerveMap (w ⋙ A))) := .of_isPullback sC hr
  let κ' : R' ⟶ pullback r (nerveMap (w ⋙ A)) := pullback.lift κ pR hκ.comp_eq
  let γ : E' ⟶ pullback r (nerveMap (w ⋙ A)) := pullback.lift (aE ≫ col) pE (by
    rw [Category.assoc, hcol, sE.w_assoc]
    rfl)
  have hP : P ≫ pE = pR := hadj.1
  have hκγ : AreNaturallyEquivalentOver (pullback.snd _ _) (P ≫ γ) κ' :=
    areNaturallyEquivalentOver_of_isPullback sC hr
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hP])
      (by rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst])
  have h := isInvertibleTransformation_counit_of_factors adj hadj hpR hpE hpC hPc
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) hκγ fun s => by
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
      obtain ⟨a, ha⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpR
        (nerve.edgeMk (g X))
      obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpE
        (nerve.edgeMk (g X))
      obtain ⟨T₁, T₂, hT₁, hT₂, hT₁₂⟩ := hR X
      obtain ⟨F, hF, hcF⟩ := hE X
      exact ⟨_, nerve.edgeMk (g X), a, b, ha, hb,
        isEquivalence_lift_kept hr sR sC _ (by rw [pullback.lift_fst]; exact hκ) (g X) hT₁ hT₂
          hT₁₂ ha,
        isEquivalence_lift_colours_baseChange hq hr hcol sE sC _ (pullback.lift_fst _ _ _)
          (g X) hF hcF hb⟩
  have := hr.1
  have := hpC.1
  have := quasicategory_of_innerFibration r
  have := quasicategory_of_innerFibration (pullback.snd r (nerveMap (w ⋙ A)))
  simpa only [γ, Category.assoc, pullback.lift_fst] using
    h.image (pullback.fst r (nerveMap (w ⋙ A)))

end Colours

/-- **The counit behind an embedding keeps the colours beside the module** when the fibres of the
family and of its colours are products. -/
theorem ColourEmbedding.isInvertibleTransformation_counit {E R : SSet.{w}}
    {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}
    (Y : ColourEmbedding q r col) (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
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
            IsEquivalence (lift T T')) :
    IsInvertibleTransformation (Y.adjunction.counit ≫ pullback.fst _ _ ≫ col) :=
  CoarseFunctor.isInvertibleTransformation_counit_of_colours hq hr hcol
    (IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w}))
    (IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel.{w})) Y.adjunction Y.isOver
    (fun _ => Y.isCoCartesianEdge_orbit) Y.isTransportOf_kept Y.orbit_kept
    LabelledOperator.toModuleAlone hR fun X =>
      hid (LabelledOperator.relabel.map X.toModuleAlone) (fun _ => rfl) Function.bijective_id

end SatakeTheory

end
