import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportColimits
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves

/-!
# Colimits of sheaves over tuples of colours

In a family of all sheaves on spaces over the operations colimits over a tuple are found at its
colours, and transport along an operator keeps colimits in one input of each output and sifted
colimits in all of them.

See more: Lurie, *Higher algebra*, Definition 3.1.1.18.

## Main results

* `SatakeTheory.isColimitCocone_of_colourSheaf`: colimits are found at the colours.
* `SatakeTheory.exists_sheafTransport_push`: transport along an operator.
* `SatakeTheory.isColimitCocone_sheafTransport`, `SatakeTheory.preservesColimitsOfShape_sheafTransport`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V K : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
  {Y Z : FactorisationOperad.{u + 1}}

/-- **Colimits over a tuple are found at its colours.** -/
theorem isColimitCocone_of_colourSheaf
    {D : K ⊗ Δ[1] ⟶ (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {d : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hD : ι₁ ≫ D = SSet.const d) (h : ∀ i, InfinityCat.IsColimitCocone (D ≫ colourSheaf hV Y i)
      ((colourSheaf hV Y i).app _ d)) : InfinityCat.IsColimitCocone D d := by
  have hE := isEquivalence_fromFibre (ω := ω) (a := a) Y
  have := fun i => Prestack.quasicategory_qcoh
    (positionPrestack (π := FactorisationOperad.toFinPtd) hV (.mk₀ Y) i)
  exact (hE.isColimitCocone_comp_iff hD).1 (IsColimitCocone.of_isLimit_fan
    (isLimitPositionSheaf hV (.mk₀ Y)) (ι₁_comp_comp_eq_const _ hD) h)

variable (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {f : Y ⟶ Z}
  (M : ∀ c, OutputMaps (π := FactorisationOperad.toFinPtd) hV f c)
  (hM : ∀ c, Prestack.IsUniversallyLeftAdjointable (M c).toOutput)
  {T : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
    fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z)}
  (hT : Carries (sheafFamily.proj ω a) f (𝟙 _) T)

include hq hM hT

/-- **Transport along an operator** pushes forward, at each output, the tensor product of the
pullbacks of the sheaves at its inputs. -/
theorem exists_sheafTransport_push (c : Fin Z.index.card) :
    ∃ l x pr b t, IsSheafPush (M c).toOutput l ∧
      IsPointwiseTensorOf (Prestack.qcohProj
        (outputPrestack (π := FactorisationOperad.toFinPtd) hV f c))
        (fun i => colourSheaf hV Y ((M c).input i) ≫
          Prestack.underlyingPullback ((M c).toInput i)) x pr b t ∧
      AreNaturallyEquivalent (T ≫ colourSheaf hV Z c) (b ≫ l) := by
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have := quasicategory_dgAlgebra k
  have := fun X : Prestack k =>
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) X
  have : Quasicategory (tupleFibre (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) :=
      (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Z).2.1
  choose l hl using fun c => exists_isSheafPush (hM c)
  choose x pr b t ht using fun c => exists_isPointwiseTensorOf
    (Prestack.qcohProj (outputPrestack (π := FactorisationOperad.toFinPtd) hV f c)) fun i =>
      colourSheaf hV Y ((M c).input i) ≫ Prestack.underlyingPullback ((M c).toInput i)
  obtain ⟨b', hb'⟩ := exists_hom_positionSheaf (π := FactorisationOperad.toFinPtd) hV
    (σ₀ := ComposableArrows.mk₀ Z) fun c => b c ≫ l c
  obtain ⟨E, hE, hE₀, hE₁, hEu⟩ := exists_family_of_sheaves (π := FactorisationOperad.toFinPtd) hV M
    (a' := fromFibre Y) (b' := b') fun c => by
      obtain ⟨u, hu⟩ := (hl c).exists_universal (ht c)
      exact ⟨x c, pr c, u, hb' c ▸ hu⟩
  have h₀ : Carries (sheafFamily.proj ω a) f (fromFibre Y ≫ toFibre _ _ _ _)
      (b' ≫ toFibre _ _ _ _) :=
    ⟨E, ⟨hE, fun v => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_isUniversalEdge (leftFibrations_dgLift hV) (hEu v)))⟩, hE₀, hE₁⟩
  have h₁ := hT.unique hq (h₀.of_source (fromFibre_toFibre Y).symm)
  have h₂ := ((toFibre_fromFibre (ω := ω) (a := a) Z).symm.comp_left b').comp_right
    (positionSheaf hV (.mk₀ Z) c)
  exact ⟨l c, x c, pr c, b c, t c, hl c, ht c,
    (h₁.comp_right _).trans ((congrArg (AreNaturallyEquivalent _) (hb' c)).mp h₂)⟩

variable (hK : ∀ n, Small.{u} (K.obj n))

include hK

/-- **Transport keeps colimits in one input**, when the sheaves at the others are constant up to
equivalence. -/
theorem isColimitCocone_sheafTransport
    {D : K ⊗ Δ[1] ⟶ (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {d : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hD : ι₁ ≫ D = SSet.const d)
    (h : ∀ c, ∃ i, f.index i = some c ∧
      InfinityCat.IsColimitCocone (D ≫ colourSheaf hV Y i) ((colourSheaf hV Y i).app _ d) ∧
      ∀ j ≠ i, f.index j = some c → HasInvertibleLegs (D ≫ colourSheaf hV Y j)) :
    InfinityCat.IsColimitCocone (D ≫ T) (T.app _ d) := by
  refine isColimitCocone_of_colourSheaf hV (ι₁_comp_comp_eq_const T hD) fun c => ?_
  obtain ⟨l, x, pr, b, t, hl, ht, e⟩ := exists_sheafTransport_push hV hq M hM hT c
  have := Prestack.quasicategory_qcoh (colourPrestack hV Z c)
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hD).2
    (hl.isColimitCocone (h := D ≫ b) (x := b.app _ d) ?_)
  obtain ⟨i, hi, hc, hj⟩ := h c
  obtain ⟨i, rfl⟩ := ((M c).mem_range i).1 hi
  exact isColimitCocone_tensorPullback ht hK hD i hc fun j hji =>
    hj ((M c).input j) (fun e => hji ((M c).strictMono.injective e))
      (((M c).mem_range _).2 ⟨j, rfl⟩)

/-- **Transport keeps sifted colimits.** -/
theorem preservesColimitsOfShape_sheafTransport (hKs : InfinityCat.IsSifted K) :
    InfinityCat.PreservesColimitsOfShape K T := by
  intro D d hd
  refine isColimitCocone_of_colourSheaf hV (ι₁_comp_comp_eq_const T hd.1) fun c => ?_
  obtain ⟨l, x, pr, b, t, hl, ht, e⟩ := exists_sheafTransport_push hV hq M hM hT c
  have := Prestack.quasicategory_qcoh (colourPrestack hV Z c)
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hd.1).2
    (hl.isColimitCocone (h := D ≫ b) (x := b.app _ d) ?_)
  refine isColimitCocone_tensorPullback_of_isSifted ht hK hd.1 hKs fun i => ?_
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have := Prestack.quasicategory_qcoh (colourPrestack hV Y ((M c).input i))
  exact (preservesSmallColimits_iff.{u} _).1 (preservesSmallColimits_colourSheaf hV Y _) K hK _ _ hd

end SatakeTheory

end
