import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorFamilies

/-!
# Transport of sheaves as a left adjoint of pullback after a tensor product

Let a family of sheaves on spaces over operations be a coCartesian fibration over the operators, and
let pullback from the points over an output to those over the operation have a left adjoint after
all base changes.  The sheaf at this output of a transport is then the value of the left adjoint at
the tensor product of the pullbacks of the sheaves at the inputs.  So maps out of a transport are
maps out of this tensor product.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main results

* `SatakeTheory.exists_isSheafPush_adjunction`: push-forward is left adjoint to pullback.
* `SatakeTheory.exists_transport_colourSheaf`, `SatakeTheory.exists_sheafTransport_adjunction`: the
  formula for transport.
-/

universe u

open CategoryTheory Limits SSet CartesianMonoidalCategory DerivedGeometry InfinityCat
  LanglandsSpectral LanglandsTheory SymmetricMonoidalInfinityCategory LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- **Sheaves push forward** along universally left adjointable maps, left adjoint to pullback. -/
theorem exists_isSheafPush_adjunction {k : Type u} [Field k] [CharZero k] {X V : Prestack k}
    {φ : X ⟶ V} (hφ : Prestack.IsUniversallyLeftAdjointable φ) :
    ∃ l, IsSheafPush φ l ∧ Nonempty ((hoFunctor.map l).toFunctor ⊣ Prestack.sheafPullback φ) := by
  obtain ⟨hV, hX, hf, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hφ
  refine ⟨l.hom, ⟨adj.isColimitCocone_comp, fun h => ?_,
    fun h => exists_isUniversalTransformation_push hf adj h⟩, ⟨adj.homotopyCategoryAdjunction⟩⟩
  have : (HoCat.functor (underlyingFunctor hf)).IsEquivalence :=
    isEquivalence_hoFunctor_map (F := (underlyingFunctor hf).hom) h
  have := adj.homotopyCategoryAdjunction.isEquivalence_left_of_isEquivalence_right
  exact adj.isEquivalence_of_isEquivalence_functor

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {Y Z : FactorisationOperad.{u + 1}}
  {f : Y ⟶ Z} (M : ∀ c, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
  (hM : ∀ c, Prestack.IsUniversallyLeftAdjointable (M c).toOutput)

include hM

/-- **Transport of sheaves along an operator** is, at each output, the tensor product of the
pullbacks of the sheaves at its inputs, followed by a push-forward. -/
theorem exists_transport_colourSheaf (c : Fin Z.index.card) :
    ∃ x pr b t l, IsPointwiseTensorOf (Prestack.qcohProj (outputPrestack hV f c))
        (fun i => colourSheaf hV Y ((M c).input i) ≫ Prestack.underlyingPullback ((M c).toInput i))
          x pr b t ∧
      IsSheafPush (M c).toOutput l ∧
      Nonempty ((hoFunctor.map l).toFunctor ⊣ Prestack.sheafPullback (M c).toOutput) ∧
      AreNaturallyEquivalent ((chosenTransport hq f).functor.hom ≫ colourSheaf hV Z c) (b ≫ l) := by
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have := quasicategory_dgAlgebra k
  have := fun X : Prestack k =>
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) X
  choose l hl adj using fun c => exists_isSheafPush_adjunction (hM c)
  choose x pr b t ht using fun c => exists_isPointwiseTensorOf
    (Prestack.qcohProj (outputPrestack hV f c)) fun i =>
      colourSheaf hV Y ((M c).input i) ≫ Prestack.underlyingPullback ((M c).toInput i)
  obtain ⟨b', hb'⟩ := exists_hom_positionSheaf hV (σ₀ := ComposableArrows.mk₀ Z) fun c => b c ≫ l c
  obtain ⟨E, hE, hE₀, hE₁, hEu⟩ := exists_family_of_sheaves hV M (a' := fromFibre Y) (b' := b')
    fun c => by
      obtain ⟨u, hu⟩ := (hl c).exists_universal (ht c)
      exact ⟨x c, pr c, u, hb' c ▸ hu⟩
  have hY : Quasicategory (tupleFibre (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) :=
      (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Z).2.1
  have h₀ : Carries (sheafFamily.proj ω a) f (fromFibre Y ≫ toFibre _ _ _ _)
      (b' ≫ toFibre _ _ _ _) :=
    ⟨E, ⟨hE, fun v => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_isUniversalEdge (leftFibrations_dgLift hV) (hEu v)))⟩, hE₀, hE₁⟩
  have h₁ := ((carries_chosenTransport hq f).unique hq
    (h₀.of_source (fromFibre_toFibre Y).symm)).comp_right (colourSheaf hV Z c)
  have h₂ := (toFibre_fromFibre (ω := ω) (a := a) Z).symm.comp_left b'
  exact ⟨x c, pr c, b c, t c, l c, ht c, hl c, adj c, h₁.trans
    ((congrArg (AreNaturallyEquivalent _) (hb' c)).mp
      (h₂.comp_right (positionSheaf hV (.mk₀ Z) c)))⟩

/-- **Transport of sheaves along an operator** on homotopy categories: the push-forward is left
adjoint to pullback. -/
theorem exists_sheafTransport_adjunction (c : Fin Z.index.card) :
    ∃ x pr b t, IsPointwiseTensorOf (Prestack.qcohProj (outputPrestack hV f c))
        (fun i => colourSheaf hV Y ((M c).input i) ≫ Prestack.underlyingPullback ((M c).toInput i))
          x pr b t ∧
      ∃ (L : hoFunctor.obj (Prestack.QCoh (outputPrestack hV f c)) ⥤ _)
        (_ : L ⊣ Prestack.sheafPullback (M c).toOutput),
        Nonempty (sheafTransport hq f ⋙ colourSheafHo hV Z c ≅
          (hoFunctor.map b).toFunctor ⋙ L) := by
  obtain ⟨x, pr, b, t, l, ht, -, ⟨adj⟩, e⟩ := exists_transport_colourSheaf hV hq M hM c
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat ω a Y)
    (hD := Prestack.isStableCategory_qcoh _) e
  exact ⟨x, pr, b, t, ht, (hoFunctor.map l).toFunctor, adj,
    ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))⟩⟩

end SatakeTheory

end
