import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.Detection
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PartColimits
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues

/-!
# Universal colours of a torus preserve small colimits

Let the modules of a family be the sheaves on the local systems of a torus with tuples of points,
and let the orbit of colours send characters to their restrictions to these tuples.  The universal
colours are the right adjoint of the orbit.  They preserve small colimits, as their parts for the
families of characters do.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.HasCharacterValues.preservesSmallColimits_adjoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite CartesianMonoidalCategory SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory
  MonoidalCategory InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {BG : Prestack k} {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {η : classifyingPoints k Hd ⟶ BG.obj}
  {Λ : Type u} [AddCommGroup Λ]
  {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
  {colA : plainPart Q ⟶ representationFamily X BG}
  {Y : ColourEmbedding (plainProj Q) (representationFamily.proj X BG) colA}

/-- **The universal colours of a torus preserve small colimits.** -/
theorem HasCharacterValues.preservesSmallColimits_adjoint (hη : IsClassifyingStack k Hd η)
    (hHd : HopfAlgebra.IsReductive k Hd) (hW : IsPerfectArtinStack (localSystems X BG))
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l) : SheafClasses BG))
    [InnerFibration (plainProj Q)] (hD : ∀ n, IsEquivalence (D n)) (h : HasCharacterValues ψ D Y)
    {s m : ℕ} (l : Fin s → Fin (m + 1)) :
    SSet.PreservesSmallColimits.{u} (fibreMap Y.adjoint Y.isOver.2.1
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG l
  obtain ⟨M, hM, hM'⟩ := exists_relabelled ⟨PlainOperator.moduleObject s, m, l⟩ (hD (m + 1))
  have := hE.1
  have := hE.2.1
  have := hM.1
  have := hM.2.1
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m)))
  let χ : (Labels.{u} m → Λ) → (SheafClasses (spreadPrestack X BG (Labels.{u} m)))ˣ := fun c =>
    characterClass X ψ (Labels m) (.ofAdd c)
  let χ' : (Labels.{u} m → Λ) → (SheafClasses (localSystemsWithTuples X BG (Labels.{u} m)))ˣ :=
    fun c => Units.map (pullbackClass (restrictToTuple X BG (Labels m))) (χ c)
  choose O hO using fun c => exists_sheafClass_eq (χ c).val
  choose O' hO' using fun c => exists_sheafClass_eq (χ c)⁻¹.val
  choose N hN using fun c => exists_sheafClass_eq (χ' c).val
  choose N' hN' using fun c => exists_sheafClass_eq (χ' c)⁻¹.val
  obtain ⟨G, adj, hG, -⟩ :=
    CoarseFunctor.exists_cocontinuous_pushforward_reductive (J := Labels.{u} m) hη hHd hW hq
  choose P hP hPG using fun c => exists_adjunction_twistedPullback hq hT (O := O c) (O' := O' c)
    ((congrArg₂ (· * ·) (hO c) (hO' c)).trans (χ c).mul_inv) adj
  choose κ hκ hκ' using fun c => exists_adjunction_twistedPullback_prodSnd hq hW
    (tuplesDeRham X (Labels.{u} m)) hT' (O := N c) (O' := N' c)
      ((congrArg₂ (· * ·) (hN c) (hN' c)).trans (χ' c).mul_inv)
  have hs : restrictToTuple X BG (Labels.{u} m) ≫ spreadProj X BG (Labels.{u} m) =
      prod.snd (localSystems X BG) (tuplesDeRham X (Labels.{u} m)) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (restrictToTuple_spreadProj X BG _))
  have : Quasicategory ((spreadSheaves X BG).obj (ULift.up ⟨Labels m⟩)) := hE.1
  obtain ⟨P₀, hP₀, hc⟩ := exists_characterParts hq X ψ
    (LanglandsSpectral.isPresentable_spreadSheaves X hη hHd (ULift.up ⟨Labels m⟩))
    (fun _ => isZero_of_characters X ψ hη hψ) hT hO
  obtain ⟨P', hP', hc'⟩ := exists_adjunctions_comp_of_isEquivalence
    (C := underlyingQCat (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m))))
    (D := ⟨_, hE.2.1⟩) (E := ObjectProperty.homMk E) hE hP₀ hc
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (tuplesDeRham X (Labels.{u} m)))).obj :=
    (underlyingQCat _).property
  refine preservesSmallColimits_of_jointlyConservative (fun c => (P' c).hom) hc'
    (FurtherTheory.hasSmallColimits_of_isEquivalence hE (Prestack.isCocomplete_qcoh _))
    (fun c => ?_) fun c => ?_
  · obtain ⟨F, ⟨a⟩, ⟨a'⟩, -⟩ := exists_adjoints_of_isEquivalence
      (C := underlyingQCat (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m))))
      (D := ⟨_, hE.2.1⟩) (Φ := ObjectProperty.homMk E) hE
    obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩
    obtain ⟨a'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a'⟩
    obtain ⟨b⟩ := (hP c).some.nonempty_comp a
    exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      ((hP' c).some.areNaturallyEquivalent_right b (areNaturallyEquivalent_refl _))).2
        (PresentableObj.preservesSmallColimits_comp
          (InfinityCat.preservesSmallColimits_of_adjunction a') (hPG c hG))
  · refine Y.preservesSmallColimits_adjoint_comp (hP' c).some (hκ c).some (hκ' c) hM ?_
    have e := areNaturallyEquivalent_twistedPullback_comp hq (f := spreadProj X BG (Labels.{u} m))
      hT (restrictToTuple X BG (Labels m)) hT' (O := O c) (N := N c)
      ((hN c).trans (congrArg (pullbackClass _) (hO c).symm))
    rw [hs] at e
    exact (e.symm.comp_right M).trans (h l hE' hM' hq hT c (hO c)).symm

end SatakeTheory.Tori
