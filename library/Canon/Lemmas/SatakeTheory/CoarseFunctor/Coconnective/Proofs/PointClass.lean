import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PowerParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# The skyscraper sheaf at a point

Let `p : P ⟶ S` be a left fibration, injective on points, whose pullback of sheaves has left
adjoints universally, such as a point of the de Rham prestack of a power of a proper curve.  The
left adjoint takes the structure sheaf to a sheaf `d` on `S` that restricts to the structure sheaf
of `P`.  By base change and the projection formula the tensor product of a sheaf with `d`, on any
prestack over `S`, depends only on the restriction of the sheaf to the part over `P`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_supportedClass`: the class of `d`.
* `SatakeTheory.CoarseFunctor.exists_pointClass`: points of powers of a proper scheme.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral LanglandsStatement SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **The class of the skyscraper sheaf** along a monomorphism whose pullback has left adjoints:
its restriction is trivial, and products with it depend only on restrictions. -/
theorem exists_supportedClass {P S : Prestack k} {p : P ⟶ S} (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left) [Mono p.hom.left] :
    ∃ d : SheafClasses S, pullbackClass p d = 1 ∧
      ∀ {Q B : Prestack k} {q : Q ⟶ P} {b : Q ⟶ B} {r : B ⟶ S},
        IsPullback q.hom.left b.hom.left p.hom.left r.hom.left →
          ∀ {n n' : SheafClasses B}, pullbackClass b n = pullbackClass b n' →
            n * pullbackClass r d = n' * pullbackClass r d := by
  have := quasicategory_dgAlgebra k
  have : (colourPullback p).IsRightAdjoint :=
    isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hp
  let adj := Adjunction.ofIsRightAdjoint (colourPullback p)
  let E := (colourPullback p).leftAdjoint.obj (𝟙_ (sheafColours P))
  let η : 𝟙_ (sheafColours P) ⟶ (colourPullback p).obj E := adj.unit.app _
  have hη : (colourPullback p).IsUniversalArrowTo η := adj.isUniversalArrowTo_unit _
  have key {Q B : Prestack k} {q : Q ⟶ P} {b : Q ⟶ B} {r : B ⟶ S}
      (sq : IsPullback q.hom.left b.hom.left p.hom.left r.hom.left) (K : sheafColours B) :
      ∃ u : (colourPullback q).obj (𝟙_ _) ⊗ (colourPullback b).obj K ⟶
        (colourPullback b).obj ((colourPullback r).obj E ⊗ K),
          (colourPullback b).IsUniversalArrowTo u := by
    have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
    obtain ⟨e, -, he⟩ := exists_colourPullback_square w
    exact ⟨_, isUniversalArrowTo_pullback_tensor hp hp' sq (fun A => ⟨_, he A⟩) hη K⟩
  refine ⟨toSkeleton E, ?_, fun {Q B q b r} sq {n n'} h => ?_⟩
  · obtain ⟨u, hu⟩ := key (q := 𝟙 P) (b := 𝟙 P) (IsKernelPair.id_of_mono p.hom.left) (𝟙_ _)
    have : (colourPullback (𝟙 P)).IsEquivalence :=
      isEquivalence_pullbackColourMap_of_isIso (isCoCartesianFamily_moduleFamilyProj k) (𝟙 P)
    have := hu.isIso_of_isEquivalence
    have h := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(colourPullback (𝟙 P)).preimageIso
      ((Functor.Monoidal.μIso (colourPullback (𝟙 P)) (𝟙_ _) (𝟙_ _)).symm ≪≫ asIso u)⟩
    rw [Skeleton.toSkeleton_tensorObj, Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]
      at h
    exact (mul_one _).symm.trans (h.symm.trans (mul_one _))
  · obtain ⟨K, rfl⟩ := Quotient.exists_rep n
    obtain ⟨K', rfl⟩ := Quotient.exists_rep n'
    obtain ⟨i⟩ : Nonempty ((colourPullback b).obj K ≅ (colourPullback b).obj K') :=
      CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
        rw [toSkeleton_colourPullback, toSkeleton_colourPullback]
        exact h)
    obtain ⟨u, hu⟩ := key sq K
    obtain ⟨u', hu'⟩ := key sq K'
    have h' := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (nonempty_iso_of_universalArrows hu
      ((Functor.IsUniversalArrowTo.precomp_iff (_ ◁ i.hom) u').2 hu'))
    rw [Skeleton.toSkeleton_tensorObj, Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]
      at h'
    exact (mul_comm _ _).trans (h'.trans (mul_comm _ _))

/-- **The class of the skyscraper sheaf at a point** of the de Rham prestack of a power. -/
theorem exists_pointClass (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] {J : Type u}
    [Finite J] (x : point k ⟶ tuplesDeRham X J) :
    ∃ d : SheafClasses (tuplesDeRham X J), pullbackClass x d = 1 ∧
      ∀ {Y T : Prestack k} {y : Y ⟶ point k} {i : Y ⟶ T} {q : T ⟶ tuplesDeRham X J},
        IsPullback y.hom.left i.hom.left x.hom.left q.hom.left →
          ∀ {n n' : SheafClasses T}, pullbackClass i n = pullbackClass i n' →
            n * pullbackClass q d = n' * pullbackClass q d := by
  have : Mono x.hom.left := by
    have : Mono (x.hom.left ≫ (tuplesDeRham X J).obj.hom) := by
      rw [Over.w]
      exact inferInstanceAs (Mono (𝟙 _))
    exact mono_of_mono _ (tuplesDeRham X J).obj.hom
  exact exists_supportedClass (isUniversallyLeftAdjointable_toTuples X x)
    (leftFibrations_toTuples X x)

end SatakeTheory.CoarseFunctor

end
