import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CorepresentedCoefficients
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.InvertibleActions

/-!
# The left adjoint of a Langlands functor and invertible representations

The vacuum coefficients of the values of an invertible representation at several points of the curve
are the maps from the value of the left adjoint at an invertible sheaf on the stack of local
systems. Under the left adjoint the products with this sheaf are an equivalence of half-twisted
crystals.

## Main result

* `SatakeTheory.MainEquivalence.exists_corepresentableBy_satakeAtPoints_of_isUnit`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry MonoidalCategory
  LanglandsStatement LanglandsTheory ClassicalLanglands DerivedGeometry.Prestack Opposite
open LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.Tori LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

/-- Let an equivalence become a functor with a left adjoint under a right adjoint. Then its inverse
is this left adjoint under the left adjoint. -/
def CategoryTheory.Adjunction.compInvIso {𝒞 𝒮 : Type*} [Category* 𝒞] [Category* 𝒮] {e : 𝒮 ⥤ 𝒞}
    {c : 𝒞 ⥤ 𝒮} (adj : e ⊣ c) {F F' : 𝒮 ⥤ 𝒮} (adjF : F' ⊣ F) {W : 𝒞 ⥤ 𝒞} [W.IsEquivalence]
    (w : W ⋙ c ≅ c ⋙ F) : F' ⋙ e ≅ e ⋙ W.inv :=
  ((adjF.comp adj).ofNatIsoRight w.symm).leftAdjointUniq
    (adj.comp W.asEquivalence.symm.toAdjunction)

/-- Duals of invertible objects are invertible. -/
theorem CategoryTheory.isUnit_toSkeleton_of_exactPairing {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] {X Y : C} [ExactPairing X Y]
    (h : IsUnit (toSkeleton X)) : IsUnit (toSkeleton Y) := by
  obtain ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff X).1 h
  have := isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  have := (tensorLeftAdjunction X Y).isEquivalence_left_of_isEquivalence_right
  exact IsUnit.of_mul_eq_one (toSkeleton ((tensorLeft Y).objPreimage (𝟙_ C)))
    ((Skeleton.toSkeleton_tensorObj _ _).symm.trans
      (toSkeleton_eq_toSkeleton_iff.2 ⟨(tensorLeft Y).objObjPreimageIso (𝟙_ C)⟩))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hG' a)

include hG hGd hη ha hc hc' adj in
/-- **Hecke functors of an invertible representation at several points**: the vacuum coefficients of
the values are the maps from the value of the left adjoint at an invertible sheaf. Products with
this sheaf are equivalences of half-twisted crystals. -/
theorem exists_corepresentableBy_satakeAtPoints_of_isUnit (O : RepresentationSheaf X η)
    (hO : IsUnit (sheafClass O.1)) (ys : List (testScheme (CommAlgCat.of k k) ⟶ X)) :
    ∃ (D : sheafColours (localSystems X BG)) (W : StableHomotopy (isStableCategory_halfTwisted L) ⥤
        StableHomotopy (isStableCategory_halfTwisted L)), IsUnit (toSkeleton D) ∧ W.IsEquivalence ∧
      Nonempty (tensorLeft D ⋙ ofSheafColours _ ⋙ e ≅ (ofSheafColours _ ⋙ e) ⋙ W) ∧
      Nonempty ((satakeAtPoints (P := P) η a O ys ⋙ StableHomotopy.map
        (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff ⋙
          coyoneda.obj (op (unitObject (point k)))).CorepresentableBy
            (e.obj ((ofSheafColours _).obj D))) := by
  induction ys with
  | nil => exact ⟨𝟙_ _, 𝟭 _, isUnit_one, inferInstance,
      ⟨Functor.isoWhiskerRight (leftUnitorNatIso _) (ofSheafColours _ ⋙ e)⟩,
      nonempty_corepresentableBy_coeff hGd hη hc hc' adj⟩
  | cons y ys ih =>
    obtain ⟨D, W, hD, hW, ⟨i⟩, ⟨h⟩⟩ := ih
    obtain ⟨V, v, hv, hV⟩ := O.2
    obtain ⟨o', rfl⟩ := v.exists_rep
    obtain ⟨V', -, hV'⟩ := exists_exactPairing_of_isRepresentationClass hη V
    obtain ⟨r, hr, -⟩ := exists_isRepresentationClass hη
    obtain ⟨o, ho⟩ := (r (degreeZero V')).exists_rep
    obtain ⟨_⟩ := hV' hv (x' := o) ((congrArg _ ho).mpr (hr _))
    obtain ⟨z, hz⟩ := exists_point_withConstant fun _ : Labels.{u} 0 => y
    let A := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
      (actionAtPoint a (fun _ => y) O.1)
    have : A.IsEquivalence := isEquivalence_hoActionAtPoint hG (hS := hS) ha _ hO
    have w := nonempty_actionAtPoint_comp_tensor_iso hG hGd hη hS hc' ha (hz _) hV
    obtain ⟨w⟩ := w
    have := quasicategory_dgAlgebra k
    have : (toSheafColours (localSystems X BG)).IsEquivalence := isEquivalence_toSheafColours _
    let adj₁ : ofSheafColours (localSystems X BG) ⋙ e ⊣ StableHomotopy.map
        (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙ toSheafColours _ :=
      (toSheafColours (localSystems X BG)).asEquivalence.symm.toAdjunction.comp adj
    let E := colourPullback (evaluationAt (z ≫ entryPoint X (⟨0⟩ : Labels.{u} 0)) BG)
    have : ExactPairing (E.obj o') (E.obj o) := Functor.Monoidal.mapExactPairing _ o' o
    have j := adj₁.compInvIso (W := A) (tensorLeftAdjunction (E.obj o') (E.obj o)) w
    have hE : IsUnit (toSkeleton (E.obj o')) := by
      rw [toSkeleton_colourPullback, ← pullbackClass_atPoint_entryValue, ← hV]
      exact hO.map _
    have hE' : IsUnit (toSkeleton (E.obj o ⊗ D)) := by
      rw [Skeleton.toSkeleton_tensorObj]
      exact (isUnit_toSkeleton_of_exactPairing hE).mul hD
    refine ⟨E.obj o ⊗ D, W ⋙ A.inv, hE', inferInstance,
      ⟨Functor.isoWhiskerRight (tensorLeftTensor _ _) _ ≪≫
        Functor.isoWhiskerLeft (tensorLeft D) j ≪≫ Functor.isoWhiskerRight i A.inv⟩, ?_⟩
    exact nonempty_corepresentableBy_actionAtPoint hG hGd hη hS hc' adj ha (hz _) (o := o) hV h

end SatakeTheory.MainEquivalence

end
