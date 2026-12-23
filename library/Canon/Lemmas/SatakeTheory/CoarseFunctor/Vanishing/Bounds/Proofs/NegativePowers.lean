import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionKinds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.BoundedConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.ConnectiveColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.NegativeColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.TupleMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedMonoidal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.TupleFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.NegativeMaps

/-!
# No maps of negative degree between products of colours

Let `x` be a point of a proper smooth curve and consider sheaves on the prestack of bundles for a
connected reductive group near finite subsets that contain `x`, with a frame at `x`.  Products of
pushforwards of connective colours have no maps of negative degree to products of sheaves without
positive homology at field points.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_connectiveColours`: maps from colours.
* `SatakeTheory.CoarseFunctor.noNegativeMaps_tensorPow`: maps between convolution products.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory InfinityCat DerivedGeometry Opposite
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral LanglandsStatement SatakeTheory.Tori
  FurtherNotions BraidRep

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections}
  {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- **Colours have no maps to sheaves in negative degrees.** -/
theorem subsingleton_hom_connectiveColours {A : FramedFamily x} (hA : A.obj.IsTuples)
    {c : sheafColours ((framedBundles x η).obj A)} (hc : connectiveColours _ _ A c)
    {M : qcohHo.obj (op ((framedBundles x η).obj A))} (hM : fieldBound _ (-1) M) :
    Subsingleton (c ⟶ (toSheafColours _).obj M) := by
  obtain ⟨o, ho, ho', _, ⟨K, hK, rfl⟩, h⟩ := hc
  obtain ⟨T, hT⟩ := exists_sheafClass_eq (toSkeleton c)
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (show toSkeleton ((toSheafColours _).obj (SSet.hoObj T)) = toSkeleton c from hT)
  obtain ⟨j⟩ := nonempty_tensorClass_obj_iso (a := (underlyingPullback (toIndex _ _ A)).app _ K)
    (x := T) (c := o) (by rw [hT, h, pullbackClass_sheafClass, mul_comm])
  obtain ⟨⟨J, _, ⟨e⟩⟩, O, _, _, f, hf, hf₁, hf₂⟩ := hA
  have h₁ : Subsingleton ((tensorClass o).obj ((sheafPullback (toIndex _ _ A)).obj
      (SSet.hoObj K)) ⟶ M) := by
    refine subsingleton_hom_tensorClass ho ho' hM (fun V hV =>
      exists_couniversal_toIndex hη hH hL hf hf₁ hf₂ hV) fun E hE => ?_
    let l := (functorDeRham k).mapIso e ≪≫ (tuplesMarks X J).symm
    have : (sheafPullback l.inv ⋙ sheafPullback l.hom).Faithful := by
      rw [← sheafPullback_comp, l.hom_inv_id, sheafPullback_id]
      infer_instance
    have := Functor.Faithful.of_comp (sheafPullback l.inv) (sheafPullback l.hom)
    have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    have := subsingleton_hom_tuples X J (connectiveHo_pullback l.inv (M := SSet.hoObj K) hK)
      (fieldBound_sheafPullback l.inv hE)
    exact (sheafPullback l.inv).map_injective.subsingleton
  have h₂ : Subsingleton ((toSheafColours _).obj (SSet.hoObj T) ⟶ (toSheafColours _).obj M) := by
    have : (toSheafColours ((framedBundles x η).obj A)).IsEquivalence :=
      Operators.isEquivalence_underlyingToColours (sheafTensor _)
    have h₃ : Subsingleton (SSet.hoObj T ⟶ M) := (j.homCongr (Iso.refl M)).subsingleton_congr.1 h₁
    exact (Functor.FullyFaithful.ofFullyFaithful (toSheafColours
      ((framedBundles x η).obj A))).homEquiv.subsingleton_congr.1 h₃
  exact (i.homCongr (Iso.refl _)).subsingleton_congr.1 h₂

/-- **There are no maps of negative degree from products of colours to products of bounded
sheaves.** -/
theorem noNegativeMaps_tensorPow [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {C C' : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    (hC : pushesOf (framedPullbacks hm _ _) (toColours hm _)
      (fun A c => A.obj.IsTuples ∧ connectiveColours _ _ A c) C)
    (hC' : fieldBound ((framedBundles x η).obj (all x)) 0 C') (a b : ℕ) :
    NoNegativeMaps (tensorPow C a) (tensorPow C' b) := by
  let T := (framedBundles x η).obj (all x)
  let F := framedPullbacks hm _ (pointSlice.leftFibrations_points B
    (η.left.app _ (trivialTorsor k H))) (x := x)
  have hF {A A' : FramedFamily x} (f : A ⟶ A') :
      Nonempty (F.map f ≅ colourPullback ((framedBundles x η).map f)) := ⟨Iso.refl _⟩
  let P (A : FramedFamily x) : ObjectProperty (sheafColours ((framedBundles x η).obj A)) :=
    fun c => A.obj.IsTuples ∧ connectiveColours _ _ A c
  let P' : ObjectProperty (StableHomotopy (isStableCategory_qcoh T)) :=
    pushesOf F (toColours hm _) P
  have h₁ : P' (tensorPow C a) := by
    have : P'.IsMonoidal := isMonoidal_pushesOf
      ⟨isTuples_point x, connectiveColours_unit _⟩ fun hc hc' =>
        ⟨hc.1.union hc'.1, connectiveColours_tensor hF hc.2 hc'.2⟩
    induction a with
    | zero => exact P'.prop_unit
    | succ n ih => exact P'.prop_tensor hC ih
  let Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh T)) := fun N => fieldBound T 0 N
  have h₂ : Q (tensorPow C' b) := by
    have : Q.IsMonoidal := isMonoidal_fieldBound hF
    induction b with
    | zero => exact Q.prop_unit
    | succ n ih => exact Q.prop_tensor hC' ih
  obtain ⟨A, d, c, h, ⟨hA, hc⟩, ⟨i⟩⟩ := h₁
  intro n hn f
  let N : StableHomotopy (isStableCategory_qcoh T) := (tensorPow C' b)⟦-n⟧
  have h₃ : fieldBound T (-1) N := by
    let := suspensionHasShift (isStableCategory_qcoh T)
    exact fieldBound_monotone (by omega : 0 + -n ≤ -1) _
      ((fieldBound_shift_iff (suspensionShiftIso (isStableCategory_qcoh T)) (-n)).2 h₂)
  have h₄ : Subsingleton (tensorPow C a ⟶ N) := by
    have := subsingleton_hom_connectiveColours hη hH hL hA hc
      (fieldBound_sheafPullback ((framedBundles x η).map d) h₃)
    refine (i.homCongr (Iso.refl N)).subsingleton_congr.1
      ((h.pushEquiv N).subsingleton_congr.2 ?_)
    exact ((Iso.refl c).homCongr ((Operators.underlyingToColoursIso
      (isSymmetricMonoidalFunctor_pullback ((framedBundles x η).map d))).app
        N)).subsingleton_congr.2 this
  exact ((shiftEquiv (StableHomotopy (isStableCategory_qcoh T)) n).toAdjunction.homEquiv
    _ _).injective (h₄.elim _ _)

end SatakeTheory.CoarseFunctor

end
