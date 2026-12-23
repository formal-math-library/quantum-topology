import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.ForgetPointPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedRetract
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf

/-!
# Sections over extensions with a frame

Let `x` be a point of a curve.  A sheaf on the bundles near finite subsets that contain `x`, with a
frame at `x`, gives a sheaf on the bundles near finite subsets: its sections over the extensions of
a bundle to `x` with a frame at `x`.  For a connected reductive group this is a functor that
preserves colimits.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.framedToRan`, `SatakeTheory.CoarseFunctor.extensionToRan`: the bundle
  without the frame, and without the extension.
* `SatakeTheory.CoarseFunctor.IsSectionsOverFrames`: the sections, with
  `SatakeTheory.CoarseFunctor.IsSectionsOverFrames.shift`.
* `SatakeTheory.CoarseFunctor.exists_sectionsOverFrames`: the functor.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement ClassicalLanglands SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {M M' : C} {V : D}

/-- Couniversal arrows stay couniversal after a shift. -/
theorem bijective_shift_couniversal [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ] {ε : F.obj M ⟶ V}
    (hε : ∀ Z, Function.Bijective fun φ : Z ⟶ M => F.map φ ≫ ε) (n : ℤ) (Z : C) :
    Function.Bijective fun φ : Z ⟶ M⟦n⟧ =>
      F.map φ ≫ (F.commShiftIso n).hom.app M ≫ ε⟦n⟧' := by
  let e := shiftNegShift Z n
  let i := F.mapIso e.symm ≪≫ (F.commShiftIso n).app _
  refine (Function.Bijective.of_comp_iff _ (e.symm.homFromEquiv.symm.bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).map_bijective (Z⟦-n⟧) M))).1 ?_
  convert i.homFromEquiv.symm.bijective.comp (((Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor D n)).map_bijective _ _).comp (hε (Z⟦-n⟧))) using 1
  ext ψ
  simp [i]

end

variable {k : Type u} [Field k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections) {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}

section

variable (η : classifyingPoints k H ⟶ B.obj)

/-- Forgetting the frame: bundles near finite subsets that contain `x`, with a frame at `x`, as
bundles near finite subsets. -/
abbrev framedToRan : (framedBundles x η).obj (.all x) ⟶ ranSpread X B :=
  FramedFamily.forgetAll x _ _ ≫ (allSpreadIso X B).hom

/-- Forgetting the extension: bundles near a finite subset and `x`, with a frame at `x`, as bundles
near the subset. -/
abbrev extensionToRan :
    (framedBundles x η).obj (.withPoint x (.ofKind ⊤)) ⟶ ranSpread X B :=
  FramedFamily.forgetPoint x _ _ (.ofKind ⊤) ≫ (allSpreadIso X B).hom

variable [CharZero k]

/-- `M` consists of the sections of the framed sheaf `N` over the extensions of a bundle to `x` with
a frame at `x`. -/
def IsSectionsOverFrames (N : qcohHo.obj (op ((framedBundles x η).obj (.all x))))
    (M : qcohHo.obj (op (ranSpread X B))) : Prop :=
  ∃ ε : (sheafPullback (extensionToRan x η)).obj M ⟶
      (sheafPullback ((framedBundles x η).map (FramedFamily.toAll _))).obj N,
    ∀ Z, Function.Bijective fun φ : Z ⟶ M => (sheafPullback (extensionToRan x η)).map φ ≫ ε

end

namespace IsSectionsOverFrames

variable [CharZero k] {x} {η : classifyingPoints k H ⟶ B.obj}
  {N : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x)))}
  {M M' : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}

/-- The sections of a shift. -/
theorem shift (h : IsSectionsOverFrames x η N M) (n : ℤ) : IsSectionsOverFrames x η
    (N⟦n⟧ : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))
    (M⟦n⟧ : StableHomotopy (isStableCategory_qcoh (ranSpread X B))) := by
  obtain ⟨ε, hε⟩ := h
  let F := hoPull (extensionToRan x η)
  let G := hoPull ((framedBundles x η).map (FramedFamily.toAll (.withPoint x (.ofKind ⊤))))
  obtain ⟨_, -⟩ : ∃ _ : F.CommShift ℤ, F.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, -⟩ : ∃ _ : G.CommShift ℤ, G.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  let ε₁ : F.obj M ⟶ G.obj N := ε
  refine ⟨((F.commShiftIso n).hom.app M ≫ (shiftFunctor _ n).map ε₁) ≫
    (G.commShiftIso n).inv.app N, fun Z => ?_⟩
  exact (congrArg Function.Bijective (funext fun φ => Category.assoc (F.map φ) _ _)).mp
    (((G.commShiftIso n).symm.app N).homToEquiv.bijective.comp
      (bijective_shift_couniversal (F := F) (ε := ε₁) hε n Z))

end IsSectionsOverFrames

variable [CharZero k]

/-- Couniversal arrows along isomorphic prestacks. -/
theorem exists_couniversal_comp_iso {Y Z Z' : Prestack k} (f : Y ⟶ Z) (e : Z ≅ Z')
    {M : qcohHo.obj (op Z)} {V : qcohHo.obj (op Y)} (ε : (sheafPullback f).obj M ⟶ V)
    (hε : ∀ T, Function.Bijective fun φ : T ⟶ M => (sheafPullback f).map φ ≫ ε) :
    ∃ ε' : (sheafPullback (f ≫ e.hom)).obj ((sheafPullback e.inv).obj M) ⟶ V,
      ∀ T, Function.Bijective fun φ : T ⟶ _ => (sheafPullback (f ≫ e.hom)).map φ ≫ ε' := by
  have h₁ := sheafPullback_comp_eq_id e.hom_inv_id
  have h₂ := sheafPullback_comp_eq_id e.inv_hom_id
  have := isEquivalence_sheafPullback_of_isIso e.hom
  rw [sheafPullback_comp]
  obtain ⟨M', rfl⟩ : ∃ M', (sheafPullback e.hom).obj M' = M := ⟨_, Functor.congr_obj h₁ M⟩
  rw [show (sheafPullback e.inv).obj ((sheafPullback e.hom).obj M') = M' from
    Functor.congr_obj h₂ M']
  exact ⟨ε, fun T => (hε _).comp
    ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback e.hom)).map_bijective _ _)⟩

/-- **Sections over extensions with a frame** are a functor. -/
theorem exists_sectionsOverFrames [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η) :
    ∃ Ψ : (QCoh ((framedBundles x η).obj (.all x)) : SSet.{u + 1}) ⟶ QCoh (ranSpread X B),
      SSet.PreservesSmallColimits.{u} Ψ ∧
        ∀ N, IsSectionsOverFrames x η (hoObj N) (hoObj (Ψ.app _ N)) := by
  have := quasicategory_dgAlgebra k
  have he := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  obtain ⟨Ψ, hΨ, ε, hε, -⟩ := FramedFamily.exists_framedSections x (pointSlice.toBase B _) he
    (.ofKind ⊤) (hasCocontinuousPush_forgetPoint (hm := isCoCartesianFamily_moduleFamilyProj k) hη
      hH (isPerfectArtinStack_localSystems (X := X) hH hη) x _ _
        (isAffineMorphism_trivialTorsor hη).1).exists_adjunction
  refine ⟨Ψ ≫ underlyingPullback (allSpreadIso X B).inv, PresentableObj.preservesSmallColimits_comp
    hΨ (preservesSmallColimits_underlyingPullback_field _), fun N => ?_⟩
  have h := exists_couniversal_comp_iso (FramedFamily.forgetPoint x _ he (.ofKind ⊤))
    (allSpreadIso X B) (ε.app (hoObj N)) (hε (hoObj N))
  exact h

end SatakeTheory.CoarseFunctor

end
