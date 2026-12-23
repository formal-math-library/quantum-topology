import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PushVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.KilledColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ZeroOverTuples

/-!
# Powers of maps of colours on framed bundles

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
Let colours over one point act on the values of a functor by couniversal arrows.  A map of colours
gives a transformation between these actions.  If an iterate of it vanishes over tuples of points,
then a tensor power of the map of framed sheaves vanishes on the maps to the values of the functor
on framed bundles.

## Main results

* `SatakeTheory.CoarseFunctor.FramedConvolution.tensorPowMap_tuplePush_comp_eq_zero`: pushforwards
  from one entry.
* `SatakeTheory.CoarseFunctor.tensorPowMap_framedColours_comp_eq_zero`: framed sheaves of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory CartesianMonoidalCategory
  TensorPullback BraidRep LanglandsStatement FurtherNotions
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedConvolution

open FramedFamily

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  commShiftToColours isTriangulated_toColours Hom.monoid Hom.commMonoid

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections) (Q : Type u) [Unique Q]

/-- Tuples with a further entry are pairs. -/
def isLimitAddLabel (j : ℕ) : IsLimit (BinaryFan.mk (relabel x fun _ : Q => addLabels j 1 (.inr 0))
    (relabel x (addLabels j 1 ∘ Sum.inl))) :=
  have h {T : FramedFamily x} (f : T ⟶ tuples x Q) (g : T ⟶ tuples x (ULift.{u} (Fin (j + 1)))) :=
    existsUnique_comp_relabel x Q (addLabels j 1) g fun _ => f
  BinaryFan.IsLimit.mk _ (fun f g => (h f g).choose) (fun f g => (h f g).choose_spec.1.2 0)
    (fun f g => (h f g).choose_spec.1.1) fun f g s h₁ h₂ => (h f g).choose_spec.2 s
      ⟨h₂, fun i => (congrArg (fun i => s ≫ relabel x fun _ : Q => addLabels j 1 (.inr i))
        (Subsingleton.elim i 0)).trans h₁⟩

theorem relabel_mul_addLabel (j : ℕ) :
    (relabel x (fun _ : Q => addLabels j 1 (.inr 0)) ≫ toAll _) *
      (relabel x (addLabels j 1 ∘ Sum.inl) ≫ toAll _) = toAll (tuples x _) := by
  have h := relabel_mul_prod x Q (addLabels j 1)
  rw [Fin.prod_univ_one] at h
  exact (mul_comm _ _).trans h

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : (algebraPoints X).sections}
  {W E : Prestack k} {e : E ⟶ W} {he : SSet.leftFibrations (Prestack.Hom.points e)} {Q : Type u}
  [Unique Q] {𝒞 : Type*} [Category* 𝒞] [HasZeroMorphisms 𝒞]
  {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
  [N.PreservesZeroMorphisms] {R R' : 𝒞 ⥤ 𝒞} [R'.PreservesZeroMorphisms]
  {c c' : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    ((framedSpreads x e he).obj (tuples x Q))}
  {θ : CouniversalArrows (framedPullbacks _ e he)
    (fun j : ℕ => relabel x fun _ : Q => addLabels j 1 (.inr 0))
    (fun j => relabel x (addLabels j 1 ∘ Sum.inl)) (fun _ => toAll (tuples x _))
    (fun _ => toAll (tuples x _)) (N ⋙ toColours _ _) c R}
  {θ' : CouniversalArrows (framedPullbacks _ e he)
    (fun j : ℕ => relabel x fun _ : Q => addLabels j 1 (.inr 0))
    (fun j => relabel x (addLabels j 1 ∘ Sum.inl)) (fun _ => toAll (tuples x _))
    (fun _ => toAll (tuples x _)) (N ⋙ toColours _ _) c' R'}
  {φ : c' ⟶ c} {ρ : R ⟶ R'}

/-- **Powers of maps of pushforwards from one entry vanish** on the maps from pushforwards from
tuples if the iterates of the transformation that corresponds to the map do. -/
theorem tensorPowMap_tuplePush_comp_eq_zero (hρ : ∀ F, θ'.IsMap θ φ (ρ.app F)) {n : ℕ} {F : 𝒞}
    {Z : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    (hZ : tuplePushes x e he Z)
    (hg : ∀ g : Z ⟶ N.obj (iterateObj R F n), g ≫ N.map (iterateMap ρ F n) = 0)
    (f : tensorPow (tuplePush c) n ⊗ Z ⟶ N.obj F) :
    tensorPowMap ((pushFunctor (F := framedPullbacks _ e he) (E' := toColours _ _)
      hasPush_tuples).map φ) n ▷ Z ≫ f = 0 := by
  obtain ⟨j, a, ⟨z⟩⟩ := hZ
  have h := HasPush.tensorPowMap_pushFunctor_comp_eq_zero
    (F := framedPullbacks (isCoCartesianFamily_moduleFamilyProj k) e he) (E := toColours _ _)
    (hasPush_tuples (J := Q)) (B := fun j => tuples x (ULift.{u} (Fin (j + 1))))
    (b := fun _ : ℕ => toAll _) (fun _ => hasPush_tuples) (e := fun j => j + 1)
    (isLimitAddLabel x Q) (relabel_mul_addLabel x Q) (θ := θ) (θ' := θ') hρ (a := a)
    (fun g => (cancel_epi z.hom).1 (((Category.assoc _ _ _).symm.trans (hg (z.hom ≫ g))).trans
      comp_zero.symm)) (_ ◁ z.inv ≫ f)
  refine (cancel_epi (_ ◁ z.inv)).1 (Eq.trans ?_ (h.trans comp_zero.symm))
  exact whisker_exchange_assoc _ _ _

end SatakeTheory.CoarseFunctor.FramedConvolution

namespace SatakeTheory.CoarseFunctor

open FramedFamily FramedConvolution

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [SSet.Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {x : (algebraPoints X).sections} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B)) {𝒞 : Type*} [Category* 𝒞] [HasZeroMorphisms 𝒞]
  {Q : Type u} [Unique Q] {R R' : 𝒞 ⥤ 𝒞} [R'.PreservesZeroMorphisms] {ρ : R ⟶ R'}

include hH hη hL

/-- Powers of maps of pushforwards vanish if the maps come from maps near the entry. -/
theorem tensorPowMap_pushFunctor_comp_eq_zero
    {M : 𝒞 ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) ((spreads X B).obj (.ofKind ⊤))}
    {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    [N.PreservesZeroMorphisms]
    (i : N ⋙ toColours _ _ ≅ M ⋙ (colourPullbacks _).map (forgetAll x _ _))
    {C C' : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      ((spreads X B).obj (.tuples X Q))}
    {θ : TupleArrows _ B (fun n : ℕ => Option (ULift.{u} (Fin (n + 1)))) M C R}
    {θ' : TupleArrows _ B (fun n : ℕ => Option (ULift.{u} (Fin (n + 1)))) M C' R'}
    {α : C' ⟶ C} (hρ : ∀ F, θ'.IsMap θ α (ρ.app F))
    {c c' : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      ((framedBundles x η).obj (tuples x Q))} (hc : factorsFiniteSums.{u} _ c)
    (hc' : factorsFiniteSums.{u} _ c')
    (κ : c ⟶ ((colourPullbacks _).map (forgetPoint x _ _ (.tuples X Q))).obj C) [IsIso κ]
    (κ' : c' ⟶ ((colourPullbacks _).map (forgetPoint x _ _ (.tuples X Q))).obj C') [IsIso κ']
    {φ : c' ⟶ c}
    (hφ : φ ≫ κ = κ' ≫ ((colourPullbacks _).map (forgetPoint x _ _ (.tuples X Q))).map α)
    {n : ℕ} {F : 𝒞} {Z : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    (hZ : tuplePushes x _ _ Z)
    (hg : ∀ g : Z ⟶ N.obj (iterateObj R F n), g ≫ N.map (iterateMap ρ F n) = 0)
    (f : tensorPow (tuplePush c) n ⊗ Z ⟶ N.obj F) :
    tensorPowMap ((pushFunctor (F := framedPullbacks _ _ _) (E' := toColours _ _)
      FramedConvolution.hasPush_tuples).map φ) n ▷ Z ≫ f = 0 :=
  tensorPowMap_tuplePush_comp_eq_zero (fun F => isMap_framedArrows (hH := hH) (hη := hη) (hL := hL)
    (i := i) (hV := isLimitAddLabel x Q) (hc := hc') (hc' := hc) (hρ F) hφ) hZ hg f

/-- **Powers of maps of colours vanish on framed bundles** if the iterates of the transformation
that corresponds to the map vanish over tuples of points. -/
theorem tensorPowMap_framedColours_comp_eq_zero
    {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh (ranSpread X B))} [N.PreservesZeroMorphisms]
    {C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B Q))}
    {θ : TupleArrows (isCoCartesianFamily_moduleFamilyProj k) B
      (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
        (N ⋙ toColours _ _ ⋙ (colourPullbacks _).map (allSpreadIso X B).hom)
          ((toColours _ _ ⋙ (colourPullbacks _).map (tuplesSpreadIso X B Q).hom).obj C) R}
    {θ' : TupleArrows (isCoCartesianFamily_moduleFamilyProj k) B
      (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
        (N ⋙ toColours _ _ ⋙ (colourPullbacks _).map (allSpreadIso X B).hom)
          ((toColours _ _ ⋙ (colourPullbacks _).map (tuplesSpreadIso X B Q).hom).obj C') R'}
    {α : C' ⟶ C} (hρ : ∀ F, θ'.IsMap θ
      ((toColours _ _ ⋙ (colourPullbacks _).map (tuplesSpreadIso X B Q).hom).map α) (ρ.app F))
    (hC : factorsFiniteSums.{u} _ C) (hC' : factorsFiniteSums.{u} _ C') {n : ℕ} {F : 𝒞}
    (h : ∀ m, (hoPull (spreadRange X B (Labels.{u} m))).map (N.map (iterateMap ρ F n)) = 0)
    {Z : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    (hZ : tuplePushes x _ _ Z) (f : tensorPow ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) Q).obj C) n ⊗ Z ⟶
        (N ⋙ hoPull (framedToRan x η)).obj F) :
    tensorPowMap ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) Q).map α) n ▷ Z ≫ f = 0 := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let hB := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  let j := toColoursPullComp hm (forgetPoint x _ hB (.tuples X Q)) (tuplesSpreadIso X B Q).hom
  have hD {C} (hC : factorsFiniteSums.{u} _ C) :=
    HasCocontinuousPush.factorsFiniteSums_toColours (hm := hm)
      ((hasCocontinuousPush_forgetPoint_tuples x Q hη hH hL _ hB
        (isAffineMorphism_trivialTorsor hη).1).comp (.of_iso (tuplesSpreadIso X B Q))) hC
  have := (j.app C).isIso_hom
  have := (j.app C').isIso_hom
  refine tensorPowMap_pushFunctor_comp_eq_zero hH hη hL
    (M := N ⋙ toColours hm _ ⋙ (colourPullbacks hm).map (allSpreadIso X B).hom)
    (N := N ⋙ hoPull (framedToRan x η)) (Functor.isoWhiskerLeft N
      (toColoursPullComp hm (forgetAll x _ hB) (allSpreadIso X B).hom)) hρ (hD hC) (hD hC')
    (j.app C).hom (j.app C').hom (j.hom.naturality α) hZ (fun g => ?_) f
  obtain ⟨m, a, ⟨z⟩⟩ := hZ
  refine (cancel_epi z.inv).1 (((Category.assoc _ _ _).symm.trans ?_).trans comp_zero.symm)
  exact comp_map_eq_zero _ hB h ((isTuples_point x).union (SubsetFamily.isTuples_tuples _))
    (FramedConvolution.hasPush_tuples a) (z.inv ≫ g)

end SatakeTheory.CoarseFunctor

end
