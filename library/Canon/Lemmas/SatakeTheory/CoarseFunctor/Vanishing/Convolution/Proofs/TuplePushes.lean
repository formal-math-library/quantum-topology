import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionKinds
import Canon.Lemmas.CategoryTheory.Monoidal.PushStages
import Canon.Lemmas.CategoryTheory.Monoidal.PushTriangles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.TupleLifts

/-!
# Pushforwards from tuples of points

Let `x` be a point of a proper curve.  Consider the sheaves on the framed prestack of all finite
subsets that contain `x`.  The pushforwards from tuples of points contain the unit and are closed
under convolution, and there are maps from them to every nonzero sheaf.  They also contain the
cofibres of maps from the unit to them.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedConvolution.tuplePushes`: the pushforwards, with the instance
  `SatakeTheory.CoarseFunctor.FramedConvolution.isMonoidal_tuplePushes`.
* `SatakeTheory.CoarseFunctor.FramedConvolution.isZero_of_tuplePushes`: they detect zero.

-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
open LanglandsSpectral.RankOne MonoidalCategory CartesianMonoidalCategory Limits LanglandsSpectral
  Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] Hom.monoid Hom.commMonoid

namespace FramedFamily

variable (x : (algebraPoints X).sections) {ι κ : Type u} [Finite ι] [Nonempty ι] [Finite κ]
  [Nonempty κ]

variable (ι κ) in
theorem joinTuples_comp_toAll : joinTuples x ι κ ≫ toAll _ =
    (fst (tuples x ι) (tuples x κ) ≫ toAll _) * (snd _ _ ≫ toAll _) := by
  refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
  ext R p
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (joinTuples_subset x ι κ) R) p
  exact Subtype.ext h

variable [CharZero k]

variable (ι κ) in
theorem isAdjointableMap_joinTuples : IsAdjointableMap (joinTuples x ι κ).hom :=
  ⟨joinTuples_subset x ι κ, isUniversallyLeftAdjointable_functorDeRham_of_isIso _⟩

/-- Other labels for the entries. -/
theorem isAdjointableMap_relabel (φ : κ ≃ ι) : IsAdjointableMap (relabel x φ).hom where
  subset := by
    ext R p
    exact Subtype.ext (congrArg ({x.1 R} ∪ ·) (φ.surjective.range_comp p.2))
  index := by
    have : IsIso (relabel x φ).hom.index := by
      refine ⟨(relabel x φ.symm).hom.index, ?_, ?_⟩
      · ext R p
        exact Prod.ext rfl (funext fun i => congrArg p.2 (φ.apply_symm_apply i))
      · ext R p
        exact Prod.ext rfl (funext fun i => congrArg p.2 (φ.symm_apply_apply i))
    exact isUniversallyLeftAdjointable_functorDeRham_of_isIso _

/-- A point as a tuple. -/
theorem isAdjointableMap_of_comp_toAll [IsProper X.hom] {p : 𝟙_ (FramedFamily x) ⟶ tuples x ι}
    (w : p ≫ toAll _ = 1) : IsAdjointableMap p.hom := by
  have h (R) : {x.1 R} ∪ Set.range (p.hom.index.app R PUnit.unit).2 = {x.1 R} :=
    congrArg (fun f : point x ⟶ all x => (f.hom.index.app R PUnit.unit).1.1) w
  refine ⟨?_, isUniversallyLeftAdjointable_functorDeRham_of_isPullback (a := 𝟙 _)
    (f := (toAll (point x)).hom.index) (g := (toAll (tuples x ι)).hom.index)
    ((isAdjointable_point x).toKind _) ?_⟩
  · ext R
    exact Subtype.ext (h R)
  · refine IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
      ⟨?_, fun _ _ _ => rfl, fun a b hab => ⟨PUnit.unit, rfl, Prod.ext rfl (funext fun i => ?_)⟩⟩
    · ext
      exact Subtype.ext (Subtype.ext (h R).symm)
    · have h₁ : {x.1 R} = {x.1 R} ∪ Set.range b.2 := congrArg (fun S => S.1.1) hab
      have h₂ : (p.hom.index.app R PUnit.unit).2 i ∈ ({x.1 R} : Set _) := h R ▸ Or.inr ⟨i, rfl⟩
      have h₃ : b.2 i ∈ ({x.1 R} : Set _) := h₁ ▸ Or.inr ⟨i, rfl⟩
      exact h₂.trans h₃.symm

end FramedFamily

namespace FramedConvolution

open FramedFamily

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  commShiftToColours isTriangulated_toColours

variable [CharZero k] [IsProper X.hom] (x : (algebraPoints X).sections) {W E : Prestack k}
  (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- **The pushforwards from tuples of points.** -/
def tuplePushes : ObjectProperty
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))) :=
  have := quasicategory_dgAlgebra k
  fun Z => ∃ (n : ℕ) (a : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin (n + 1)))))), Nonempty (Z ≅ tuplePush a)

variable {x e he}

/-- Pushforwards from a part of the tuples. -/
theorem tuplePushes_push [SSet.Quasicategory (DGAlgebra k)] {ι : Type u} [Finite ι] [Nonempty ι]
    {A : FramedFamily x} {f : A ⟶ tuples x ι} (hf : IsAdjointableMap f.hom) {d : A ⟶ all x}
    (w : f ≫ toAll _ = d) {c : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      ((framedSpreads x e he).obj A)}
    (h : HasPush (framedPullbacks _ e he) d c (toColours _ _)) : tuplePushes x e he h.push := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨n, ⟨φ⟩⟩ : ∃ n, Nonempty (ULift.{u} (Fin (n + 1)) ≃ ι) := by
    obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.2
      (Fin.pos_iff_nonempty.2 ⟨g (Classical.arbitrary _)⟩)
    exact ⟨n, ⟨Equiv.ulift.trans g.symm⟩⟩
  let r := f ≫ relabel x φ
  let R := (framedPullbacks hm e he).map r
  have : R.IsRightAdjoint := isRightAdjoint_colourPullback hm
    ((hf.comp (isAdjointableMap_relabel x φ)).framedSpreads e he)
  let h₁ := hasPush_tuples (R.leftAdjoint.obj c)
  let a := Adjunction.ofIsRightAdjoint R
  have w' : r ≫ toAll _ = d := by
    rw [Category.assoc, relabel_comp_toAll x φ.surjective, w]
  have := h.isIso_pushMap h₁ w' (a.isUniversalArrowTo_unit c)
  exact ⟨n, _, ⟨asIso (h.pushMap h₁ r w' (a.unit.app c))⟩⟩

variable (x e he)

/-- **Pushforwards from tuples are closed under convolution.** -/
instance isMonoidal_tuplePushes : (tuplePushes x e he).IsMonoidal where
  prop_unit := by
    have := quasicategory_dgAlgebra k
    let F := framedPullbacks (isCoCartesianFamily_moduleFamilyProj k) e he (x := x)
    obtain ⟨n, a, ⟨j⟩⟩ := tuplePushes_push
      (isAdjointableMap_of_comp_toAll x (constantTuple_comp_toAll x PUnit))
      (constantTuple_comp_toAll x PUnit) (HasPush.unit F (toColours _ _))
    exact ⟨n, a, ⟨(HasPush.unitIso F _).symm ≪≫ j⟩⟩
  prop_tensor := by
    have := quasicategory_dgAlgebra k
    rintro Z Z₁ ⟨n, a, ⟨i⟩⟩ ⟨m, a₁, ⟨i₁⟩⟩
    obtain ⟨l, b, ⟨j⟩⟩ := tuplePushes_push (isAdjointableMap_joinTuples x _ _)
      (joinTuples_comp_toAll x _ _) ((hasPush_tuples a).tensor (hasPush_tuples a₁))
    exact ⟨l, b, ⟨(i ⊗ᵢ i₁) ≪≫ ((hasPush_tuples a).tensorIso (hasPush_tuples a₁)).symm ≪≫ j⟩⟩

variable {x e he}

/-- **Pushforwards from tuples detect zero.** -/
theorem isZero_of_tuplePushes
    {Y : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    (hY : ∀ Z, tuplePushes x e he Z → ∀ f : Z ⟶ Y, f = 0) : IsZero Y := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  refine IsZero.of_full_of_faithful_of_isZero (toColours hm _) Y
    (isZero_of_framedTuples x e he fun n => (IsZero.iff_id_eq_zero _).2 ?_)
  let a := ((framedPullbacks hm e he).map (toAll (tuples x (ULift.{u} (Fin (n.down + 1)))))).obj
    ((toColours hm _).obj Y)
  obtain ⟨f, hf⟩ := ((hasPush_tuples a).pushEquiv Y).surjective (𝟙 a)
  have h₀ : f = 0 := hY _ ⟨n.down, a, ⟨Iso.refl _⟩⟩ f
  refine hf.symm.trans (((hasPush_tuples a).pushEquiv_apply f).trans ?_)
  rw [h₀, Functor.map_zero, Functor.map_zero]
  exact comp_zero

end FramedConvolution

end SatakeTheory.CoarseFunctor

end
