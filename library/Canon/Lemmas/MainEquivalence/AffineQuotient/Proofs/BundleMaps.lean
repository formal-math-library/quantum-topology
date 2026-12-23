import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.NonzeroProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineSections

/-!
# Vector bundles have maps to the structure sheaf in degree zero

On an affine scheme the maps from a vector bundle to the shifts of the structure sheaf are zero,
unless the shift is trivial.  So the same is true on a stack with an affine scheme over it such that
inverse images there are faithful, like the quotient of an affine scheme by a reductive group.

## Main results

* `MainEquivalence.IsAffineQuotient.subsingleton_shift_hom_unit`: the quotient of an affine scheme.
* `MainEquivalence.subsingleton_shift_hom_of_isReductive`: the classifying stack.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory SatakeTheory.DerivedFoundations SatakeTheory.CoarseFunctor
  SatakeTheory.Tori LanglandsSpectral LanglandsSpectral.RankOne

noncomputable section

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback commShiftRightColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Z : Prestack k} {A : CommAlgCat.{u} k}
  {v : (dgPoints S : SSet.{u + 1}) _⦋0⦌}

/-- Vector bundles on an affine scheme have maps to the structure sheaf in degree zero alone. -/
theorem subsingleton_shift_hom_unit (hv : IsStronglyInitial v)
    (hA : (dgPoints.algebra S).app _ v = algebraVertex (resolvedObj k A)) {E : ColoursQCoh hm S}
    (hE : toSkeleton E ∈ bundleClasses S) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (E⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)) := by
  have h (X : ColoursQCoh hm S) := toSkeleton_mem_connectiveClasses_iff hv (W := X)
  obtain ⟨hE, o, o', ⟨_⟩, ho, ho'⟩ := hE
  rcases hn.lt_or_gt with hn | hn
  · obtain ⟨i⟩ : Nonempty (o ≅ E) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ho
    have := (h o').1 ho' n hn
    let j : (𝟙_ (ColoursQCoh hm S))⟦n⟧ ⊗ (show ColoursQCoh hm S from o) ≅ E⟦n⟧ :=
      ((tensorRight (show ColoursQCoh hm S from o)).commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso (λ_ _ ≪≫ i)
    exact ((j.symm.homCongr (Iso.refl _)).trans
      ((tensorRightHomEquiv _ o o' _).trans ((Iso.refl _).homCongr (λ_ _)))).subsingleton_congr.2
        this
  · have h₁ (m : ℤ) (hm' : m < n) : Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦m⟧ ⟶ E⟦n⟧) := by
      have := (h E).1 hE (m - n) (by lia)
      let i : (𝟙_ (ColoursQCoh hm S))⟦m⟧ ≅ (𝟙_ (ColoursQCoh hm S))⟦m - n⟧⟦n⟧ :=
        (shiftFunctorAdd' _ (m - n) n m (by lia)).app _
      exact ((i.homCongr (Iso.refl _)).trans (Functor.FullyFaithful.ofFullyFaithful
        (shiftFunctor _ n)).homEquiv.symm).subsingleton_congr.2 this
    have := h₁ 0 hn
    have : Subsingleton (𝟙_ (ColoursQCoh hm S) ⟶ E⟦n⟧) :=
      (((shiftFunctorZero _ ℤ).app _).homCongr (Iso.refl _)).subsingleton_congr.1 this
    exact ⟨fun a b => hom_ext_of_forall_section hv hA ((h _).2 fun m hm' => h₁ m (by lia))
      fun s => by rw [Subsingleton.elim s 0, zero_comp, zero_comp]⟩

/-- Inverse images of vector bundles. -/
theorem toSkeleton_pullback_mem_bundleClasses (q : S ⟶ Z) {E : ColoursQCoh hm Z}
    (hE : toSkeleton E ∈ bundleClasses Z) :
    toSkeleton ((pullbackColourMap hm q).obj E) ∈ bundleClasses S := by
  rw [toSkeleton_pullbackColourMap]
  exact pullbackClass_mem_bundleClasses q hE

/-- Vector bundles have maps to the structure sheaf in degree zero alone, if the inverse image on an
affine scheme is faithful. -/
theorem subsingleton_shift_hom_unit_of_faithful (hv : IsStronglyInitial v)
    (hA : (dgPoints.algebra S).app _ v = algebraVertex (resolvedObj k A)) {q : S ⟶ Z}
    [(pullbackColourMap hm q).Faithful] {E : ColoursQCoh hm Z}
    (hE : toSkeleton E ∈ bundleClasses Z) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (E⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm Z)) := by
  let F := pullbackColourMap hm q
  have := subsingleton_shift_hom_unit hv hA (toSkeleton_pullback_mem_bundleClasses q hE) hn
  have : Subsingleton (F.obj (E⟦n⟧) ⟶ F.obj (𝟙_ _)) := (((F.commShiftIso n).app E).homCongr
    (Functor.Monoidal.εIso F).symm).subsingleton_congr.2 this
  exact F.map_injective.subsingleton

section Quotient

variable {H R : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)

include hH hη

/-- **Vector bundles on the quotient of an affine scheme** by a connected reductive group have maps
to the structure sheaf in degree zero alone. -/
theorem IsAffineQuotient.subsingleton_shift_hom_unit [CommRing R] [Algebra k R]
    {c : AffineCoaction k H R}
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
    (h : IsAffineQuotient η c ζ f) {E : ColoursQCoh hm Z} (hE : toSkeleton E ∈ bundleClasses Z)
    {n : ℤ} (hn : n ≠ 0) : Subsingleton (E⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm Z)) := by
  obtain ⟨v, hv, hvR⟩ := h.exists_dgPoint_torsor hη
  obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction f hη
  obtain ⟨r⟩ := nonempty_retract_torsor f hη hH adj
  have : (pullbackColourMap hm (torsor.proj η f)).Faithful := faithful_of_retract r
  exact subsingleton_shift_hom_unit_of_faithful (q := torsor.proj η f) hv hvR hE hn

/-- **Vector bundles on the classifying stack** of a connected reductive group have maps between
them in degree zero alone. -/
theorem subsingleton_shift_hom_of_isReductive {E O O' : ColoursQCoh hm BG} [ExactPairing O O']
    (hE : toSkeleton E ∈ bundleClasses BG) (hO : toSkeleton O ∈ bundleClasses BG) {n : ℤ}
    (hn : n ≠ 0) : Subsingleton (E⟦n⟧ ⟶ O') := by
  have : SplitMonoCategory (Comod.{u, u, u} k H) := ⟨fun {V _} g _ =>
    have := injective_comod hH V
    ⟨⟨Injective.factorThru (𝟙 V) g, Injective.comp_factorThru _ _⟩⟩⟩
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η
  obtain ⟨o, ho, hoA⟩ := exists_dgPoint_of_isStronglyInitial (S := point k)
    (isStronglyInitial_ofAlgebraFunctor_ground k) rfl
  have : (sheafPullback π).Faithful := faithful_pullback_trivialTorsor hη hπ
  have : (pullbackColourMap hm π).Faithful := faithful_colourPullback π
  have := subsingleton_shift_hom_unit_of_faithful (q := π) ho hoA (E := E ⊗ O)
    (by rw [Skeleton.toSkeleton_tensorObj]; exact mul_mem hE hO) hn
  exact ((((tensorRight O).commShiftIso n).app E).symm.homCongr (Iso.refl _) |>.trans
    ((tensorRightHomEquiv _ O O' _).trans ((Iso.refl _).homCongr (λ_ _)))).subsingleton_congr.1
      this

end Quotient

end MainEquivalence

end
