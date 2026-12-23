import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionKinds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.BoundedClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FinitePushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FiniteFibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Convolution keeps bounds at field points

Pushforward to all finite subsets that contain a point keeps the bounds of sheaves at field points.
So the sheaves without positive homology at field points are closed under convolution.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.mul_mem_boundedClasses`: tensor products.
* `SatakeTheory.CoarseFunctor.FramedFamily.FramedHo`: the category with the convolution product.
* `SatakeTheory.CoarseFunctor.FramedFamily.fieldBound_push`: pushforwards.
* `SatakeTheory.CoarseFunctor.FramedFamily.isMonoidal_fieldBound`: convolution products.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral Opposite SSet

noncomputable section

/-- Along equivalences of both categories, universal arrows come from universal arrows. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.exists_of_equivalence {C D C' D' : Type*}
    [Category* C] [Category* D] [Category* C'] [Category* D'] {G : D ⥤ C} {G' : D' ⥤ C'}
    {K : C ⥤ C'} {U : D ⥤ D'} [K.IsEquivalence] [U.IsEquivalence] (e : G ⋙ K ≅ U ⋙ G') {M : C}
    {N : D} {c : C'} (i : K.obj M ≅ c) {α : c ⟶ G'.obj (U.obj N)} (hα : G'.IsUniversalArrowTo α) :
    ∃ η : M ⟶ G.obj N, G.IsUniversalArrowTo η := by
  obtain ⟨η, hη⟩ := K.map_surjective (i.hom ≫ α ≫ e.inv.app N)
  have h : K.map η ≫ e.hom.app N = i.hom ≫ α := by simp [hη]
  exact ⟨η, (map_equivalence_iff e η).1 (h ▸ (precomp_iff i.hom α).2 hα)⟩

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- The class of the structure sheaf is bounded at field points. -/
theorem one_mem_boundedClasses (Y : Prestack k) : (1 : SheafClasses Y) ∈ boundedClasses Y :=
  ⟨structureSheaf Y, fun _ _ hp hR _ hn => homologyVanishes_structureSheaf_of_field hR hp hn.ne',
    sheafClass_structureSheaf Y⟩

/-- **Products of bounded classes** are bounded. -/
theorem mul_mem_boundedClasses {Y : Prestack k} {c d : SheafClasses Y} (hc : c ∈ boundedClasses Y)
    (hd : d ∈ boundedClasses Y) : c * d ∈ boundedClasses Y := by
  obtain ⟨L, hL, rfl⟩ := hc
  obtain ⟨T, hT⟩ := exists_sheafClass_eq (sheafClass L * d)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso hT
  exact ⟨T, (fieldBound Y 0).prop_of_iso i (fieldBound_tensorClass hd hL), hT⟩

namespace FramedFamily

variable {X : Over (Spec (CommRingCat.of k))} (x : (algebraPoints X).sections) {W E : Prestack k}
  (e : E ⟶ W) (he : SSet.leftFibrations (Hom.points e))

/-- Sheaves on the framed prestack over all finite subsets that contain a point. -/
abbrev FramedHo :=
  StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))

/-- The comparison with the monoidal homotopy category. -/
abbrev framedToColours : FramedHo x e he ⥤ sheafColours ((framedSpreads x e he).obj (all x)) :=
  toSheafColours _

instance : (framedToColours x e he).IsEquivalence :=
  Operators.isEquivalence_underlyingToColours (sheafTensor _)

variable {x e he} [IsProper X.hom]
  {F : TensorPullback fun A : FramedFamily x => sheafColours ((framedSpreads x e he).obj A)}
  (hF : ∀ {A A' : FramedFamily x} (f : A ⟶ A'),
    Nonempty (F.map f ≅ colourPullback ((framedSpreads x e he).map f)))
  [HasConvolution F (all x)]

include hF

omit [IsProper X.hom] [HasConvolution F (all x)] in
/-- **Pushforward keeps bounds** at field points. -/
theorem fieldBound_push {A : FramedFamily x} (hA : A.obj.IsAdjointable)
    (hA' : HasFiniteFieldFibres A.obj.subset) {c : sheafColours ((framedSpreads x e he).obj A)}
    (hc : toSkeleton c ∈ boundedClasses _) {d : A ⟶ all x} (hd : d = A.toAll)
    (h : HasPush F d c (framedToColours x e he)) :
    fieldBound ((framedSpreads x e he).obj (all x)) 0 h.push := by
  subst hd
  obtain ⟨L, hL, hc⟩ := hc
  obtain ⟨θ⟩ := hF A.toAll
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hc
  let f := (framedSpreads x e he).map A.toAll
  have : (toSheafColours ((framedSpreads x e he).obj A)).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor _)
  have : (toSheafColours ((framedSpreads x e he).obj (all x))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor _)
  obtain ⟨η, hη⟩ := Functor.IsUniversalArrowTo.exists_of_equivalence
    (K := toSheafColours ((framedSpreads x e he).obj A)) (G := sheafPullback f)
    ((Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)).symm ≪≫
      Functor.isoWhiskerLeft (toSheafColours _) θ.symm) (M := hoObj L) i h.isUniversalArrowTo
  exact fieldBound_toAll hA hA' e he hη hL

omit [IsProper X.hom] [HasConvolution F (all x)] in
/-- Pullbacks of sheaves without positive homology at field points have bounded classes. -/
theorem toSkeleton_map_mem_boundedClasses {A : FramedFamily x} (f : A ⟶ all x)
    {N : FramedHo x e he} (hN : fieldBound ((framedSpreads x e he).obj (all x)) 0 N) :
    toSkeleton ((F.map f).obj ((framedToColours x e he).obj N)) ∈ boundedClasses _ := by
  obtain ⟨θ⟩ := hF f
  rw [CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨θ.app _⟩, Tori.toSkeleton_colourPullback]
  exact pullbackClass_mem_boundedClasses _ ⟨N.as.as, hN, rfl⟩

/-- **Convolution products keep bounds** at field points. -/
theorem isMonoidal_fieldBound :
    letI := convolution F (framedToColours x e he)
    ObjectProperty.IsMonoidal fun N : FramedHo x e he =>
      fieldBound ((framedSpreads x e he).obj (all x)) 0 N := by
  let := convolution F (framedToColours x e he)
  refine
    { prop_unit := (fieldBound _ 0).prop_of_iso (HasPush.unitIso F (framedToColours x e he))
        (fieldBound_push hF (isAdjointable_point x) (hasFiniteFieldFibres_point x)
          (one_mem_boundedClasses _) rfl (HasPush.unit F (framedToColours x e he)))
      prop_tensor := fun N N' hN hN' => (fieldBound _ 0).prop_of_iso
        (HasPush.baseTensorIso F (framedToColours x e he) N N') ?_ }
  have h : toSkeleton ((F.map (fst (all x) (all x))).obj ((framedToColours x e he).obj N) ⊗
      (F.map (snd (all x) (all x))).obj ((framedToColours x e he).obj N')) ∈ boundedClasses _ := by
    rw [Skeleton.toSkeleton_tensorObj]
    exact mul_mem_boundedClasses (toSkeleton_map_mem_boundedClasses hF _ hN)
      (toSkeleton_map_mem_boundedClasses hF _ hN')
  refine fieldBound_push hF (A := all x ⊗ all x) ((isAdjointable_all x).union (isAdjointable_all x))
    (SubsetFamily.hasFiniteFieldFibres_union (hasFiniteFieldFibres_all x)
      (hasFiniteFieldFibres_all x)) h ?_ _
  rw [Category.comp_id, Category.comp_id, Hom.mul_def, lift_fst_snd, Category.id_comp]
  rfl

end FramedFamily

end SatakeTheory.CoarseFunctor

end
