import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.StarPullbackShift

/-!
# `p^* ⊣ p_*` for a projection

Let `p : X × Y → Y` be the projection and let duality commute with its derived inverse image on
bounded complexes with holonomic cohomology.  Then `p^*` is there `Lp^*` shifted by `-dim X`, and
`p^!` is `p^*` shifted by `2 dim X`.  So for `X` of pure dimension `n` the adjunction
`Lp^*[-n] ⊣ p_*` gives `p^* ⊣ p_*`, and for any `X` the latter gives `p^! ⊣ p_* ∘ twist`, where
the twist shifts by `-2 dim X`.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_projectionStarAdjunction`.
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_projectionPullAdjunction`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

namespace SatakePackage.CategoryTheory.ObjectProperty

open _root_.CategoryTheory.ObjectProperty

variable {C : Type*} [Category C] {D : Type*} [Category D] {P₀ P : ObjectProperty C}
  {Q₀ Q : ObjectProperty D}

/-- An adjunction on full subcategories restricts to smaller ones that the functors preserve. -/
theorem nonempty_lift_adjunction (hP : P ≤ P₀) (hQ : Q ≤ Q₀) (F : C ⥤ D) (G : D ⥤ C)
    (hF : ∀ A, P A → Q (F.obj A)) (hG : ∀ B, Q B → P (G.obj B))
    {L : P₀.FullSubcategory ⥤ Q₀.FullSubcategory} {R : Q₀.FullSubcategory ⥤ P₀.FullSubcategory}
    (adj : L ⊣ R) (eL : L ⋙ Q₀.ι ≅ P₀.ι ⋙ F) (eR : R ⋙ P₀.ι ≅ Q₀.ι ⋙ G) :
    Nonempty (Q.lift (P.ι ⋙ F) (fun A => hF A.obj A.property) ⊣
      P.lift (Q.ι ⋙ G) (fun B => hG B.obj B.property)) :=
  ⟨adj.restrictFullyFaithful (fullyFaithfulιOfLE hP) (fullyFaithfulιOfLE hQ)
    ((Q₀.fullyFaithfulι.whiskeringRight _).preimageIso (Functor.isoWhiskerLeft (ιOfLE hP) eL))
    ((P₀.fullyFaithfulι.whiskeringRight _).preimageIso (Functor.isoWhiskerLeft (ιOfLE hQ) eR))⟩

end SatakePackage.CategoryTheory.ObjectProperty

namespace SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (X Y : SmoothVariety k)

/-- The derived inverse image along `p` commutes with duality. -/
abbrev ProjectionDual : Type _ :=
  (holonomicComplexes Y.obj).ι.op ⋙
      (derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom).op ⋙
        duality (pullbackVariety (toPoint X) (toPoint Y)).obj ≅
    (holonomicComplexes Y.obj).ι.op ⋙ duality Y.obj ⋙
      derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom

/-- `p^!` is the derived inverse image shifted by `dim X`. -/
def shriekProjectionIso : shriekPullback (pullbackSnd (toPoint X) (toPoint Y)).hom ≅
    derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom ⋙ fstShift X Y fun i => i :=
  haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  Functor.isoWhiskerLeft _ (componentShiftProjectionIso X Y id)

variable {X Y}

include P in
/-- `p^*` is the derived inverse image shifted by `-dim X`, where that commutes with duality. -/
theorem nonempty_starProjectionIso (hcomm : Nonempty (ProjectionDual.{w} X Y)) :
    Nonempty ((holonomicComplexes Y.obj).ι ⋙
        starPullback (pullbackSnd (toPoint X) (toPoint Y)).hom ≅
      (holonomicComplexes Y.obj).ι ⋙
        derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom ⋙
          fstShift X Y fun i => -i) :=
  haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  ⟨starPullbackShiftIso _ (P.dual Y) hcomm.some ≪≫
    Functor.isoWhiskerLeft (holonomicComplexes Y.obj).ι
      (Functor.isoWhiskerLeft _ (componentShiftProjectionIso X Y Neg.neg))⟩

include P in
/-- For a factor of dimension `n`, `p^*` is the derived inverse image shifted by `-n`. -/
theorem nonempty_starProjectionShiftIso (n : ℕ) [SmoothOfRelativeDimension n X.obj.hom]
    (hcomm : Nonempty (ProjectionDual.{w} X Y)) :
    Nonempty ((holonomicComplexes Y.obj).ι ⋙
        starPullback (pullbackSnd (toPoint X) (toPoint Y)).hom ≅
      (holonomicComplexes Y.obj).ι ⋙
        derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom ⋙
          shiftFunctor _ (-(n : ℤ))) := by
  obtain ⟨e⟩ := P.nonempty_starProjectionIso hcomm
  have : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  let : ∀ i, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing (fstDimensionLocus X Y i)
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj))) :=
    fun _ => HasDerivedCategory.standard _
  exact ⟨e ≪≫ Functor.isoWhiskerLeft (holonomicComplexes Y.obj).ι
    (Functor.isoWhiskerLeft _ (componentShiftCongr _ _ (e := fun _ => -(n : ℤ)) (fun i hi => by
      obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hi
      rw [dimensionLocus_unique hx
        ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := X.obj) n).ge trivial)]) ≪≫
      componentShiftConstIso _ _ _))⟩

/-- **`p^* ⊣ p_*` for a factor of pure dimension**, from `Lp^*[-n] ⊣ p_*` on categories containing
the bounded complexes with holonomic cohomology. -/
theorem nonempty_projectionStarAdjunction (n : ℕ) [SmoothOfRelativeDimension n X.obj.hom]
    (hcomm : Nonempty (ProjectionDual.{w} X Y))
    {P₀ : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj)))}
    {Q₀ : ObjectProperty (DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj)))}
    (hP₀ : holonomicComplexes Y.obj ≤ P₀)
    (hQ₀ : holonomicComplexes (pullbackVariety (toPoint X) (toPoint Y)).obj ≤ Q₀)
    {L : P₀.FullSubcategory ⥤ Q₀.FullSubcategory} {R : Q₀.FullSubcategory ⥤ P₀.FullSubcategory}
    (adj : L ⊣ R)
    (eL : L ⋙ Q₀.ι ≅ P₀.ι ⋙ derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom ⋙
      shiftFunctor _ (-(n : ℤ)))
    (eR : R ⋙ P₀.ι ≅ Q₀.ι ⋙ directImage (pullbackSnd (toPoint X) (toPoint Y)).hom) :
    Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      P.holPush (pullbackSnd (toPoint X) (toPoint Y))) := by
  obtain ⟨e'⟩ := P.nonempty_starProjectionShiftIso n hcomm
  obtain ⟨a⟩ := CategoryTheory.ObjectProperty.nonempty_lift_adjunction hP₀ hQ₀ _ _
    (fun N hN => (holonomicComplexes _).prop_of_iso (e'.app ⟨N, hN⟩)
      (P.star (pullbackSnd (toPoint X) (toPoint Y)) N hN))
    (P.push (pullbackSnd (toPoint X) (toPoint Y))) adj eL eR
  exact ⟨a.ofNatIsoLeft
    (((holonomicComplexes _).fullyFaithfulι.whiskeringRight _).preimageIso e'.symm)⟩

variable (X Y) in
/-- Shift on each part of `X × Y` by numbers attached to the dimensions of `X`. -/
abbrev holFstShift (d : ℕ → ℤ) :
    Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) ⥤
      Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) :=
  haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  (holonomicComplexes _).lift ((holonomicComplexes _).ι ⋙ fstShift X Y d)
    fun M => holonomicComplexes_componentShift (pairwise_disjoint_fstDimensionLocus X Y)
      (iSup_fstDimensionLocus X Y) d M.property

variable (X Y) in
/-- The shift by `d` is an equivalence, with inverse the shift by `-d`. -/
def holFstShiftEquivalence (d : ℕ → ℤ) :
    Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) ≌
      Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) :=
  haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  letI : ∀ i, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing (fstDimensionLocus X Y i)
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj))) :=
    fun _ => HasDerivedCategory.standard _
  let F := ((holonomicComplexes (pullbackVariety (toPoint X) (toPoint Y)).obj).fullyFaithfulι
    ).whiskeringRight (Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)))
  let z : ∀ a b : ℕ → ℤ, a + b = 0 → (holFstShift X Y a ⋙ holFstShift X Y b ≅ 𝟭 _) :=
    fun a b h => F.preimageIso (Functor.isoWhiskerLeft
      (holonomicComplexes (pullbackVariety (toPoint X) (toPoint Y)).obj).ι
      (componentShiftAddIso (pairwise_disjoint_fstDimensionLocus X Y)
          (iSup_fstDimensionLocus X Y) a b ≪≫
        componentShiftCongr _ _ (e := fun _ => (0 : ℤ)) (fun i _ => congrFun h i) ≪≫
          componentShiftZeroIso _ _))
  CategoryTheory.Equivalence.mk (holFstShift X Y d) (holFstShift X Y (-d)) (z _ _ (by simp)).symm
    (z _ _ (by simp))

/-- **`p^! ⊣ p_* ∘ twist`**, from `p^* ⊣ p_*`; the twist shifts by `-2 dim X`. -/
theorem nonempty_projectionPullAdjunction (hcomm : Nonempty (ProjectionDual.{w} X Y))
    (adj : Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      P.holPush (pullbackSnd (toPoint X) (toPoint Y)))) :
    Nonempty (P.holPull (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      holFstShift X Y (fun i => -2 * (i : ℤ)) ⋙
        P.holPush (pullbackSnd (toPoint X) (toPoint Y))) := by
  obtain ⟨e⟩ := P.nonempty_starProjectionIso hcomm
  obtain ⟨adj⟩ := adj
  have : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  let : ∀ i, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing (fstDimensionLocus X Y i)
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj))) :=
    fun _ => HasDerivedCategory.standard _
  let d : ℕ → ℤ := fun i => -2 * (i : ℤ)
  let i₀ : P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⋙ holFstShift X Y (-d) ≅
      P.holPull (pullbackSnd (toPoint X) (toPoint Y)) :=
    ((holonomicComplexes _).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerRight e (fstShift X Y (-d)) ≪≫
        Functor.isoWhiskerLeft (holonomicComplexes Y.obj).ι (Functor.isoWhiskerLeft
          (derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom)
          (componentShiftAddIso (pairwise_disjoint_fstDimensionLocus X Y)
            (iSup_fstDimensionLocus X Y) (fun i => -(i : ℤ)) (-d) ≪≫
          componentShiftCongr _ _ (d := (fun i : ℕ => -(i : ℤ)) + -d)
            (e := fun i => (i : ℤ)) (fun i _ => show -(i : ℤ) + -(-2 * (i : ℤ)) = i by ring)) ≪≫
          (shriekProjectionIso X Y).symm))
  exact ⟨(adj.comp (holFstShiftEquivalence X Y d).symm.toAdjunction).ofNatIsoLeft i₀⟩

end SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation
