import Canon.Lemmas.MainEquivalence.CompactValues.Telescope
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours

/-!
# Direct images from the local systems reduced at a point

Let `T` be the telescope of sheaves `W n` on a prestack `Z`.  If maps to the value of `T` along `e`,
times a sheaf `N`, are maps to a sheaf `M` after inverse image along `p`, then the direct image of
`M` along a composite of `p` is the telescope of the direct images of the values of the `W n` times
`N`.
This applies to the local systems with values in an open part of `Z` that are reduced at a point.

## Main results

* `MainEquivalence.exists_triangle_directImage`: direct images as telescopes.
* `MainEquivalence.exists_triangle_reducedSystems`: direct images from the reduced local systems.
-/

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated Triangulated.CompactThick Simplicial
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftRightColours
  isTriangulatedRightColours commShiftPullback isTriangulated_pullbackColourMap
  preservesCoproducts_tensorRight SatakeTheory.Tori.preservesCoproducts_pullbackColourMap

/-- **Direct images as telescopes.** -/
theorem exists_triangle_directImage {V L Y Z : Prestack k} {e : L ⟶ Z} {g : L ⟶ Y} {p : V ⟶ L}
    {q : V ⟶ Y} (hq : p ≫ g = q) {T : ColoursQCoh hm Z} {N : ColoursQCoh hm L}
    {M : ColoursQCoh hm V}
    {β : (pullbackColourMap hm p).obj ((pullbackColourMap hm e).obj T ⊗ N) ⟶ M}
    (hβ : ∀ K, Function.Bijective fun φ : K ⟶ (pullbackColourMap hm e).obj T ⊗ N =>
      (pullbackColourMap hm p).map φ ≫ β) {W : ℕ → ColoursQCoh hm Z} {s : ∀ n, W n ⟶ W (n + 1)}
    {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} W s) a b ∈ distTriang (ColoursQCoh hm Z))
    {R : ColoursQCoh hm L ⥤ ColoursQCoh hm Y} (aR : pullbackColourMap hm g ⊣ R)
    (hR : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R)
    {Q : ColoursQCoh hm V ⥤ ColoursQCoh hm Y} (aQ : pullbackColourMap hm q ⊣ Q) :
    ∃ (a' : _ ⟶ Q.obj M) (b' : _ ⟶ _), Triangle.mk (telescopeMap.{u}
      (fun n => R.obj ((pullbackColourMap hm e).obj (W n) ⊗ N)) fun n =>
        R.map ((pullbackColourMap hm e).map (s n) ▷ N)) a' b' ∈ distTriang (ColoursQCoh hm Y) := by
  let := aR.rightAdjointCommShift ℤ
  have := aR.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := aR.isTriangulated_rightAdjoint
  let F := pullbackColourMap hm e ⋙ tensorRight N ⋙ R
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) F :=
    have := comp_preservesColimitsOfShape (J := Discrete J) (tensorRight N) R
    comp_preservesColimitsOfShape _ _
  obtain ⟨a', b', h⟩ := exists_telescope_map F hT
  subst hq
  have := isIso_directImageArrow (pullbackColourMapComp hm p g) aR aQ hβ
  exact ⟨_, exists_telescope_of_iso h (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (asIso (directImageArrow (pullbackColourMapComp hm p g) aR aQ β))⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : point k ⟶ schemeDeRham X) {Z BP BM : Prestack k}
  {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
  (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
    (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
  {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
  (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : BP ⟶ subprestack Z hS}
  (ht : InfinityCat.IsEquivalence (Hom.points t)) {i : BM ⟶ BP}
  (hb : IsAffineMorphism (Hom.points (i ≫ t ≫ subprestackMap Z hS))) {T : ColoursQCoh hm Z}
  {α : (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).obj T ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ T =>
    (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).map φ ≫ α)
  (N : ColoursQCoh hm (localSystems X Z))

include hJ hSJ ht hb hα

/-- **Direct images from the reduced local systems** with values in an open part of `Z` are
telescopes of direct images from the local systems with values in `Z`. -/
theorem exists_triangle_reducedSystems {W : ℕ → ColoursQCoh hm Z} {s : ∀ n, W n ⟶ W (n + 1)}
    {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} W s) a b ∈ distTriang (ColoursQCoh hm Z)) {Y : Prestack k}
    {g : localSystems X Z ⟶ Y} {R : ColoursQCoh hm (localSystems X Z) ⥤ ColoursQCoh hm Y}
    (aR : pullbackColourMap hm g ⊣ R) (hR : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R)
    {q : reducedSystems x i ⟶ Y}
    (hq : fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS) ≫ g = q)
    {Q : ColoursQCoh hm (reducedSystems x i) ⥤ ColoursQCoh hm Y} (aQ : pullbackColourMap hm q ⊣ Q) :
    ∃ (a' : _ ⟶ Q.obj ((pullbackColourMap hm (fibreProduct.fst _ _ ≫ localSystemsMap X
          (t ≫ subprestackMap Z hS) : reducedSystems x i ⟶ _)).obj N)) (b' : _ ⟶ _),
      Triangle.mk (telescopeMap.{u}
        (fun n => R.obj ((pullbackColourMap hm (evaluationAt x Z)).obj (W n) ⊗ N)) fun n =>
          R.map ((pullbackColourMap hm (evaluationAt x Z)).map (s n) ▷ N)) a' b' ∈
        distTriang (ColoursQCoh hm Y) := by
  obtain ⟨β, hβ⟩ := exists_couniversal_reducedSystems x hJ hS hSJ ht hb hα N
  exact exists_triangle_directImage ((Category.assoc _ _ _).trans hq) hβ hT aR hR aQ

end MainEquivalence

end
