import Canon.Lemmas.CategoryTheory.Triangulated.DualResolutions
import Canon.Lemmas.CategoryTheory.Triangulated.ExactDetection
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SheafDegrees

/-!
# Resolutions on a stack that is affine over another

Let `a : T ⟶ Y` be an affine map of perfect Artin stacks.  If the direct image of the structure
sheaf of `T` and the exceptional inverse image of that of `Y` are compact, the sheaves on `T` with
compact direct image have resolutions and coresolutions by compact sheaves.

## Main result

* `SatakeTheory.hasResolutions_of_affineMap`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick ZeroObject
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T Y : Prestack k}

/-- **Resolutions and coresolutions** by compact sheaves on a stack that is affine over another. -/
theorem hasResolutions_of_affineMap (hT : IsPerfectArtinStack T) (hY : IsPerfectArtinStack Y)
    {a : T ⟶ Y} (ha : IsAffineMorphism (Hom.points a))
    {q : ColoursQCoh hm T ⥤ ColoursQCoh hm Y} {r : ColoursQCoh hm Y ⥤ ColoursQCoh hm T}
    (adj : pullbackColourMap hm a ⊣ q) (hq : ∀ X M, IsIso (adj.projectionMap X M)) (adj' : q ⊣ r)
    (hq₁ : factorsFiniteSums.{u} (ColoursQCoh hm Y) (q.obj (𝟙_ _)))
    (hr₁ : factorsFiniteSums.{u} (ColoursQCoh hm T) (r.obj (𝟙_ _)))
    {t : TStructure (ColoursQCoh hm T)}
    (ht : ∀ F, t.le 0 ((toColours hm T).obj (hoObj F)) ↔ F ∈ connectiveSheaves T) :
    HasResolutions t (fun P => factorsFiniteSums.{u} _ P ∧ t.le 0 P)
      ((factorsFiniteSums.{u} _).inverseImage q) ∧
    ∀ M, factorsFiniteSums.{u} _ (q.obj M) → ∃ b, ∀ n, t.ge n M →
      HasCoresolutions t (fun P => factorsFiniteSums.{u} _ P ∧
        ∀ N, t.le (-1) N → ∀ f : P ⟶ N, f = 0) b M := by
  obtain ⟨s, hs⟩ := exists_tStructure_colours (hm := hm) hY.1
  obtain ⟨hc, hc'⟩ := reflectsIsomorphisms_affinePushforward ha adj
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : q.IsTriangulated := adj.isTriangulated_rightAdjoint
  let p := pullbackColourMap hm a
  have hp₀ (M) (hM : s.le 0 M) : t.le 0 (p.obj M) := by
    let i := (toColours hm Y).objObjPreimageIso M
    have h := (hs _).1 ((s.le 0).prop_of_iso i.symm hM)
    exact (t.le 0).prop_of_iso ((Tori.hoToColoursSquare hm a).app _ ≪≫ p.mapIso i)
      ((ht ((underlyingPullback a).app _ _)).2 fun y => (congrArg (fun T => ∀ a, ∀ n < (0 : ℤ),
        (T.obj a).toDGModule.HomologyVanishes n) (valueTuple_pullback a _ y)).mpr (h _))
  have hp (M n) (hM : s.le n M) : t.le n (p.obj M) := le_obj_of_le_zero hp₀ M n hM
  have hq₀ (M) (hM : t.le 0 M) : s.le 0 (q.obj M) := by
    let i := (toColours hm T).objObjPreimageIso M
    obtain ⟨F', hF', ⟨j⟩⟩ := hc' _ ((ht _).1 ((t.le 0).prop_of_iso i.symm hM))
    exact (s.le 0).prop_of_iso (j ≪≫ q.mapIso i) ((hs _).2 hF')
  have hle (M n) (hM : t.le n M) : s.le n (q.obj M) := le_obj_of_le_zero hq₀ M n hM
  have hge (M n) (hM : t.ge n M) : s.ge n (q.obj M) :=
    ((s.isGE_iff_orthogonal (n - 1) n (by ring) _).2 fun Z f hZ =>
      (adj.homEquiv _ _).symm.injective
        ((t.zero_of_isLE_of_isGE _ (n - 1) n (by lia) ⟨hp _ _ hZ.le⟩ ⟨hM⟩).trans
          (t.zero_of_isLE_of_isGE _ (n - 1) n (by lia) ⟨hp _ _ hZ.le⟩ ⟨hM⟩).symm)).ge
  have hz (M) (hM : IsZero (q.obj M)) : IsZero M := by
    have : IsIso (q.map (0 : M ⟶ 0)) :=
      ⟨0, hM.eq_of_src _ _, (q.map_isZero (isZero_zero _)).eq_of_src _ _⟩
    have := isIso_of_reflects_iso (0 : M ⟶ 0) q
    exact (isZero_zero _).of_iso (asIso (0 : M ⟶ 0))
  have hq' (M : ColoursQCoh hm T) (X : ColoursQCoh hm Y) : IsIso (adj.projectionMapRight M X) := by
    rw [adj.projectionMapRight_eq]
    infer_instance
  have hK := factorsFiniteSums_iff_exactPairing (hm := hm) hY
  have hL := factorsFiniteSums_iff_exactPairing (hm := hm) hT
  have hL' (X X' : ColoursQCoh hm T) [ExactPairing X X'] : factorsFiniteSums.{u} _ X :=
    (hL X).2 ⟨X', ⟨inferInstance⟩⟩
  have hle' := le_obj_iff_of_exact hle hge hz
  exact ⟨hasResolutions_of_dual adj hK hL' hle' hp hq₁, fun M hM =>
    exists_hasCoresolutions_of_dual adj hK hL' hle' hp hq₁ adj' ((hL _).1 hr₁)
      (fun X hX => exists_forall_hom_eq_zero ht hX) (ge_obj_iff_of_exact hle hge hz) hM⟩

end SatakeTheory

end
