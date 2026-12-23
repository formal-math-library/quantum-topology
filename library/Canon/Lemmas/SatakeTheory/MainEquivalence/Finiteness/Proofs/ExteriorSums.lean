import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.NoetherianImages

/-!
# Direct images from products with affine schemes

Let `S` be an affine scheme.  The direct image of the inverse image of a sheaf along the projection
from `S × Y` to `Y` is a sum of copies of the sheaf, given by functions on `S`.

## Main results

* `SatakeTheory.exists_isColimit_exterior`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick Functor.LaxMonoidal Functor.OplaxMonoidal
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours

/-- The endomorphisms of the unit act from both sides in the same way. -/
theorem rightUnitor_inv_comp_whiskerLeft {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] (a : End (𝟙_ D)) (X : D) :
    (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom = unitScalar a X := by
  have h : unitScalar a (𝟙_ D) = a := by simp [unitScalar, unitors_equal, unitors_inv_equal]
  conv_lhs => rw [← h, whiskerLeft_unitScalar, ← comp_unitScalar, Iso.inv_hom_id_assoc]

/-- A map from a compact object to a sum of copies is a finite sum of maps to the copies. -/
theorem exists_eq_sum_of_isColimit {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]
    {B : Type u} {M N Z : C} {i : B → (N ⟶ Z)} (hi : IsColimit (Cofan.mk Z i))
    (hM : factorsFiniteSums.{u} C M) (g : M ⟶ Z) :
    ∃ (s : Finset B) (f : B → (M ⟶ N)), g = ∑ b ∈ s, f b ≫ i b := by
  let t : Z ≅ ∐ fun _ : B => N := hi.coconePointUniqueUpToIso (coproductIsCoproduct fun _ : B => N)
  have ht (b) : Sigma.ι (fun _ : B => N) b ≫ t.inv = i b :=
    hi.comp_coconePointUniqueUpToIso_inv (coproductIsCoproduct fun _ : B => N) ⟨b⟩
  obtain ⟨s, hs⟩ := hM (fun _ : B => N) (g ≫ t.hom)
  refine ⟨s, fun b => (g ≫ t.hom) ≫ sigmaProj (fun _ : B => N) b, ?_⟩
  refine (cancel_mono t.hom).1 (hs.symm.trans ?_)
  rw [sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ht]
  simp

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Y : Prestack k}

/-- **Direct images of inverse images** along the projection from the product with an affine scheme
are sums of copies, by functions on the scheme. -/
theorem exists_isColimit_exterior {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
    {P : ColoursQCoh hm (prod S Y) ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm (prod.snd S Y) ⊣ P) :
    ∃ (B : Type u) (v : B → End (𝟙_ (ColoursQCoh hm S))), ∀ N : ColoursQCoh hm Y,
      Nonempty (IsColimit (Cofan.mk (P.obj ((pullbackColourMap hm (prod.snd S Y)).obj N)) fun b =>
        adj.unit.app N ≫ P.map (unitScalar (mapUnit (pullbackColourMap hm (prod.fst S Y)) (v b))
          ((pullbackColourMap hm (prod.snd S Y)).obj N)))) := by
  have hS : IsPerfectArtinStack S := isPerfectArtinStack_of_isStronglyInitial hy
  obtain ⟨S₀, a₀, -⟩ := exists_pushforward_toPoint hm S hS.2.1 hS.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm S)
    (isSymMonFunctor_pullback hm (toPoint S)) a₀
  let adj₀ := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint S))
  obtain ⟨B, v, hv⟩ := exists_isColimit_sections adj₀ hO
  refine ⟨B, v, fun N => ?_⟩
  obtain ⟨hc⟩ := Tori.nonempty_isColimit_exteriorSections hS adj₀ adj hv N
  let X := (pullbackColourMap hm (prod.snd S Y)).obj N
  let F := pullbackColourMap hm (prod.fst S Y)
  let j : X ⊗ F.obj (𝟙_ _) ≅ X := whiskerLeftIso X (Functor.Monoidal.εIso F).symm ≪≫ ρ_ X
  refine ⟨hc.ofIsoColimit (Cofan.ext (P.mapIso j) fun b => ?_)⟩
  have h : ((ρ_ X).inv ≫ X ◁ (ε F ≫ F.map (v b))) ≫ j.hom = unitScalar (mapUnit F (v b)) X := by
    rw [← rightUnitor_inv_comp_whiskerLeft, mapUnit_apply]
    simp [j, Functor.Monoidal.εIso]
  refine (congrArg (· ≫ P.map j.hom) (adj.homEquiv_unit _ _ _)).trans ?_
  rw [Category.assoc, ← P.map_comp, h]
  rfl

/-! ### Functions on the affine scheme -/

variable {R : Type u} [CommRing R] [Algebra k R]

attribute [local instance] linearColours linear_pullbackColourMap

/-- The endomorphisms of the unit are multiplied in one way. -/
theorem smul_eq_unitScalar (c : k) {X Z : ColoursQCoh hm Y} (f : X ⟶ Z) :
    c • f = unitScalar (c • 𝟙 (𝟙_ _)) X ≫ f := by
  have h : c • 𝟙 (𝟙_ (ColoursQCoh hm Y)) = scalars hm Y c := by
    change unitScalar (scalars hm Y c) _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    simp [unitScalar, unitors_equal, unitors_inv_equal]
  rw [h]
  rfl

section Functions

variable (Y) (ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S)))

/-- Functions on `S` act on the sheaves on `S × Y`. -/
@[reducible] def linearProd : Linear R (ColoursQCoh hm (prod S Y)) :=
  linearOfUnit ((mapUnit (pullbackColourMap hm (prod.fst S Y))).comp ρ.toRingHom)

theorem isScalarTower_linearProd (X Z : ColoursQCoh hm (prod S Y)) :
    letI := linearProd Y ρ
    IsScalarTower k R (X ⟶ Z) := by
  let := linearProd Y ρ
  refine .of_algebraMap_smul fun c f => ?_
  rw [smul_eq_unitScalar]
  change unitScalar (mapUnit _ (ρ (algebraMap k R c))) X ≫ f = _
  rw [ρ.commutes, mapUnit_apply]
  refine congrArg (unitScalar · X ≫ f) ?_
  let F := pullbackColourMap hm (prod.fst S Y)
  change ε F ≫ F.map (c • 𝟙 _) ≫ η F = _
  rw [F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η]

variable {Y ρ}

/-- **Maps from a compact sheaf** between inverse images are sums of multiples of inverse images by
functions. -/
theorem span_range_map_prodSnd {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
    (hρ : Function.Surjective ρ) {P : ColoursQCoh hm (prod S Y) ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm (prod.snd S Y) ⊣ P) {M N : ColoursQCoh hm Y}
    (hM : factorsFiniteSums.{u} (ColoursQCoh hm Y) M) :
    letI := linearProd Y ρ
    Submodule.span R (Set.range fun f : M ⟶ N => (pullbackColourMap hm (prod.snd S Y)).map f) =
      ⊤ := by
  let := linearProd Y ρ
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨B, v, hv⟩ := exists_isColimit_exterior hy hO adj
  obtain ⟨h⟩ := hv N
  obtain ⟨s, f, hf⟩ := exists_eq_sum_of_isColimit h hM (adj.homEquiv _ _ g)
  choose r hr using fun b => hρ (v b)
  have : P.Additive := adj.right_adjoint_additive
  let L := pullbackColourMap hm (prod.snd S Y)
  have hg : g = ∑ b ∈ s, r b • L.map (f b) := (adj.homEquiv _ _).injective <| hf.trans <| by
    rw [adj.homEquiv_unit, P.map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = adj.unit.app M ≫ P.map (unitScalar (mapUnit _ (ρ (r b))) _ ≫ L.map (f b))
    rw [← comp_unitScalar, hr, P.map_comp]
    exact (adj.unit_naturality_assoc _ _).symm
  rw [hg]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨f b, rfl⟩)

end Functions

end SatakeTheory

end
