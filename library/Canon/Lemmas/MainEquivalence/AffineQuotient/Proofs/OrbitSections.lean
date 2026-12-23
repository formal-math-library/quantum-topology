import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.NonzeroSteps
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationUnion
import Canon.Lemmas.MainEquivalence.CompactValues.Telescope
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorSections
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Sections over an orbit

Let `Z` be a stack over the classifying stack of a reductive group `Γ`, and let `κ` be a section of
the inverse image of an irreducible representation.  Products of representations and `κ` give a
sequence of sheaves on `Z`.  On a classifying stack over `Z` where `κ` is not zero, its telescope is
the sheaf of a representation that is a union.

## Main results

* `MainEquivalence.map_ne_zero_of_isSplitMono`: `κ` is not zero near a point where it splits.
* `MainEquivalence.isRepresentationClass_of_products`: the telescope.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated Triangulated.CompactThick Opposite
  Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours hasCoproductsColours
  commShiftPullback isTriangulated_pullbackColourMap

/-- The structure sheaf of the point is not zero. -/
theorem id_tensorUnit_ne_zero : 𝟙 (𝟙_ (ColoursQCoh hm (Prestack.point k))) ≠ 0 := by
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (Prestack.point k)
  refine fun h => id_unitObject_ne_zero ((toColours hm (Prestack.point k)).map_injective ?_)
  rw [CategoryTheory.Functor.map_id, Functor.map_zero, ← e.hom_inv_id, ← Category.id_comp e.inv, h,
    zero_comp, comp_zero]

/-- A section that splits at a point over the ground field is not zero near the point. -/
theorem map_ne_zero_of_isSplitMono (s : Prestack.point k ⟶ Y) (g : Y ⟶ Z) {E : ColoursQCoh hm Z}
    {κ : 𝟙_ _ ⟶ E} (h : IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z
      ((Hom.points (s ≫ g)).app _ (groundPoint k).1.1))).map κ)) :
    (pullbackColourMap hm g).map κ ≠ 0 := by
  have hg : IsStronglyInitial (groundPoint k).1.1 :=
    (isEquivalence_toAnimated k).isStronglyInitial_app (isStronglyInitial_groundSemifree k)
  have := animatedAlgebras.quasicategory k
  obtain ⟨σ, hσ, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (pointSlice.leftFibrations_points Z ((Hom.points (s ≫ g)).app _ (groundPoint k).1.1))
      (Hom.points (s ≫ g)) hg (pointSlice.identityPoint Z _) (pointSlice.toBase_identityPoint Z _)
  have hσp : σ ≫ (pointSlice Z _).proj = (Prestack.point k).proj :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.proj) hσ).trans (Hom.points_proj (s ≫ g)))
  let j : Prestack.point k ⟶ pointSlice Z ((Hom.points (s ≫ g)).app _ (groundPoint k).1.1) :=
    ObjectProperty.homMk (Over.homMk σ hσp)
  have hj : j ≫ pointSlice.toBase Z _ = s ≫ g :=
    InducedCategory.hom_ext (Over.OverMorphism.ext hσ)
  clear_value j
  intro h₀
  have h₁ : (pullbackColourMap hm (j ≫ pointSlice.toBase Z _)).map κ = 0 := by
    rw [hj, ← NatIso.naturality_1 (pullbackColourMapComp hm s g), Functor.comp_map, h₀,
      Functor.map_zero, zero_comp, comp_zero]
  have h₂ := NatIso.naturality_2 (pullbackColourMapComp hm j (pointSlice.toBase Z _)) κ
  rw [h₁, zero_comp, comp_zero, Functor.comp_map] at h₂
  refine id_tensorUnit_ne_zero (hm := hm) (IsZero.eq_of_src ?_ _ _)
  exact (IsZero.of_mono_eq_zero _ h₂.symm).of_iso (Functor.Monoidal.εIso _ ≪≫
    (pullbackColourMap hm j).mapIso (Functor.Monoidal.εIso _))

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG BP : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {P : Type u} [CommRing P] [HopfAlgebra k P] [Algebra.FiniteType k P]
  {ηP : classifyingPoints k P ⟶ BP.obj}

/-- The telescope of the products after `κ`, on a classifying stack where `κ` is not zero. -/
theorem isRepresentationClass_of_products (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) (hP : IsClassifyingStack k P ηP) {V₁ : FDComod.{u, u} k H}
    [Simple V₁] {V : ℕ → FDComod.{u, u} k H} {E₁ : ColoursQCoh hm BG} {E : ℕ → ColoursQCoh hm BG}
    (hE₁ : IsRepresentationClass η (degreeZero V₁) (toSkeleton E₁))
    (hE : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (E n)))
    {p : ∀ n, E₁ ⊗ E n ⟶ E (n + 1)} (hp : ∀ n, p n ≠ 0) {f : Z ⟶ BG}
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E₁} {T : ColoursQCoh hm Z} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (E n)) fun n =>
      (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) E₁ (E n) ≫
        (pullbackColourMap hm f).map (p n)) a b ∈ distTriang (ColoursQCoh hm Z)) {g : BP ⟶ Z}
    (hκ : (pullbackColourMap hm g).map κ ≠ 0) {Q : Comod.{u, u, u} k P}
    {W : ℕ → Comod.{u, u, u} k P} (hW : ∀ n, IsRepresentationClass ηP (inDegreeZero (W n))
      (pullbackClass (g ≫ f) (toSkeleton (E n)))) {q : ∀ n, W n ⟶ Q} (hq : ∀ n, Mono (q n))
    {w : ∀ n, W n ⟶ W (n + 1)} (hw : ∀ n, w n ≫ q (n + 1) = q n)
    (hQ : ∀ r : Q, ∃ n, r ∈ LinearMap.range (Comod.Hom.toLinearMap (q n)))
    (hw' : ∀ n (w' : W n ⟶ W (n + 1)), ∃ a : k, w' = a • w n) :
    IsRepresentationClass ηP (inDegreeZero Q) (toSkeleton ((pullbackColourMap hm g).obj T)) := by
  let F := pullbackColourMap hm f
  let G := pullbackColourMap hm g
  have := Tori.preservesCoproducts_pullbackColourMap g (hq := hm) (ULift.{u} ℕ)
  obtain ⟨a', b', hT'⟩ := exists_telescope_map G hT
  refine isRepresentationClass_of_union hP hq hw hQ hw' (fun n => ?_) (fun n h => ?_) hT'
  · rw [RK1.toSkeleton_pullbackColourMap, RK1.toSkeleton_pullbackColourMap,
      pullbackClass_pullbackClass]
    exact hW n
  · refine comp_product_ne_zero hH hη hE₁ (hE n) (hE (n + 1)) (hp n) (F ⋙ G) (κ := ε G ≫ G.map κ)
      (fun h => hκ ((cancel_epi (ε G)).1 (h.trans comp_zero.symm))) ?_
    have h₁ : G.map (κ ▷ _ ≫ μ F E₁ (E n) ≫ F.map (p n)) = 0 := by
      rw [← Iso.hom_inv_id_assoc (λ_ (F.obj (E n))) (κ ▷ _ ≫ _), G.map_comp, h, comp_zero]
    change (ε G ≫ G.map κ) ▷ _ ≫ (μ G (F.obj E₁) (F.obj (E n)) ≫ G.map (μ F E₁ (E n))) ≫
      G.map (F.map (p n)) = 0
    rw [comp_whiskerRight, Category.assoc, Category.assoc, μ_natural_left_assoc, ← G.map_comp,
      ← G.map_comp, h₁, comp_zero, comp_zero]

end MainEquivalence

end
