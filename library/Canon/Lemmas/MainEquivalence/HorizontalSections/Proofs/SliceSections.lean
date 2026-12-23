import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.AlgebraBaseChange
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RanMaps
import Canon.Lemmas.MainEquivalence.HorizontalSections.RestrictedCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections

/-!
# Sections on a slice of the product with the Ran space

Let `X` be a connected smooth proper curve over an algebraically closed field, and `F ⟶ p^* B` the
universal arrow of a connective sheaf `F` on `L × Ran X` to the pullbacks of sheaves on `L`.  On a
slice over a point of `X` it is onto on sections over affine prestacks: the cokernel would be seen
by a sheaf in degree zero, but maps from `F` to the pullback of such a sheaf are determined on the
slice.

## Main results

* `MainEquivalence.exists_comp_eq_of_forall_heart`: lifting arrows from projective objects.
* `MainEquivalence.exists_comp_map_ranSlice_eq`: sections of sheaves over an affine prestack.
* `MainEquivalence.exists_vector_ranSlice`: sections over a map from an affine prestack, in monoidal
  homotopy categories.
-/

universe u

open CategoryTheory Category Limits Pretriangulated Triangulated AlgebraicGeometry Opposite
open Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open LanglandsSpectral
open SatakeTheory SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne MonoidalCategory

noncomputable section

namespace MainEquivalence

/-- Maps from the value of a section of a functor come from maps before it. -/
theorem exists_map_comp_eq_zero {C D : Type*} [Category* C] [HasZeroMorphisms C] [Category* D]
    [HasZeroMorphisms D] {p : C ⥤ D} {s : D ⥤ C} [s.PreservesZeroMorphisms] (h : p ⋙ s = 𝟭 C)
    {F : D} {B V : C} {η : F ⟶ p.obj B} {α : s.obj (p.obj B) ⟶ V} (hα : s.map η ≫ α = 0) :
    ∃ α' : B ⟶ V, s.map (η ≫ p.map α') = s.map 0 ∧ (α' = 0 → α = 0) := by
  have e := CategoryTheory.Functor.congr_obj h B
  refine ⟨eqToHom e.symm ≫ α, ?_, fun h' => ?_⟩
  · have := CategoryTheory.Functor.congr_hom h (eqToHom e.symm ≫ α)
    dsimp only [Functor.comp_map, Functor.id_map] at this
    rw [s.map_comp, this, assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp, ← assoc, hα,
      zero_comp, s.map_zero]
  · rw [← cancel_epi (eqToHom e.symm), h', comp_zero]

section Lifting

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Arrows from a projective object lift along an arrow between objects in degrees at most zero
which is an epimorphism for maps to objects in degree zero. -/
theorem exists_comp_eq_of_forall_heart (t : TStructure C) {O G B : C}
    (hO : ∀ Z, t.IsLE Z (-1) → ∀ f : O ⟶ Z, f = 0) [hG : t.IsLE G 0] [hB : t.IsLE B 0] {φ : G ⟶ B}
    (h : ∀ V, t.IsLE V 0 → t.IsGE V 0 → ∀ α : B ⟶ V, φ ≫ α = 0 → α = 0) (b : O ⟶ B) :
    ∃ a : O ⟶ G, a ≫ φ = b := by
  obtain ⟨D, i, δ, hT⟩ := distinguished_cocone_triangle φ
  have hG' : t.IsLE (G⟦(1 : ℤ)⟧) 0 :=
    have := t.isLE_shift G 0 1 (-1)
    t.isLE_of_le _ (-1) 0
  have hD : t.IsLE D 0 := t.isLE₂ _ (rot_of_distTriang _ hT) 0 hB hG'
  obtain ⟨D', V, hD', hV, j, π, δ', hT'⟩ := t.exists_triangle D (-1) 0 (by simp)
  have hD'' : t.IsLE D' (-1) := ⟨hD'⟩
  have hD₁ : t.IsLE (D'⟦(1 : ℤ)⟧) 0 :=
    have := t.isLE_shift D' (-1) 1 (-2)
    t.isLE_of_le _ (-2) 0
  have hV' : t.IsLE V 0 := t.isLE₂ _ (rot_of_distTriang _ hT') 0 hD hD₁
  have h₀ : φ ≫ i = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hα : i ≫ π = 0 := h V hV' ⟨hV⟩ _ (by rw [← assoc, h₀, zero_comp])
  obtain ⟨c, hc⟩ : ∃ c : O ⟶ D', b ≫ i = c ≫ j :=
    Triangle.coyoneda_exact₂ _ hT' (b ≫ i) ((assoc _ _ _).trans (by
      change b ≫ i ≫ π = 0
      rw [hα, comp_zero]))
  obtain ⟨a, ha⟩ : ∃ a : O ⟶ G, b = a ≫ φ := Triangle.coyoneda_exact₂ _ hT b (by
    change b ≫ i = 0
    rw [hc, hO D' hD'' c, zero_comp])
  exact ⟨a, ha.symm⟩

end Lifting

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback along a section undoes pullback. -/
theorem hoPull_comp_eq_id {S T : Prestack k} {f : S ⟶ T} {g : T ⟶ S} (w : f ≫ g = 𝟙 S) :
    hoPull g ⋙ hoPull f = 𝟭 _ :=
  (hoPull_comp w).trans (sheafPullback_id S)

section

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Sections as vectors are compatible with maps of sheaves. -/
theorem sectionVector_comp_map {T B : Prestack k} (m : T ⟶ B)
    {K K' : StableHomotopy (isStableCategory_qcoh B)} {O O' : ColoursQCoh hm B}
    {i : (toColours hm B).obj K ≅ O} {i' : (toColours hm B).obj K' ≅ O'} {φ : K ⟶ K'} {ψ : O ⟶ O'}
    (h : (toColours hm B).map φ ≫ i'.hom = i.hom ≫ ψ) (u : unitObject T ⟶ (hoPull m).obj K) :
    sectionVector hm i' m (u ≫ (hoPull m).map φ) =
      sectionVector hm i m u ≫ (pullbackColourMap hm m).map ψ := by
  have h₁ := (toColoursPull hm m).hom.naturality φ
  dsimp only [Functor.comp_map] at h₁
  rw [sectionVector_apply, sectionVector_apply]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, ← Functor.map_comp, h, Functor.map_comp]

end

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {S : Prestack k}

/-- Base change of universal arrows from sheaves on products with the Ran space. -/
theorem isUniversalArrowTo_ranChange [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {L : Prestack k} (s : S ⟶ L)
    {F : ColoursQCoh hm (prod L (ranSpace X))} {B : ColoursQCoh hm L}
    {η : F ⟶ (pullbackColourMap hm (prod.fst L (ranSpace X))).obj B}
    (hη : (pullbackColourMap hm (prod.fst L (ranSpace X))).IsUniversalArrowTo η)
    {m : prod S (ranSpace X) ⟶ L} (w₁ : ranChange X s ≫ prod.fst L (ranSpace X) = m)
    (w₂ : prod.fst S (ranSpace X) ≫ s = m) :
    (pullbackColourMap hm (prod.fst S (ranSpace X))).IsUniversalArrowTo
      ((pullbackColourMap hm (ranChange X s)).map η ≫
        ((colourPullbacks hm).comp w₁).hom.app B ≫ ((colourPullbacks hm).comp w₂).inv.app B) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨e, he, he'⟩ := exists_colourPullback_square (ranChange_fst X s)
  have h := isUniversalArrowTo_colourPullback_push (ranChange_fst X s) (fun ζ hζ =>
    ((isUniversallyLeftAdjointable_prodFst_ranSpace X L).isLeftAdjointableAt_field
      (𝟙 L)).isKeptUniversal_of_isPullback (MorphismProperty.pullback_fst
        (P := leftHornInclusions.rlp) L.proj (ranSpace X).proj (ranSpace X).property)
        (isPullback_prodMap s (ranSpace X)).flip (ranChange_fst X s) hζ) hη he'
  obtain ⟨e₁, h₁⟩ := isStrict_colourPullbacks hm w₁ B
  obtain ⟨e₂, h₂⟩ := exists_inv_app_eq (isStrict_colourPullbacks hm w₂ B)
  have key : ((colourPullbacks hm).comp w₁).hom.app B ≫ ((colourPullbacks hm).comp w₂).inv.app B =
      e.hom.app B := by
    rw [h₁, h₂]
    exact (eqToHom_trans e₁ e₂).trans (he' B).symm
  exact (congrArg (fun x => Functor.IsUniversalArrowTo
    (pullbackColourMap hm (prod.fst S (ranSpace X)))
      ((pullbackColourMap hm (ranChange X s)).map η ≫ x)) key).mpr h

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- **Sections lift to a slice**: over an affine prestack, the value at a point of the curve of the
universal arrow of a connective sheaf is onto on sections. -/
theorem exists_comp_map_ranSlice_eq {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {F : StableHomotopy (isStableCategory_qcoh (prod S (ranSpace X)))}
    (hF : connectiveHo _ F)
    {B : StableHomotopy (isStableCategory_qcoh S)}
    {η : F ⟶ (hoPull (prod.fst S (ranSpace X))).obj B}
    (hη : (hoPull (prod.fst S (ranSpace X))).IsUniversalArrowTo η)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})
    (b : unitObject S ⟶ (hoPull (ranSlice S z)).obj ((hoPull (prod.fst S (ranSpace X))).obj B)) :
    ∃ a, a ≫ (hoPull (ranSlice S z)).map η = b := by
  obtain ⟨t, ht⟩ := exists_tStructure_of_isStronglyInitial hw
  obtain ⟨-, h₀, -⟩ := unitObject_projective hw fun n M => (ht n M).1
  have hB : connectiveHo S B :=
    connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace X S ⟨w, hw⟩ F B η hF hη
  have hle {M : StableHomotopy (isStableCategory_qcoh S)} (hM : connectiveHo S M) : t.IsLE M 0 :=
    ⟨(ht 0 M).1.2 fun a m hm => hM w a m (by simpa using hm)⟩
  have h₁ : t.IsLE ((hoPull (ranSlice S z)).obj ((hoPull (prod.fst S (ranSpace X))).obj B)) 0 :=
    hle (connectiveHo_pullback (ranSlice S z) (connectiveHo_pullback (prod.fst S _) hB))
  have h₂ : t.IsLE ((hoPull (ranSlice S z)).obj F) 0 :=
    hle (connectiveHo_pullback (ranSlice S z) hF)
  refine exists_comp_eq_of_forall_heart t h₀ (fun V hV hV' α hα => ?_) b
  obtain ⟨α', h, hα'⟩ := exists_map_comp_eq_zero
    (hoPull_comp_eq_id (prod.lift_fst (𝟙 S) (toPoint S ≫ z ≫ tupleRange X PUnit))) hα
  refine hα' ((hη V).1 ((eq_of_ranSlice X hw (fun a n hn => ?_) hF z h).trans ?_))
  · obtain hn | hn := hn.lt_or_gt
    · exact (ht 0 V).1.1 hV.le a n (by lia)
    · exact (ht 0 V).2.1 hV'.ge a n (by lia)
  · exact comp_zero.symm.trans (congrArg (η ≫ ·) ((hoPull _).map_zero _ _).symm)

attribute [local instance] preadditiveColours in
/-- **Sections lift to a slice**, in monoidal homotopy categories. -/
theorem exists_comp_map_ranSlice_colours [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {M : StableHomotopy (isStableCategory_qcoh (prod S (ranSpace X)))}
    (hM : connectiveHo _ M) {F : ColoursQCoh hm (prod S (ranSpace X))}
    (i : (toColours hm _).obj M ≅ F) {B : ColoursQCoh hm S}
    {η : F ⟶ (pullbackColourMap hm (prod.fst S (ranSpace X))).obj B}
    (hη : (pullbackColourMap hm (prod.fst S (ranSpace X))).IsUniversalArrowTo η)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})
    (b : 𝟙_ _ ⟶ (pullbackColourMap hm (ranSlice S z)).obj
      ((pullbackColourMap hm (prod.fst S (ranSpace X))).obj B)) :
    ∃ a, a ≫ (pullbackColourMap hm (ranSlice S z)).map η = b := by
  let p := prod.fst S (ranSpace X)
  let N := (toColours hm S).objPreimage B
  let j : (toColours hm S).obj N ≅ B := (toColours hm S).objObjPreimageIso B
  let i' : (toColours hm _).obj ((hoPull p).obj N) ≅ (pullbackColourMap hm p).obj B :=
    (toColoursPull hm p).app N ≪≫ (pullbackColourMap hm p).mapIso j
  obtain ⟨η₀, hη₀⟩ := (toColours hm _).map_surjective (i.hom ≫ η ≫ i'.inv)
  have h₀ : (toColours hm _).map η₀ ≫ i'.hom = i.hom ≫ η := by
    rw [hη₀, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hu : (hoPull p).IsUniversalArrowTo η₀ := by
    refine (Functor.IsUniversalArrowTo.map_equivalence_iff (toColoursPull hm p) η₀).1 ?_
    refine (Functor.IsUniversalArrowTo.postcomp_iff j.hom _).1 ?_
    have : ((toColours hm _).map η₀ ≫ (toColoursPull hm p).hom.app N) ≫
        (pullbackColourMap hm p).map j.hom = i.hom ≫ η := by
      rw [← h₀, Category.assoc]
      rfl
    rw [this]
    exact (Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 hη
  obtain ⟨a, ha⟩ := exists_comp_map_ranSlice_eq hw hM hu z
    ((sectionVector hm i' (ranSlice S z)).symm b)
  exact ⟨sectionVector hm i (ranSlice S z) a, by
    rw [← sectionVector_comp_map hm (ranSlice S z) h₀, ha, AddEquiv.apply_symm_apply]⟩

/-- **Vectors lift to a slice** over any map from an affine prestack. -/
theorem exists_vector_ranSlice [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {L : Prestack k} (s : S ⟶ L)
    {M : StableHomotopy (isStableCategory_qcoh (prod L (ranSpace X)))} (hM : connectiveHo _ M)
    {F : ColoursQCoh hm (prod L (ranSpace X))} (i : (toColours hm _).obj M ≅ F)
    {B : ColoursQCoh hm L} {η : F ⟶ (pullbackColourMap hm (prod.fst L (ranSpace X))).obj B}
    (hη : (pullbackColourMap hm (prod.fst L (ranSpace X))).IsUniversalArrowTo η)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) {σ : S ⟶ prod L (ranSpace X)}
    (hσ : ranSlice S z ≫ ranChange X s = σ) (hσ' : σ ≫ prod.fst L (ranSpace X) = s)
    (b : 𝟙_ (ColoursQCoh hm S) ⟶ (pullbackColourMap hm s).obj B) :
    ∃ a : 𝟙_ (ColoursQCoh hm S) ⟶ (pullbackColourMap hm σ).obj F,
      a ≫ (pullbackColourMap hm σ).map η ≫ ((colourPullbacks hm).comp hσ').hom.app B = b := by
  obtain ⟨m, w₂⟩ : ∃ m, prod.fst S (ranSpace X) ≫ s = m := ⟨_, rfl⟩
  have w₃ : ranSlice S z ≫ m = s := by
    rw [← w₂, ← Category.assoc, Prestack.prod.lift_fst, Category.id_comp]
  have w₁ : ranChange X s ≫ prod.fst L (ranSpace X) = m := (ranChange_fst X s).trans w₂
  have hu := isUniversalArrowTo_ranChange hm s hη w₁ w₂
  obtain ⟨a, ha⟩ := exists_comp_map_ranSlice_colours hm hw
    (M := (hoPull (ranChange X s)).obj M) (connectiveHo_pullback (ranChange X s) hM)
    ((toColoursPull hm (ranChange X s)).app M ≪≫ (pullbackColourMap hm (ranChange X s)).mapIso i)
    hu z (b ≫ ((colourPullbacks hm).comp w₃).inv.app B ≫
      (pullbackColourMap hm (ranSlice S z)).map (((colourPullbacks hm).comp w₂).inv.app B))
  exact ⟨_, comp_map_comp_of_baseChange (colourPullbacks hm) w₁ w₂ hσ hσ' w₃ ha⟩

end MainEquivalence
