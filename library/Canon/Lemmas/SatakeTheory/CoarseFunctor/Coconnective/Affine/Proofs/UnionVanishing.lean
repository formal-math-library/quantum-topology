import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Exhaustion
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ExhaustionBound
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreDetect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.AffineVanishing
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals

/-!
# Maps to crystals in high degrees on increasing unions of affine schemes

Let a prestack over a smooth affine scheme with coordinates be the increasing union of closed parts
covered by affine schemes of finite type.  There are no maps from a crystal on it bounded at smooth
charts to the pullbacks of crystals in high degrees, and how high depends on the bound only.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_of_pieces`
-/

universe u

open CategoryTheory Limits Pretriangulated Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open LanglandsTheory.Kashiwara (CutOut)
open LanglandsStatement (ValueVanishes)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Maps out of the cone of a map of coproducts vanish if those out of the terms do. -/
theorem subsingleton_hom_of_sigma_triangle {D : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {ι : Type*} {V W : ι → D} [HasCoproduct V] [HasCoproduct W] {M G G' : D}
    {s : (∐ V) ⟶ ∐ W} {a : (∐ W) ⟶ M} {δ : M ⟶ (∐ V)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk s a δ ∈ distTriang D) (e : G'⟦(1 : ℤ)⟧ ≅ G)
    (h₀ : ∀ i, Subsingleton (W i ⟶ G)) (h₁ : ∀ i, Subsingleton (V i ⟶ G')) :
    Subsingleton (M ⟶ G) := by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT f (Sigma.hom_ext _ _ fun i => (h₀ i).elim _ _)
  change (∐ V)⟦(1 : ℤ)⟧ ⟶ G at g
  obtain ⟨g', hg'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (g ≫ e.inv)
  have h : g' = 0 := Sigma.hom_ext _ _ fun i => (h₁ i).elim _ _
  have hg₀ : g = 0 := by
    rw [← cancel_mono e.inv, ← hg', h, Functor.map_zero, zero_comp]
  rw [hg, hg₀]
  exact comp_zero

variable {k : Type u} [Field k] [CharZero k] {Z : ClassicalPrestack k}

/-- The homology of a pullback of a crystal is that at the image. -/
theorem valueVanishes_pullback_iff {E : ClassicalPrestack k}
    (Φ : E.toBasedCategory ⥤ᵇ Z.toBasedCategory) (F : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌)
    (z : (dgPoints E.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes E ((underlyingPullback (deRhamMap Φ)).app _ F) z n ↔
      ∀ a, ((valueTuple Z.deRham F ((dgPointsMap (deRhamMap Φ)).app _ z)).obj
        a).toDGModule.HomologyVanishes n := by
  unfold ValueVanishes
  rw [tupleOf_sectionValue, valueTuple_pullback]

/-- Crystals that vanish on a cover of a locus have no homology over the locus. -/
theorem homologyVanishes_of_isZero_hoPullback {E : ClassicalPrestack k}
    {Φ : E.toBasedCategory ⥤ᵇ Z.toBasedCategory} {S O : Set Z.obj}
    (hff : ∀ a b : E.obj, _root_.IsReduced (E.p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
    (hcut : CutOut Z S O) (hΦ : CoversLocus Φ S) {M : HoCrystals Z}
    (hM : IsZero ((hoPullback Φ).obj M)) (y : (dgPoints Z.deRham : SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ S) (n : ℤ) (a) :
    ((valueTuple Z.deRham M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  have := quasicategory_qcoh E.deRham
  have := quasicategory_qcoh (ClassicalPrestack.restrictPoints Z (Kashiwara.locusPoints S)
    Kashiwara.locusPoints_of_hom).deRham
  have := isEquivalence_hoFunctor_map (hΦ.isEquivalence_dmodPullback_toLocusPoints hff hcut)
  have h₀ : IsZero ((hoPullback (restrictPointsι Z (Kashiwara.locusPoints S)
      Kashiwara.locusPoints_of_hom)).obj M) := by
    rw [hΦ.hoPullback_eq_comp hcut] at hM
    exact IsZero.of_full_of_faithful_of_isZero (hoPullback (hcut.toLocusPoints Φ hΦ.mem)) _ hM
  have hred := Kashiwara.isReduced_obj_classicalPointAt y
  exact OneLabel.zeroOver_of_isZero_crystalPullback h₀ y
    ⟨⟨_, (hcut.locusPoints_iff hred).2 hy⟩, rfl⟩ n a

variable {S O : ℕ → Set Z.obj} {C : ℕ → CommAlgCat.{u} k} [hC : ∀ j, Algebra.FiniteType k (C j)]
  {Φ : ∀ j, (schemePrestack (specOver (C j))).toBasedCategory ⥤ᵇ Z.toBasedCategory}
  (hff : ∀ (j : ℕ) (a b : (schemePrestack (specOver (C j))).obj),
    _root_.IsReduced ((schemePrestack (specOver (C j))).p.obj b) →
      Function.Bijective ((Φ j).map : (a ⟶ b) → _))
  (hcut : ∀ j, CutOut Z (S j) (O j)) (hΦ : ∀ j, CoversLocus (Φ j) (S j))
  (hcover : ∀ a : Z.obj, _root_.IsReduced (Z.p.obj a) → ∃ j, a ∈ S j)

include hff hcut hΦ hcover

/-- Field points detect zero crystals on a union of affine schemes of finite type. -/
theorem isZero_of_forall_fieldBound_of_pieces (M : HoCrystals Z)
    (h : ∀ m, fieldBound Z.deRham m M) : IsZero M := by
  refine (isZero_iff_forall_homologyVanishes M).2 fun y n a => ?_
  obtain ⟨j, hj⟩ := hcover _ (Kashiwara.isReduced_obj_classicalPointAt y)
  have : LocallyOfFiniteType (specOver (C j)).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 (hC j))
  exact homologyVanishes_of_isZero_hoPullback (hff j) (hcut j) (hΦ j)
    (isZero_of_forall_fieldBound (X := specOver (C j)) _ fun m =>
      fieldBound_sheafPullback _ (h m)) y hj n a

/-- **Vanishing on increasing unions of affine schemes**: over a smooth affine scheme with
coordinates there are no maps from a crystal bounded at smooth charts to the pullback of one in high
degrees. -/
theorem subsingleton_hom_of_pieces [IsAlgClosed k] (hS : ∀ j, S j ⊆ S (j + 1))
    (hO : ∀ j, O (j + 1) ⊆ O j) {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {d : ℕ}
    (c : CoordinateSystem k R (Fin d))
    (q : Z.toBasedCategory ⥤ᵇ (schemePrestack (specOver R)).toBasedCategory)
    {K : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh (schemePrestack (specOver R)).deRham : SSet.{u + 1}) _⦋0⦌} {s b : ℤ}
    (hK : HasChartBound Z s K) (hN : ∀ n < b, ChartsVanish (X := specOver R) N n)
    (h : s + 2 < b) : Subsingleton (hoObj K ⟶ (hoPullback q).obj (hoObj N)) := by
  have hst := isStableCategory_qcoh Z.deRham
  have := hst.quasicategory
  let := hoPreadditive hst
  let := suspensionHasShift hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have := fun j => additive_shiftFunctor_hoFunctor hst j
  let ψ := suspensionShiftIso hst
  let := cofiberPretriangulated hst ψ
  have : HasCoproducts.{u} (SSet.hoFunctor.obj (QCoh Z.deRham : SSet.{u + 1})) :=
    hasCoproducts_hoFunctor_qcoh Z.deRham
  obtain ⟨M, t, a, ha, hiso, hzero, hval⟩ := CutOut.exists_exhaustion (𝟙 Z.deRham) hcut hS hO
    (hoObj K) fun A p _ _ => by
      obtain ⟨j, hj⟩ := hcover _ (Kashiwara.isReduced_obj_classicalPointAt p)
      exact ⟨j, hj⟩
  obtain ⟨δ, hT⟩ := exists_triangle_exhaustion ψ (fun _ => Iff.rfl) a ha
    (isZero_of_forall_fieldBound_of_pieces hff hcut hΦ hcover) hiso
  have hb (j : ℕ) : HasChartBound (schemePrestack (specOver (C j))) s
      ((hoPullback (Φ j)).obj (M j)).as.as := fun e z hz n hn => by
    have hz' : ClassicalPrestack.classicalPointAt ((dgPointsMap (deRhamMap (Φ j))).app _ z) ∈
        S j := by
      rw [classicalPointAt_dgPointsMap]
      exact (hΦ j).mem _ (Kashiwara.isReduced_obj_classicalPointAt z)
    exact (valueVanishes_pullback_iff (Φ j) (M j).as.as z n).2 ((hval j _ hz' n).2
      ((valueVanishes_pullback_iff (Φ j) K z n).1
        (hK.pullback (Φ j) (fun _ _ hb hi => nonempty_iso_of_obj hb hi (hff j)) e z hz n hn)))
  have key (j : ℕ) {N : (QCoh (schemePrestack (specOver R)).deRham : SSet.{u + 1}) _⦋0⦌} {b : ℤ}
      (hN : ∀ n < b, ChartsVanish (X := specOver R) N n) (h : s + 1 < b) :
      Subsingleton (M j ⟶ (hoPullback q).obj (hoObj N)) := by
    obtain ⟨f, hf⟩ := exists_eq_schemeMap ((Φ j).comp q)
    have h₁ := subsingleton_hom_pullback c f (hb j) hN h
    rw [← hf, ← hoPullback_comp] at h₁
    exact ⟨fun u v => ((hΦ j).bijective_hoPullback_map (hff j) (hcut j)
      (Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
        hzero j y hy n)).1 (h₁.elim _ _)⟩
  obtain ⟨N', hN'⟩ := exists_isSuspension_to (isStableCategory_qcoh _) N
  obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension ψ
    (isSuspension_underlyingPullback (deRhamMap q) hN')
  exact subsingleton_hom_of_sigma_triangle hT e (fun j => key j.down hN (by lia))
    fun j => key j.down (b := b - 1) (fun n hn => by
      have := (chartsVanish_iff_of_isSuspension hN' (n + 1)).1 (hN _ (by lia))
      rwa [add_sub_cancel_right] at this) (by lia)

end SatakeTheory.CoarseFunctor

end
