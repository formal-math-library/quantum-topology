import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.PartTriangle

/-!
# Maps of crystals that vanish off a closed locus

Let `S` be cut out in a prestack, with the complementary locus `O`.  A map of crystals that vanishes
over `O` goes through a crystal whose maps are seen on `S`, with the same values there.

## Main results

* `SatakeTheory.MainEquivalence.exists_factor_of_map_eq_zero`
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut locusPoints locusPoints_of_hom)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X E : ClassicalPrestack k} {S O : Set X.obj}
  (h : CutOut X S O) {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory} (hΦ : CoversLocus Φ S)
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))

include h hΦ hff

/-- **Maps of crystals that vanish off a cut-out locus** come from the locus. -/
theorem exists_factor_of_map_eq_zero {F C : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {f : F ⟶ C} (hf : (StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback
      (deRhamMap (restrictPointsι X (locusPoints O) locusPoints_of_hom)))).map f = 0) :
    ∃ (N : StableHomotopy (isStableCategory_qcoh X.deRham)) (τ : F ⟶ N) (t : N ⟶ C), τ ≫ t = f ∧
      (∀ B : HoCrystals X, Function.Bijective ((hoPullback Φ).map : (N ⟶ B) → _)) ∧
        IsIso ((hoPullback Φ).map t) := by
  obtain ⟨N, K, t, g, d, hT, hN, hK⟩ := exists_partTriangle h C
  let ι := restrictPointsι X (locusPoints O) locusPoints_of_hom
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (restrictPoints X (locusPoints O) locusPoints_of_hom).deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap ι))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh E.deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap Φ))
  let j := StableHomotopy.map (isStableCategory_qcoh X.deRham) (isStableCategory_qcoh
    (restrictPoints X (locusPoints O) locusPoints_of_hom).deRham) (underlyingPullback (deRhamMap ι))
  obtain ⟨τ, hτ⟩ := Triangle.coyoneda_exact₂ _ hT f ((bijective_restrictOpen h hK).1 (show
    j.map (f ≫ g) = j.map 0 by rw [j.map_comp, hf, zero_comp, j.map_zero]))
  refine ⟨N, τ, t, hτ.symm, fun B => hΦ.bijective_hoPullback_map hff h
    (OneLabel.mem_zeroCrystals_iff.2 hN), (Triangle.isZero₃_iff_isIso₁ _ ((StableHomotopy.map _
      (isStableCategory_qcoh E.deRham) (underlyingPullback (deRhamMap Φ))).map_distinguished
        _ hT)).1 ?_⟩
  refine (isZero_iff_zeroOver_univ (X := E)).2 ((zeroOver_pullback_iff (G := Φ) (O := Set.univ)
    (N := K)).2 fun y ⟨_, z, hz⟩ => hK y ?_)
  have hy := Kashiwara.isReduced_obj_classicalPointAt y
  rw [← hz] at hy ⊢
  exact hΦ.mem z (Φ.w_obj z ▸ hy)

end SatakeTheory.MainEquivalence
