/-
A product of two opposite Dehn twists of the standard surface acts with infinite order on the
skeins modulo the radical at every level above ten.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.Standard

/-!
# One mapping class of infinite order at all large levels

On the standard surface of genus `g ≥ 2` let `a` be the Dehn twist about the curve that separates
the first two holes from the others, and `b` the Dehn twist about the meridian curve between the
first two holes.  Their difference `a b⁻¹` does not depend on a level, and it has no positive power
acting trivially on the skeins of the thickened surface modulo the radical whenever `A⁴` is a
primitive root of unity of an order above ten.

## Main result

* `QuantumRep.actsWithInfiniteOrder_twistPair`: the class acting with infinite order.
-/

open scoped Manifold ContDiff
open Surface.StandardModel Skein Matrix Set

noncomputable section

namespace QuantumRep

variable {g : ℕ} {ε : ℝ}

/-- On a neighbourhood of the standard handlebody the neck twist after the inverse bridge twist
restricts to the product of the two Dehn twists of the standard surface. -/
theorem twistPair_apply (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) (p : Surface.standard g)
    (q : handleNbhd hg ε) (hq : (q : EuclideanSpace ℝ (Fin 3)) = p) :
    (neckTwist hg hε ((bridgeTwist hg hε hε').symm q) : EuclideanSpace ℝ (Fin 3)) =
      ((neckDehnTwist hg hε * (bridgeDehnTwist hg hε hε')⁻¹ :
        Surface.diffeoGroup (Surface.standardOrientation g) (∅ : Set (Surface.standard g))) :
          Surface.standard g ≃ₜ Surface.standard g) p := by
  set p' : Surface.standard g := (bridgeDehnTwist hg hε hε').1.symm p
  have hmem : (p' : EuclideanSpace ℝ (Fin 3)) ∈ handleSet g ε :=
    standard_subset_handleSet hg hε p'.2
  have h1 := bridgeTwist_eq_bridgeDehnTwist hg hε hε' p' ⟨p', hmem⟩ rfl
  have h2 : bridgeTwist hg hε hε' ⟨p', hmem⟩ = q :=
    Subtype.ext (by rw [h1, hq, (bridgeDehnTwist hg hε hε').1.apply_symm_apply])
  rw [← h2, Diffeomorph.symm_apply_apply]
  exact neckTwist_eq_neckDehnTwist hg hε p' ⟨p', hmem⟩ rfl

/-- **One class for all large levels.**  On the standard surface of genus `g ≥ 2` the Dehn twist
about the neck curve times the inverse Dehn twist about the bridge curve has no positive power
acting trivially on the skeins modulo the radical, at every parameter `A` for which `A⁴` is a
primitive root of unity of order `r > 10`. -/
theorem actsWithInfiniteOrder_twistPair (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) {r : ℕ}
    (hr : 10 < r) {A : ℂˣ} (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) r) :
    ActsWithInfiniteOrder (Surface.standardOrientation g) A
      (neckDehnTwist hg hε * (bridgeDehnTwist hg hε hε')⁻¹) := by
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  set U := handleNbhd hg ε with hUdef
  set oU := (Manifold.Orientation.euclidean 3).restrictOpens U with hoU
  -- the thickening and the two links
  obtain ⟨δ, -, hinj, ho, hrange⟩ := exists_standardThickening_preserves g
    (isOpen_handleSet hg ε) (standard_subset_handleSet hg hε)
  have hj0 := standardThickening_apply_zero g δ
  obtain ⟨K, N, hK, hN, hN0, hN1⟩ :=
    exists_model_links hg (U := U) (standard_subset_handleSet hg hε) hj0
  -- the two twists on the classes of the links
  have hu : IsUnit ((A : ℂ) ^ 4 - 1) := (sub_ne_zero.2 (hA.ne_one (by omega))).isUnit
  have hu' : IsUnit ((A : ℂ) ^ 4 + 1) := by
    refine Ne.isUnit fun h => ?_
    have h2 : ((A : ℂ) ^ 4) ^ 2 = 1 := by
      rw [eq_neg_of_add_eq_zero_left h]
      norm_num
    have := Nat.le_of_dvd (by norm_num) ((hA.pow_eq_one_iff_dvd 2).1 h2)
    omega
  have hFa : ∀ i, SkeinModule.map oU oU ℂ A (neckTwist hg hε) (SkeinModule.mk oU ℂ A (N i)) =
      ∑ k, (!![(A : ℂ) ^ 8, 0; (A : ℂ) ^ 6 - (A : ℂ) ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) k i •
        SkeinModule.mk oU ℂ A (N k) := by
    intro i
    fin_cases i
    · simpa [Fin.sum_univ_two] using map_neckTwist_mk_neckAnnulus hg hε A hu hu' hN0 hN1
    · simpa [Fin.sum_univ_two] using map_neckTwist_mk_holeAnnuli hg hε A hN1
  have hFb : ∀ i, SkeinModule.map oU oU ℂ A (bridgeTwist hg hε hε')
      (SkeinModule.mk oU ℂ A (N i)) =
      ∑ k, (!![1, (A : ℂ) ^ 6 - (A : ℂ) ^ 2; 0, (A : ℂ) ^ 8] : Matrix (Fin 2) (Fin 2) ℂ) k i •
        SkeinModule.mk oU ℂ A (N k) := by
    intro i
    fin_cases i
    · simpa [Fin.sum_univ_two] using map_bridgeTwist_mk_neckAnnulus hg hε hε' A hN0
    · have h := map_bridgeTwist_mk_holeAnnuli hg hε hε' A hu hu' hN0 hN1
      rw [add_comm] at h
      simpa [Fin.sum_univ_two] using h
  have hMb : IsUnit (!![1, (A : ℂ) ^ 6 - (A : ℂ) ^ 2; 0, (A : ℂ) ^ 8] :
      Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    simp
  -- no power of the product is the identity
  have hinv : (!![1, (A : ℂ) ^ 6 - (A : ℂ) ^ 2; 0, (A : ℂ) ^ 8] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![1, (A : ℂ)⁻¹ ^ 6 - (A : ℂ)⁻¹ ^ 2; 0, (A : ℂ)⁻¹ ^ 8] :=
    Matrix.inv_eq_right_inv (bridgeMatrix_mul_inv hA0)
  have hpow : ∀ m : ℕ, 0 < m →
      ((!![(A : ℂ) ^ 8, 0; (A : ℂ) ^ 6 - (A : ℂ) ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
        (!![1, (A : ℂ) ^ 6 - (A : ℂ) ^ 2; 0, (A : ℂ) ^ 8] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) ^ m ≠
          1 := fun m hm => by
    rw [hinv]
    simpa using neckMatrix_mul_bridgeMatrix_inv_pow_ne (by omega) (by omega) (by omega) hA hm 1
  -- the links outside the neighbourhood and the matrix of brackets
  have hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3)))
      (outerLink g ε : Set (EuclideanSpace ℝ (Fin 3))) :=
    disjoint_handleSet_outerLink hg hε hε'
  have hL' : ∀ k, Disjoint (U : Set (EuclideanSpace ℝ (Fin 3)))
      ((![∅, outerLink g ε] : Fin 2 → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) k :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    intro k
    fin_cases k
    · simp [FramedLink.coe_empty]
    · exact hdisj
  have hv : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_subtype_val
  have hvinj : Function.Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective
  have hvo : oU.Preserves (Manifold.Orientation.euclidean 3)
      (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    (Manifold.Orientation.euclidean 3).restrictOpens_preserves U
  have hrv : range (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) = (U : Set _) :=
    Subtype.range_coe
  have hbr : ∀ (k i : Fin 2), SkeinModule.bracket A
      (SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val
        ((![∅, outerLink g ε] : Fin 2 → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) k)
        (SkeinModule.mk oU ℂ A (N i))) =
      (!![-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2, (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2;
        (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2,
        (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 2] :
        Matrix (Fin 2) (Fin 2) ℂ) k i := by
    intro k i
    have hd := hL' k
    rw [← hrv] at hd
    rw [SkeinModule.unionRight_mk hv hvinj hvo hd, SkeinModule.bracket_mk]
    have hset := FramedLink.coe_map_union hv hvinj hvo (N i) hd
    fin_cases k <;> fin_cases i
    · refine (bracket_neckAnnulus hg A ?_).trans (by simp)
      rw [hset]
      simpa [FramedLink.coe_empty] using hN0
    · refine (bracket_holeAnnuli hg A ?_).trans (by simp)
      rw [hset]
      simpa [FramedLink.coe_empty] using hN1
    · refine (bracket_neckAnnulus_union_outerLink hg hε hε' A ?_).trans (by simp)
      rw [hset]
      simp [hN0]
    · refine (bracket_holeAnnuli_union_outerLink hg hε hε' A ?_).trans (by simp)
      rw [hset]
      simp [hN1]
  have hdet : (Matrix.of fun k i => SkeinModule.bracket A
      (SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val
        ((![∅, outerLink g ε] : Fin 2 → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) k)
        (SkeinModule.mk oU ℂ A (N i)))).det ≠ 0 := by
    have hmat : (Matrix.of fun k i => SkeinModule.bracket A
        (SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val
          ((![∅, outerLink g ε] : Fin 2 → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) k)
          (SkeinModule.mk oU ℂ A (N i)))) =
        (!![-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2, (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2;
          (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2,
          (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 2] :
          Matrix (Fin 2) (Fin 2) ℂ) := by
      ext k i
      exact hbr k i
    rw [hmat]
    refine det_gram_ne_zero hA0 ?_ ?_ ?_
    · exact hA.ne_one (by omega)
    · intro h
      have h2 : ((A : ℂ) ^ 4) ^ 2 = 1 := by rw [h]; norm_num
      have := Nat.le_of_dvd (by norm_num) ((hA.pow_eq_one_iff_dvd 2).1 h2)
      omega
    · intro h
      have h3 : ((A : ℂ) ^ 4) ^ 3 = 1 := by rw [← pow_mul]; exact h
      have := Nat.le_of_dvd (by norm_num) ((hA.pow_eq_one_iff_dvd 3).1 h3)
      omega
  refine actsWithInfiniteOrder_of_block (contMDiff_standardThickening g δ) hinj ho U hrange
    ((bridgeTwist hg hε hε').symm.trans (neckTwist hg hε))
    ((preserves_bridgeTwist hg hε hε').diffeomorph_symm.diffeomorph_trans
      (preserves_neckTwist hg hε)) _ (fun p q hq => ?_) K hK N hN _ (fun i => ?_)
    ![∅, outerLink g ε] hL' hdet hpow
  · rw [hj0] at hq ⊢
    exact twistPair_apply hg hε hε' p q hq
  · rw [Diffeomorph.coe_trans, SkeinModule.map_comp (neckTwist hg hε).contMDiff
      (neckTwist hg hε).injective (preserves_neckTwist hg hε)
      (bridgeTwist hg hε hε').symm.contMDiff (bridgeTwist hg hε hε').symm.injective
      (preserves_bridgeTwist hg hε hε').diffeomorph_symm, LinearMap.comp_apply]
    refine comp_apply_eq_sum_mul_smul hFa (fun l => ?_) i
    exact apply_eq_sum_inv_smul_of_comp_eq_id hMb
      (SkeinModule.map_comp_map_of_leftInverse (bridgeTwist hg hε hε').symm.contMDiff
        (bridgeTwist hg hε hε').symm.injective
        (preserves_bridgeTwist hg hε hε').diffeomorph_symm
        (bridgeTwist hg hε hε').contMDiff (bridgeTwist hg hε hε').injective
        (preserves_bridgeTwist hg hε hε') (bridgeTwist hg hε hε').symm_apply_apply) hFb l

end QuantumRep
