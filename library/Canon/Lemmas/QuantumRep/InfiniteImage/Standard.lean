/-
A diffeomorphism of the standard surface of genus at least two acting with infinite order on the
skeins modulo the radical, at every level at least five other than six.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeAction
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelBrackets
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckIdentity
import Canon.Lemmas.QuantumRep.InfiniteImage.StandardTen
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningOrientation
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistAlgebra
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistBlock
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistSupport

/-!
# A diffeomorphism of infinite order on the standard surface

Let `g ≥ 2` and let `A⁴` be a primitive root of unity of order `r ≥ 5`, `r ≠ 6`.  On the standard
surface of genus `g` the product of the Dehn twist about the curve separating the first two
holes from the others, and the Dehn twist about the meridian curve between the first two holes
or its inverse, has no positive power acting trivially on the skeins of the thickened surface
modulo the radical.

For `r ≠ 10` this is read off the two framed links `u`, the curve round the first two holes,
and `v`, the two curves round each of them: the two twists act on their classes by the matrices
of the full twist of two strands, and the brackets of `u` and `v` with the empty link and with a
curve outside the handlebody form an invertible matrix.  For `r = 10` a block of three links is
needed.

## Main results

* `QuantumRep.exists_actsWithInfiniteOrder_standard`: the diffeomorphism of infinite order.
-/

open scoped Manifold ContDiff
open Surface.StandardModel Skein Matrix Set

noncomputable section

namespace QuantumRep

variable {g : ℕ}

/-- **A diffeomorphism of infinite order on the standard surface.**  Let `g ≥ 2` and let `A⁴`
be a primitive root of unity of order `r ≥ 5`, `r ≠ 6`.  Some diffeomorphism of the standard
surface of genus `g` has no positive power acting trivially on the skeins of the thickened
surface modulo the radical at the parameter `A`. -/
theorem exists_actsWithInfiniteOrder_standard (hg : 2 ≤ g) {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6)
    {A : ℂˣ} (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) r) :
    ∃ f : Surface.diffeoGroup (Surface.standardOrientation g) (∅ : Set (Surface.standard g)),
      ActsWithInfiniteOrder (Surface.standardOrientation g) A f := by
  by_cases h10 : r = 10
  · subst h10
    exact exists_actsWithInfiniteOrder_standard_ten hg hA
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  set ε : ℝ := 1 / (3 * g) with hεdef
  have hε : 0 < ε := by positivity
  have hε' : ε ≤ 1 / (3 * g) := le_rfl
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
  have hpow := exists_mul_pow_ne_of_twistMatrices h5 h6 h10 hA
    (Ma := !![(A : ℂ) ^ 8, 0; (A : ℂ) ^ 6 - (A : ℂ) ^ 2, 1])
    (Mb := !![1, (A : ℂ) ^ 6 - (A : ℂ) ^ 2; 0, (A : ℂ) ^ 8]) (Or.inl rfl) (Or.inl rfl)
  have hpow' : (∀ m : ℕ, 0 < m →
        ((!![(A : ℂ) ^ 8, 0; (A : ℂ) ^ 6 - (A : ℂ) ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
        (!![1, (A : ℂ) ^ 6 - (A : ℂ) ^ 2; 0, (A : ℂ) ^ 8] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) ^ m ≠
          1) ∨
      ∀ m : ℕ, 0 < m →
        ((!![(A : ℂ) ^ 8, 0; (A : ℂ) ^ 6 - (A : ℂ) ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
        (!![1, (A : ℂ) ^ 6 - (A : ℂ) ^ 2; 0, (A : ℂ) ^ 8] : Matrix (Fin 2) (Fin 2) ℂ)) ^ m ≠
          1 := by
    rcases hpow with h | h
    · exact Or.inl fun m hm => by simpa using h m hm 1
    · exact Or.inr fun m hm => by simpa using h m hm 1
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
  exact exists_actsWithInfiniteOrder_of_twistMatrices hg hε hε'
    (contMDiff_standardThickening g δ) hinj ho hrange hj0 K hK N hN hMb hFa hFb
    ![∅, outerLink g ε] hL' hdet hpow'

end QuantumRep
