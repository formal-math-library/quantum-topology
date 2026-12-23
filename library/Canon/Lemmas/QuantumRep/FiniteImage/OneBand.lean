import Canon.Lemmas.Skein.CableParity
import Canon.Lemmas.Skein.CableClass
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.Kauffman.Code

/-!
# Threading `T_N² - 4` along one band of `ℝ³`

Let `A` be a complex number such that `A⁴` is a primitive `N`-th root of unity.  Threading the
polynomial `T_N² - 4` along a framed knot of `ℝ³` gives zero in the Kauffman bracket skein
module at `A`.

Indeed threading `T_N²` along a band is threading `T_N` along two parallel copies of the band,
which is the image of the class of the two parallel copies under the Chebyshev-Frobenius map
from the skein module at `ε = A ^ N²`.  Since `ε⁴ = 1`, the class at `ε` of a framed link of
`ℝ³` with `c` components and total self-linking number `σ` is `δ ^ c * κ ^ σ` times the class
of the empty link, with `δ² = 4` and `κ⁴ = 1`; two parallel copies of a framed knot have `c = 2`
and `σ ≡ 0` modulo `4`.

## Main results

* `Skein.outerThirds`, `Skein.isBandFamily_outerThirds`: the two outer thirds of a band.
* `Skein.mk_cable_outerThirds`: parallel copies inside the two thirds are parallel copies of
  the band.
* `Skein.thread_outerThirds`: threading `p` along the two thirds of a band is threading `p²`
  along the band.
* `Skein.KauffmanSphere.thread_chebyshev_sq_sub_four_knot`: threading `T_N² - 4` along one
  band of `ℝ³` gives zero.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

/-! ### Sums over multi-degrees that depend on the total degree only -/

section ThreadSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- If `g` depends on the multi-degree only through the total degree, the sum `threadSum P g`
is the sum over the coefficients of the product of the polynomials. -/
theorem threadSum_comp_sum (P : ι → R[X]) (g : ℕ → M) :
    threadSum P (fun k => g (∑ i, k i)) = (∏ i, P i).sum fun j c => c • g j := by
  let G : R[X] →ₗ[R] M := Polynomial.lsum fun j => LinearMap.toSpanSingleton R M (g j)
  have hG : ∀ q : R[X], G q = q.sum fun j c => c • g j := fun q => rfl
  have hX : ∀ j : ℕ, G (X ^ j) = g j := fun j => by
    rw [hG, X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (zero_smul R _), one_smul]
  have h1 : (fun k : ι → ℕ => g (∑ i, k i)) = fun k => G (∏ i, (X : R[X]) ^ k i) := by
    funext k
    rw [Finset.prod_pow_eq_pow_sum, hX]
  rw [h1, ← map_threadSum, threadSum_prod_pow, hG]
  simp only [aeval_X_left_apply]

end ThreadSum

/-! ### The two outer thirds of a band -/

section OuterThirds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The two outer thirds of the band `a`, as a family of two bands: the sub-bands of `a` over
the intervals `[-1, -1/3]` and `[1/3, 1]` of widths, which are the two parallel copies of `a`
in `Skein.cable`. -/
def outerThirds (a : ℝ × ℝ → M) (i : Fin 2) (p : ℝ × ℝ) : M :=
  a (widthAffine (if i = 0 then -2 / 3 else 2 / 3) (1 / 3) p)

omit [TopologicalSpace M] in
/-- The first of the two outer thirds is the sub-band over `[-1, -1/3]`. -/
theorem outerThirds_zero (a : ℝ × ℝ → M) (s t : ℝ) :
    outerThirds a 0 (s, t) = a (s, -2 / 3 + 1 / 3 * t) :=
  rfl

omit [TopologicalSpace M] in
/-- The second of the two outer thirds is the sub-band over `[1/3, 1]`. -/
theorem outerThirds_one (a : ℝ × ℝ → M) (s t : ℝ) :
    outerThirds a 1 (s, t) = a (s, 2 / 3 + 1 / 3 * t) :=
  rfl

/-- The two outer thirds of a band form a family of bands. -/
theorem isBandFamily_outerThirds {a : ℝ × ℝ → M}
    (ha : IsBandFamily I fun _ : Fin 1 => a) : IsBandFamily I (outerThirds a) := by
  have hc : ∀ j : Fin 2, (if j = 0 then (-2 / 3 : ℝ) else 2 / 3) = -2 / 3 ∨
      (if j = 0 then (-2 / 3 : ℝ) else 2 / 3) = 2 / 3 := fun j => by
    by_cases h : j = 0
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  exact bandConditions_comp_widthAffine (W := {t : ℝ | |t| ≤ 1}) (W' := {t : ℝ | |t| ≤ 1}) ha
    (fun _ : Fin 2 => (0 : Fin 1)) (fun j => if j = 0 then -2 / 3 else 2 / 3) (fun _ => 1 / 3)
    (fun _ => by norm_num)
    (fun j t ht => by
      have ht' : |t| ≤ 1 := ht
      rw [abs_le] at ht'
      change |_ + 1 / 3 * t| ≤ 1
      rw [abs_le]
      rcases hc j with h | h <;> rw [h] <;> constructor <;> linarith [ht'.1, ht'.2])
    (fun j j' _ t ht t' ht' h => by
      have h1 : |t| ≤ 1 := ht
      have h2 : |t'| ≤ 1 := ht'
      rw [abs_le] at h1 h2
      by_contra hne
      by_cases hj : j = 0
      · have hj' : ¬ j' = 0 := fun h0 => hne (hj.trans h0.symm)
        rw [if_pos hj, if_neg hj'] at h
        linarith [h1.1, h1.2, h2.1, h2.2]
      · have hj' : j' = 0 := by omega
        rw [if_neg hj, if_pos hj'] at h
        linarith [h1.1, h1.2, h2.1, h2.2])

omit [TopologicalSpace M] in
/-- The two outer thirds of a band sweep out its two parallel copies. -/
theorem bandSet_outerThirds (a : ℝ × ℝ → M) :
    bandSet (outerThirds a) = bandSet (cableBands (fun _ : Fin 1 => a) fun _ => 2) := by
  rw [bandSet_cableBands_eq]
  ext x
  simp only [bandSet, mem_ofPred_eq, exists_strip_two_iff]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    rw [abs_le] at ht
    by_cases hi : i = 0
    · subst hi
      exact ⟨0, s, -2 / 3 + 1 / 3 * t,
        Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · obtain rfl : i = 1 := by omega
      exact ⟨0, s, 2 / 3 + 1 / 3 * t,
        Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  · rintro ⟨-, s, t, ht | ht, rfl⟩
    · refine ⟨0, s, 3 * t + 2, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [outerThirds_zero]
      congr 2
      ring
    · refine ⟨1, s, 3 * t - 2, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [outerThirds_one]
      congr 2
      ring

variable [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- **Parallel copies inside the two thirds of a band.**  The parallel cable of the two outer
thirds of a band `a`, with `κ 0` and `κ 1` parallel copies, has the class of `κ 0 + κ 1`
parallel copies of `a`. -/
theorem mk_cable_outerThirds {a : ℝ × ℝ → M} (ha : IsBandFamily I fun _ : Fin 1 => a)
    (κ : Fin 2 → ℕ) :
    SkeinModule.mk o R A (cable I (outerThirds a) κ) =
      SkeinModule.mk o R A (cable I (fun _ : Fin 1 => a) fun _ => κ 0 + κ 1) := by
  set u : ℕ → ℝ := fun m => if m < κ 0 then
      -2 / 3 + 1 / 3 * (stripCentre (κ 0) m - stripWidth (κ 0))
    else 2 / 3 + 1 / 3 * (stripCentre (κ 1) (m - κ 0) - stripWidth (κ 1)) with hu
  set v : ℕ → ℝ := fun m => if m < κ 0 then
      -2 / 3 + 1 / 3 * (stripCentre (κ 0) m + stripWidth (κ 0))
    else 2 / 3 + 1 / 3 * (stripCentre (κ 1) (m - κ 0) + stripWidth (κ 1)) with hv
  have hu0 : ∀ m, m < κ 0 →
      u m = -2 / 3 + 1 / 3 * (stripCentre (κ 0) m - stripWidth (κ 0)) := fun m h => if_pos h
  have hv0 : ∀ m, m < κ 0 →
      v m = -2 / 3 + 1 / 3 * (stripCentre (κ 0) m + stripWidth (κ 0)) := fun m h => if_pos h
  have hu1 : ∀ m, ¬ m < κ 0 →
      u m = 2 / 3 + 1 / 3 * (stripCentre (κ 1) (m - κ 0) - stripWidth (κ 1)) :=
    fun m h => if_neg h
  have hv1 : ∀ m, ¬ m < κ 0 →
      v m = 2 / 3 + 1 / 3 * (stripCentre (κ 1) (m - κ 0) + stripWidth (κ 1)) :=
    fun m h => if_neg h
  refine (mk_cable_eq_of_placement o A ha (fun _ => κ 0 + κ 1) (fun _ => u) (fun _ => v)
    (fun _ m hm => ?_) (fun _ m hm => ?_) (fun _ m hm => ?_) (fun _ m' hm' m hmm' => ?_)
    (cable I (outerThirds a) κ) ?_).symm
  · by_cases h : m < κ 0
    · rw [hu0 m h, hv0 m h]
      linarith [stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) h)]
    · have h1 : m - κ 0 < κ 1 := by omega
      rw [hu1 m h, hv1 m h]
      linarith [stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) h1)]
  · by_cases h : m < κ 0
    · rw [hu0 m h]
      linarith [neg_one_le_stripCentre_sub h]
    · have h1 : m - κ 0 < κ 1 := by omega
      rw [hu1 m h]
      linarith [neg_one_le_stripCentre_sub h1]
  · by_cases h : m < κ 0
    · rw [hv0 m h]
      linarith [stripCentre_add_le_one h]
    · have h1 : m - κ 0 < κ 1 := by omega
      rw [hv1 m h]
      linarith [stripCentre_add_le_one h1]
  · by_cases h' : m' < κ 0
    · have h : m < κ 0 := hmm'.trans h'
      rw [hv0 m h, hu0 m' h']
      linarith [stripCentre_add_lt_sub (lt_of_le_of_lt (Nat.zero_le _) h) hmm']
    · have h1' : m' - κ 0 < κ 1 := by omega
      by_cases h : m < κ 0
      · rw [hv0 m h, hu1 m' h']
        linarith [stripCentre_add_le_one h, neg_one_le_stripCentre_sub h1']
      · have h1 : m - κ 0 < m' - κ 0 := by omega
        rw [hv1 m h, hu1 m' h']
        linarith [stripCentre_add_lt_sub (lt_of_le_of_lt (Nat.zero_le _) h1') h1]
  · rw [coe_cable (isBandFamily_outerThirds ha)]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists,
      Finset.mem_range, exists_prop, mem_Icc]
    constructor
    · rintro ⟨i, s, t, hts, rfl⟩
      obtain ⟨j, hj, ht⟩ := mem_parallelStrip.1 hts
      rw [abs_le] at ht
      by_cases hi : i = 0
      · subst hi
        refine ⟨0, s, -2 / 3 + 1 / 3 * t, ⟨j, by omega, ?_, ?_⟩, rfl⟩
        · rw [hu0 j hj]
          linarith [ht.1]
        · rw [hv0 j hj]
          linarith [ht.2]
      · obtain rfl : i = 1 := by omega
        have h : ¬ κ 0 + j < κ 0 := by omega
        refine ⟨0, s, 2 / 3 + 1 / 3 * t, ⟨κ 0 + j, by omega, ?_, ?_⟩, rfl⟩
        · rw [hu1 _ h, Nat.add_sub_cancel_left]
          linarith [ht.1]
        · rw [hv1 _ h, Nat.add_sub_cancel_left]
          linarith [ht.2]
    · rintro ⟨-, s, t, ⟨m, hm, ht1, ht2⟩, rfl⟩
      by_cases h : m < κ 0
      · rw [hu0 m h] at ht1
        rw [hv0 m h] at ht2
        refine ⟨0, s, 3 * t + 2,
          mem_parallelStrip.2 ⟨m, h, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [outerThirds_zero]
        congr 2
        ring
      · rw [hu1 m h] at ht1
        rw [hv1 m h] at ht2
        refine ⟨1, s, 3 * t - 2,
          mem_parallelStrip.2 ⟨m - κ 0, by omega, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [outerThirds_one]
        congr 2
        ring

/-- **Threading along two parallel copies.**  Threading a polynomial `p` along each of the two
outer thirds of a band is threading `p * p` along the band. -/
theorem thread_outerThirds {a : ℝ × ℝ → M} (ha : IsBandFamily I fun _ : Fin 1 => a)
    (p : R[X]) :
    threadFamily o A (fun _ : Fin 2 => p) (outerThirds a) =
      threadFamily o A (fun _ : Fin 1 => p * p) fun _ => a := by
  rw [thread_eq_threadSum, thread_knot]
  simp only [mk_cable_outerThirds o A ha]
  have h := threadSum_comp_sum (fun _ : Fin 2 => p)
    fun j => SkeinModule.mk o R A (cable I (fun _ : Fin 1 => a) fun _ => j)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two] at h
  exact h

end OuterThirds

namespace KauffmanSphere

/-- **Threading `T_N² - 4` along one band of `ℝ³`.**  Let `A` be a complex number such that
`A⁴` is a primitive `N`-th root of unity.  Threading the polynomial `T_N² - 4` along a framed
knot of `ℝ³` gives zero in the Kauffman bracket skein module at `A`. -/
theorem thread_chebyshev_sq_sub_four_knot (A : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N) {a : ℝ × ℝ → E3}
    (ha : IsBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => a) :
    threadFamily (Manifold.Orientation.euclidean 3) A (fun _ : Fin 1 => Chebyshev.C ℂ N ^ 2 - 4)
      (fun _ => a) = 0 := by
  obtain ⟨Ch, hCh⟩ := KCF.exists_isChebyshevFrobenius (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (Manifold.Orientation.euclidean 3) A hN hξ
  -- the parameter `ε = A ^ N²` is a fourth root of unity
  have hA : (A ^ 4) ^ N = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hξ.pow_eq_one, Units.val_one])
  have hε4 : (A ^ N ^ 2) ^ 4 = 1 := by
    rw [← pow_mul, show N ^ 2 * 4 = 4 * N * N by ring, pow_mul, pow_mul, hA, one_pow]
  have hε12 : (A ^ N ^ 2) ^ 12 = 1 := by
    rw [show 12 = 4 * 3 from rfl, pow_mul, hε4, one_pow]
  -- the two parallel copies of the band
  have hOT := isBandFamily_outerThirds ha
  have hL : ((cable 𝓘(ℝ, E3) (fun _ : Fin 1 => a) fun _ => 2 : FramedLink 𝓘(ℝ, E3) E3) :
      Set E3) = bandSet (cableBands (fun _ : Fin 1 => a) fun _ => 2) :=
    coe_cable_eq_bandSet_cableBands ha _
  have hL' := hL.trans (bandSet_outerThirds a).symm
  -- their class at `ε` is four times the class of the empty link
  have hc := FramedLink.numComponents_eq hOT hL'
  have hs : (cable 𝓘(ℝ, E3) (fun _ : Fin 1 => a) fun _ => 2).selfLinking = 0 := by
    obtain ⟨lam, hlam, -⟩ := ha.exists_linkingMatrix_symm
    rw [ha.selfLinking_cableBands_of_linkingMatrix hlam (fun _ => 2) hL]
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_ofNat]
    rw [show (2 : ℤ) * (2 * lam default default) = 4 * lam default default by ring]
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  have hval : linkingValue ℂ (A ^ N ^ 2) 1
      (cable 𝓘(ℝ, E3) (fun _ : Fin 1 => a) fun _ => 2) = 4 := by
    have h1 : ((A ^ N ^ 2 : ℂˣ) : ℂ) * (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h4 : ((A ^ N ^ 2 : ℂˣ) : ℂ) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hε4, Units.val_one]
    rw [linkingValue, hc, hs, ZMod.val_zero, pow_zero, mul_one]
    linear_combination (1 - (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) ^ 4) * h4 +
      (2 * (((A ^ N ^ 2 : ℂˣ) : ℂ) * (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) + 1) +
        (((A ^ N ^ 2 : ℂˣ) : ℂ) * (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ 3 +
        (((A ^ N ^ 2 : ℂˣ) : ℂ) * (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ 2 +
        ((A ^ N ^ 2 : ℂˣ) : ℂ) * (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) + 1) * h1
  -- the Chebyshev-Frobenius map on the two parallel copies and on the empty link
  have h2 : Ch (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (A ^ N ^ 2)
        (cable 𝓘(ℝ, E3) (fun _ : Fin 1 => a) fun _ => 2)) =
      threadFamily (Manifold.Orientation.euclidean 3) A (fun _ => Chebyshev.C ℂ N) (outerThirds a) :=
    hCh 2 (outerThirds a) _ hOT hL'
  have h0 : Ch (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (A ^ N ^ 2) ∅) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅ := by
    rw [hCh.map_mk, threadLink_empty]
  rw [thread_knot_sub, pow_two, ← thread_outerThirds _ A ha, ← h2,
    SkeinModule.mk_eq_linkingValue_smul hε12, hval, map_smul, h0,
    show (4 : ℂ[X]) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm, thread_knot_C,
    sub_self]

end KauffmanSphere

end Skein

end
