/-
The pairing of states seen from the other functional and from the other orientation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.QuantisationTheory.BVBFV.PrincipalKernelUnique

/-!
# The mirror of the boundary pairing

Both kernels of the pairing are taken for one orientation.  Reversing it multiplies every
configuration integral, and with it every principal kernel, by the sign of the number of points,
and exchanging the two functionals costs, in every degree, the Koszul sign of their parities and
this sign of the orientation.  So the pairing is the same seen from the other side.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_neg_orientation`
* `QuantisationTheory.BVBFV.PrincipalKernel.isPrincipalKernel_neg_orientation_iff`
* `QuantisationTheory.BVBFV.pairingSign_rev`: the sign of Wick's rule with the functionals exchanged.
* `QuantisationTheory.BVBFV.pairingSign_mul_kernelsProduct_rev`: the integrand exchanged.
-/

open MeasureTheory Module Set Manifold
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {k : ℕ}

/-- Reversing the orientation changes the sign of each of the points. -/
theorem configurationSign_neg_orientation (oN : Manifold.Orientation (𝓡 n) N)
    (c x : Fin 0 → Empty) {e y : Fin k → N} (hy : ∀ v, y v ∈ (extChartAt (𝓡 n) (e v)).source) :
    configurationSign (emptyOrientation n) (-oN) c x e y =
      (-1) ^ k * configurationSign (emptyOrientation n) oN c x e y := by
  have h : ∀ v, Manifold.frameSign ((-oN).toFun (y v)) (fun a =>
      tangentCoordChange (𝓡 n) (e v) (y v) (y v)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
      (-1) * Manifold.frameSign (oN.toFun (y v)) (fun a =>
        tangentCoordChange (𝓡 n) (e v) (y v) (y v)
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) := fun v => by
    have h1 := frameSign_neg_tangentCoordChange (𝓡 n) oN
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)) (hy v)
    simpa using h1
  simp only [configurationSign, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

variable [T2Space N] [CompactSpace N]

/-- In coordinates the weighted coefficient changes by the sign of the number of points. -/
theorem configurationIntegrand_neg_orientation (oN : Manifold.Orientation (𝓡 n) N)
    (F : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ)
    {c : Fin 0 → Empty} {e : Fin k → N} {u : ConfigurationVector n 0 k}
    (hu : u ∈ configurationTarget c e) :
    configurationIntegrand (emptyOrientation n) (-oN) F c e u =
      (-1 : ℂ) ^ k * configurationIntegrand (emptyOrientation n) oN F c e u := by
  simp only [configurationIntegrand]
  rw [configurationSign_neg_orientation oN c _ fun v =>
    (extChartAt (𝓡 n) (e v)).map_target (hu.2.1 v)]
  push_cast
  ring

/-- Integrability does not depend on the orientation. -/
theorem isConfigurationIntegrable_neg_orientation {oN : Manifold.Orientation (𝓡 n) N}
    {F : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ}
    (hF : IsConfigurationIntegrable (emptyOrientation n) oN F) :
    IsConfigurationIntegrable (emptyOrientation n) (-oN) F :=
  ⟨hF.1, fun c e => IntegrableOn.congr_fun ((hF.2 c e).const_mul ((-1 : ℂ) ^ k))
    (fun _ hu => (configurationIntegrand_neg_orientation oN F hu).symm) measurableSet_target⟩

/-- **Reversing the orientation multiplies an integral over configurations of `k` points by
`(-1) ^ k`.** -/
theorem configurationIntegral_neg_orientation (oN : Manifold.Orientation (𝓡 n) N)
    (F : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ) :
    configurationIntegral (emptyOrientation n) (-oN) F =
      (-1 : ℂ) ^ k * configurationIntegral (emptyOrientation n) oN F := by
  simp only [configurationIntegral]
  by_cases hF : IsConfigurationIntegrable (emptyOrientation n) oN F
  · rw [if_pos (isConfigurationIntegrable_neg_orientation hF), if_pos hF, mul_finsum]
    refine finsum_congr fun ce => ?_
    rw [setIntegral_congr_fun measurableSet_target
      (fun u hu => configurationIntegrand_neg_orientation oN F hu), integral_const_mul]
  · have hF' : ¬IsConfigurationIntegrable (emptyOrientation n) (-oN) F := fun h => by
      have h' := isConfigurationIntegrable_neg_orientation h
      rw [Manifold.Orientation.neg_neg] at h'
      exact hF h'
    rw [if_neg hF', if_neg hF, mul_zero]

namespace PrincipalKernel

variable {aPart : Set N} {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
  {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e : ℤ}
  {κ : ComplexKernel n N k}

/-- A principal kernel for one orientation, times `(-1) ^ k`, is one for the other. -/
theorem isPrincipalKernel_neg_orientation (hκ : IsPrincipalKernel aPart oN F b i q e κ) :
    IsPrincipalKernel aPart (-oN) F b i q e
      ⟨κ.1, (-1 : ℝ) ^ k • κ.2.1, (-1 : ℝ) ^ k • κ.2.2⟩ := by
  refine ⟨fun y hy => ?_, fun y c w => ⟨?_, ?_⟩, ⟨fun c => ?_, fun c => ?_⟩, fun β => ?_⟩
  · simp [hκ.1 y hy]
  · simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      (hκ.2.1 y c w).1]
    ring
  · simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      (hκ.2.1 y c w).2]
    ring
  · exact ((hκ.2.2.1.1 c).const_smul ((-1 : ℝ) ^ k)).congr fun u _ =>
      ContinuousAlternatingMap.ext fun _ => rfl
  · exact ((hκ.2.2.1.2 c).const_smul ((-1 : ℝ) ^ k)).congr fun u _ =>
      ContinuousAlternatingMap.ext fun _ => rfl
  obtain ⟨hint, hval⟩ := hκ.2.2.2 β
  set fs : (Fin k → N) → List (HomForm (PowerVector n k)) := fun y => List.ofFn fun a =>
    (⟨(q a : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a : ℕ)]→L[ℝ] ℝ from
      (β a).1 (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ :
        HomForm (PowerVector n k))
  have hs : kernelPairing fs
      (⟨κ.1, (-1 : ℝ) ^ k • κ.2.1, (-1 : ℝ) ^ k • κ.2.2⟩ : ComplexKernel n N k) =
      fun x y w => (-1 : ℂ) ^ k * kernelPairing fs κ x y w := by
    funext x y w
    simp only [kernelPairing, Pi.smul_apply]
    have hsmul : ∀ a : PowerVector n k [⋀^Fin κ.1]→L[ℝ] ℝ,
        wedgeValue (⟨κ.1, (-1 : ℝ) ^ k • a⟩ :: fs y) (fun r => (w r).2) =
          (-1) ^ k * wedgeValue (⟨κ.1, a⟩ :: fs y) fun r => (w r).2 := fun a =>
      wedgeValue_smul [] (fs y) _ a _
    rw [hsmul, hsmul]
    push_cast
    ring
  rw [hs]
  refine ⟨isConfigurationIntegrable_neg_orientation
    (Supplements.isConfigurationIntegrable_const_mul ((-1 : ℂ) ^ k) hint), fun hβ => ?_⟩
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [configurationIntegral_neg_orientation, hval hβ,
    Supplements.configurationIntegral_const_mul ((-1 : ℂ) ^ k), ← mul_assoc, h1, one_mul]

/-- **The principal kernels for the reversed orientation are `(-1) ^ k` times those for the
orientation.** -/
theorem isPrincipalKernel_neg_orientation_iff :
    IsPrincipalKernel aPart (-oN) F b i q e
        ⟨κ.1, (-1 : ℝ) ^ k • κ.2.1, (-1 : ℝ) ^ k • κ.2.2⟩ ↔
      IsPrincipalKernel aPart oN F b i q e κ := by
  refine ⟨fun h => ?_, isPrincipalKernel_neg_orientation⟩
  have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h' := isPrincipalKernel_neg_orientation h
  rw [Manifold.Orientation.neg_neg] at h'
  simpa [smul_smul, h1] using h'

end PrincipalKernel

/-! ### Exchanging the functionals -/

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- A product of two sums over a linear order is the sum over equal and over ordered indices. -/
theorem sum_mul_sum_eq {R : Type*} [CommRing R] (x y : Fin k → R) :
    (∑ i, x i) * ∑ j, y j = ∑ i, x i * y i +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (x i * y j + x j * y i) := by
  have h : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), x j * y i =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j < i), x i * y j :=
    Finset.sum_comm' fun i j => by simp
  simp only [Finset.sum_add_distrib]
  rw [h]
  simp only [Finset.sum_mul_sum, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Fintype.sum_ite_eq i fun j => x i * y j,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, hij.ne, hij.not_gt]
  · simp [hij]
  · simp [hij, hij.ne', hij.not_gt]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **The sign of Wick's rule with the two functionals exchanged**: the representations change
and the degrees become complementary, and the sign changes by that of exchanging the parities
of the functionals, of the orientation at each point and of exchanging the kernels. -/
theorem pairingSign_rev (b : Fin k → Bool) (q : Fin k → Fin (n + 1)) :
    pairingSign n (fun a => !b a) (fun a => (q a).rev) =
      ((((∑ a, pairingParity n (b a) (q a)) + k +
          (∑ a, ((n : ℤ) - (q a : ℕ))) * ∑ a, ((q a : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) *
        pairingSign n b q := by
  have hq : ∀ a, (((q a).rev : Fin (n + 1)) : ℕ) = n - (q a : ℕ) := fun a => by
    simp [Fin.val_rev]
  have hle : ∀ a, (q a : ℕ) ≤ n := fun a => Nat.lt_succ_iff.1 (q a).isLt
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have hπ : ∀ a, ((pairingParity n (!b a) (q a).rev : ℤ) : ZMod 2) =
      (pairingParity n (b a) (q a) : ℤ) := fun a => by
    cases b a <;> simp [pairingParity, Nat.cast_sub (hle a), CharTwo.sub_eq_add] <;>
      generalize (n : ZMod 2) = x <;> generalize ((q a : ℕ) : ZMod 2) = y <;> revert x y <;> decide
  have hterm : ∀ a, ((pairingParity n (!b a) (q a).rev * (1 + ((q a).rev : ℕ)) +
        (if !b a then (n : ℤ) else 0) : ℤ) : ZMod 2) =
      (pairingParity n (b a) (q a) * (1 + (q a : ℕ)) + (if b a then (n : ℤ) else 0) : ℤ) +
        (pairingParity n (b a) (q a) : ℤ) + 1 + ((n : ℤ) - (q a : ℕ) : ℤ) * (q a : ℕ) := fun a => by
    simp only [Int.cast_add, Int.cast_mul, hπ, Int.cast_natCast, hq, Nat.cast_sub (hle a)]
    cases b a <;> simp [pairingParity, CharTwo.sub_eq_add] <;>
      generalize (n : ZMod 2) = x <;> generalize ((q a : ℕ) : ZMod 2) = y <;> revert x y <;> decide
  simp only [pairingSign, interleavingSign]
  simp only [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [sum_mul_sum_eq, Int.negOnePow_eq_iff, ← ZMod.intCast_eq_zero_iff_even, Int.cast_sub,
    sub_eq_zero]
  simp only [Int.cast_add, Int.cast_sum, hterm]
  have hx : ∀ x : ZMod 2, (n : ZMod 2) + ((n : ZMod 2) + x) = x := fun x => by
    rw [← add_assoc, two, zero_add]
  simp only [Int.cast_mul, hπ, Int.cast_natCast, hq, Nat.cast_sub (hle _), Int.cast_sub,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, CharTwo.sub_eq_add, hx]
  simp only [mul_comm _ ((q _ : ℕ) : ZMod 2)]
  linear_combination -two (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    ((q j : ℕ) : ZMod 2) * ((n : ZMod 2) + ((q i : ℕ) : ZMod 2)))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The product of two kernels in the other order. -/
theorem kernelsProduct_comm (κ κ' : ComplexKernel n N k) (x : Fin 0 → Empty) (y : Fin k → N)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelsProduct κ' κ x y w = (-1 : ℂ) ^ (κ'.1 * κ.1) * kernelsProduct κ κ' x y w := by
  simp only [kernelsProduct, kernelPairing]
  simp only [wedgeValue_swap (⟨κ'.1, κ'.2.1 y⟩ : HomForm (PowerVector n k)),
    wedgeValue_swap (⟨κ'.1, κ'.2.2 y⟩ : HomForm (PowerVector n k))]
  push_cast
  ring

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **The integrand of the pairing with the functionals exchanged**: for kernels of the degrees
complementary to their fields it is `(-1) ^ (π + k)` times the original one, `π` the parity of
the functionals and `(-1) ^ k` the sign of reversing the orientation. -/
theorem pairingSign_mul_kernelsProduct_rev (b : Fin k → Bool) (q : Fin k → Fin (n + 1))
    (κ κ' : ComplexKernel n N k) (hκ : κ.1 = ∑ a, (n - (q a : ℕ))) (hκ' : κ'.1 = ∑ a, (q a : ℕ))
    (x : Fin 0 → Empty) (y : Fin k → N)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    pairingSign n (fun a => !b a) (fun a => (q a).rev) * kernelsProduct κ' κ x y w =
      ((((∑ a, pairingParity n (b a) (q a)) + k).negOnePow : ℤˣ) : ℤ) *
        (pairingSign n b q * kernelsProduct κ κ' x y w) := by
  have h : (∑ a, ((n : ℤ) - (q a : ℕ))) * ∑ a, ((q a : ℕ) : ℤ) =
      (((κ'.1 * κ.1 : ℕ)) : ℤ) := by
    rw [hκ, hκ', mul_comm (∑ a, ((q a : ℕ)))]
    push_cast [fun a => Nat.lt_succ_iff.1 (q a).isLt]
    rfl
  rw [pairingSign_rev, kernelsProduct_comm κ κ', h, Int.negOnePow_add _ ((κ'.1 * κ.1 : ℕ) : ℤ),
    Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast]
  have h1 : ((-1 : ℂ) ^ (κ'.1 * κ.1)) * (-1) ^ (κ'.1 * κ.1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination ((((∑ a, pairingParity n (b a) (q a)) + k).negOnePow : ℤˣ) : ℤ) *
    (pairingSign n b q * kernelsProduct κ κ' x y w) * h1

end QuantisationTheory.BVBFV
