/-
Velocities respecting the scales of a pair, under changes of horizontal coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Pair scales under changes of horizontal coordinates

A change of the horizontal coordinates of the half space keeps heights and distorts separations
by a bounded factor, so velocities with bounded lifts to the coordinates of nearby pairs keep
bounded lifts.

## Main definitions

* `QuantisationTheory.BVBFV.horizontalMap`: the map of the half space.

## Main results

* `QuantisationTheory.BVBFV.exists_lift_horizontalMap`
* `QuantisationTheory.BVBFV.exists_horizontalChart`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter
open scoped Topology
open _root_.BVBFV (coordinateNorm coordinateNorm_pos coordinateNorm_smul horizontalProj
  horizontalLift horizontalLift_add_vertical horizontalLift_apply_zero pairCoordinates nearbyPairMap
  fderiv_nearbyPairMap IsPairTame exists_norm_le_coordinateNorm exists_lift_of_isPairTame)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- The largest coordinate is bounded by a multiple of the Euclidean norm. -/
theorem exists_coordinateNorm_le :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : EuclideanSpace ℝ (Fin (n + 1)), coordinateNorm v ≤ c * ‖v‖ :=
  ⟨max 1 ‖((EuclideanSpace.equiv (Fin (n + 1)) ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))‖, le_max_left _ _, fun v =>
    ((((EuclideanSpace.equiv (Fin (n + 1)) ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))⟩

/-- **A lift at one pair gives one at another** whose separation is comparable, if the velocity of
the separation is transformed by a linear map up to terms of the order of the separation. -/
theorem exists_lift_transport (C L : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (a b a' b' : EuclideanSpace ℝ (Fin (n + 1)))
      (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (v v' : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      (u : _root_.BVBFV.NearbyPair n), a ≠ b → a' ≠ b' → 0 ≤ a 0 →
      ‖u‖ ≤ C → fderiv ℝ nearbyPairMap (pairCoordinates a b) u = v →
      a' 0 = a 0 → v'.1 0 = v.1 0 → a 0 ≤ L → coordinateNorm (b - a) ≤ L →
      coordinateNorm (b - a) ≤ L * coordinateNorm (b' - a') →
      coordinateNorm (b' - a') ≤ L * coordinateNorm (b - a) → ‖v'.1‖ ≤ L → ‖A‖ ≤ L →
      ‖v'.2 - v'.1 - A (v.2 - v.1)‖ ≤ L * coordinateNorm (b - a) →
      ‖A (b - a) - (b' - a')‖ ≤ L * (coordinateNorm (b - a) * coordinateNorm (b - a)) →
        ∃ u' : _root_.BVBFV.NearbyPair n, ‖u'‖ ≤ C' ∧
          fderiv ℝ nearbyPairMap (pairCoordinates a' b') u' = v' := by
  obtain ⟨K, hK, hKle⟩ := exists_norm_le_coordinateNorm (n := n)
  set c := |C|
  set l := max 1 |L|
  refine ⟨‖horizontalProj n‖ * l + c * l + c * l * l +
    l * (l * c + l + (c + c * l) * l), by positivity, ?_⟩
  intro a b a' b' A v v' u hab hab' ha hu huv ha' hv' haL hDL hD1 hD2 hv'n hA he hc
  set D := coordinateNorm (b - a) with hDdef
  set D' := coordinateNorm (b' - a') with hD'def
  set T := max (a 0) D with hTdef
  set T' := max (a' 0) D' with hT'def
  have hD : 0 < D := coordinateNorm_pos (sub_ne_zero.2 hab.symm)
  have hD' : 0 < D' := coordinateNorm_pos (sub_ne_zero.2 hab'.symm)
  have hT : 0 < T := lt_max_of_lt_right hD
  have hT' : 0 < T' := lt_max_of_lt_right hD'
  have hl1 : 1 ≤ l := le_max_left _ _
  have hl0 : 0 ≤ l := zero_le_one.trans hl1
  have hLl : L ≤ l := (le_abs_self L).trans (le_max_right _ _)
  have hc0 : 0 ≤ c := abs_nonneg C
  have hD1' : D ≤ l * D' := hD1.trans (mul_le_mul_of_nonneg_right hLl hD'.le)
  have hD2' : D' ≤ l * D := hD2.trans (mul_le_mul_of_nonneg_right hLl hD.le)
  have hTT' : T ≤ l * T' := max_le
    ((ha'.ge.trans (le_max_left _ _)).trans (le_mul_of_one_le_left hT'.le hl1))
    (hD1'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hl0))
  have hT'T : T' ≤ l * T := max_le
    ((ha'.le.trans (le_max_left _ _)).trans (le_mul_of_one_le_left hT.le hl1))
    (hD2'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hl0))
  have hTl : T ≤ l := (max_le haL hDL).trans hLl
  simp only [Prod.norm_def, max_le_iff] at hu
  obtain ⟨-, hu2, hu3, hu4, hu5⟩ := hu
  have hu2' : |u.2.1| ≤ c := ((Real.norm_eq_abs _).ge.trans hu2).trans (le_abs_self C)
  have hu3' : |u.2.2.1 0| ≤ c := (((Real.norm_eq_abs _).ge.trans
    (PiLp.norm_apply_le u.2.2.1 0)).trans hu3).trans (le_abs_self C)
  have hu4' : |u.2.2.2.1| ≤ c := ((Real.norm_eq_abs _).ge.trans hu4).trans (le_abs_self C)
  have hu5' : ‖u.2.2.2.2‖ ≤ c := hu5.trans (le_abs_self C)
  rw [fderiv_nearbyPairMap] at huv
  have hva : v.1 0 = u.2.1 * (a 0 / T) + T * u.2.2.1 0 := by
    rw [← huv]
    simp [pairCoordinates, horizontalLift_apply_zero, ← hDdef, ← hTdef]
  have hdiff : v.2 - v.1 = (u.2.1 / T + u.2.2.2.1 * T / D) • (b - a) + D • u.2.2.2.2 := by
    rw [← huv]
    simp only [pairCoordinates, ← hDdef, ← hTdef, smul_add, smul_smul, add_smul]
    have h1 : u.2.1 * (D / T * D⁻¹) = u.2.1 / T := by field_simp
    have h2 : T * (u.2.2.2.1 * D⁻¹) = u.2.2.2.1 * T / D := by field_simp
    have h3 : T * (D / T) = D := mul_div_cancel₀ _ hT.ne'
    rw [h1, h2, h3]
    abel
  set γ := u.2.1 / T + u.2.2.2.1 * T / D with hγ
  set e := v'.2 - v'.1 - A (v.2 - v.1) with hedef
  set ω := D • A u.2.2.2.2 + e + γ • (A (b - a) - (b' - a'))
  refine ⟨(horizontalProj n v'.1, u.2.1 * (T' / T), (u.2.2.1 0 * (T / T')) •
    EuclideanSpace.single 0 1, u.2.2.2.1 * (T * D') / (D * T'), D'⁻¹ • ω), ?_, ?_⟩
  · have hfrac : T * D' / (D * T') ≤ l * l := by
      rw [div_le_iff₀ (mul_pos hD hT')]
      calc T * D' ≤ (l * T') * (l * D) := mul_le_mul hTT' hD2' hD'.le (by positivity)
        _ = l * l * (D * T') := by ring
    have hγD : |γ| * D ≤ c + c * l := by
      rw [← abs_of_pos hD, ← abs_mul, hγ, add_mul, div_mul_cancel₀ _ hD.ne']
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_of_pos hT, abs_of_pos hD,
          div_le_iff₀ hT]
        exact mul_le_mul hu2' (le_max_right _ _) hD.le hc0
      · rw [abs_mul, abs_of_pos hT]
        exact mul_le_mul hu4' hTl hT.le hc0
    have hω : ‖ω‖ ≤ (l * c + l + (c + c * l) * l) * D := by
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hD, add_mul,
        add_mul]
      refine add_le_add (add_le_add ?_ (he.trans (mul_le_mul_of_nonneg_right hLl hD.le))) ?_
      · rw [mul_comm (l * c) D]
        exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
          (mul_le_mul (hA.trans hLl) hu5' (norm_nonneg _) hl0)) hD.le
      · calc |γ| * ‖A (b - a) - (b' - a')‖ ≤ |γ| * (l * (D * D)) := mul_le_mul_of_nonneg_left
              (hc.trans (mul_le_mul_of_nonneg_right hLl (by positivity))) (abs_nonneg _)
          _ = |γ| * D * (l * D) := by ring
          _ ≤ (c + c * l) * (l * D) := mul_le_mul_of_nonneg_right hγD (by positivity)
          _ = (c + c * l) * l * D := by ring
    have h0 : 0 ≤ ‖horizontalProj n‖ * l := by positivity
    have h1 : 0 ≤ c * l := by positivity
    have h2 : 0 ≤ c * l * l := by positivity
    have h3 : 0 ≤ l * (l * c + l + (c + c * l) * l) := by positivity
    simp only [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (((horizontalProj n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hv'n.trans hLl) (norm_nonneg _))).trans (by linarith)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hT' hT)]
      exact (mul_le_mul hu2' ((div_le_iff₀ hT).2 hT'T) (div_pos hT' hT).le hc0).trans (by linarith)
    · rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos hT hT')]
      exact (mul_le_mul hu3' ((div_le_iff₀ hT').2 hTT') (div_pos hT hT').le hc0).trans
        (by linarith)
    · rw [Real.norm_eq_abs, mul_div_assoc, abs_mul,
        abs_of_pos (div_pos (mul_pos hT hD') (mul_pos hD hT'))]
      refine le_trans ?_ (by linarith : c * l * l ≤ _)
      rw [mul_assoc c]
      exact mul_le_mul hu4' hfrac (by positivity) hc0
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD'), inv_mul_le_iff₀ hD']
      refine hω.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith :
        l * (l * c + l + (c + c * l) * l) ≤ _) hD'.le))
      calc (l * c + l + (c + c * l) * l) * D
          ≤ (l * c + l + (c + c * l) * l) * (l * D') :=
            mul_le_mul_of_nonneg_left hD1' (by positivity)
        _ = D' * (l * (l * c + l + (c + c * l) * l)) := by ring
  · have e1 : horizontalLift n (horizontalProj n v'.1) + ((u.2.1 * (T' / T)) •
        ((a' 0 / T') • EuclideanSpace.single 0 (1 : ℝ)) +
          T' • ((u.2.2.1 0 * (T / T')) • EuclideanSpace.single 0 (1 : ℝ))) = v'.1 := by
      rw [smul_smul, smul_smul, ← add_smul]
      conv_rhs => rw [← horizontalLift_add_vertical v'.1, hv', hva, ← ha']
      congr 2
      field_simp
    have e2 : (u.2.1 * (T' / T)) • ((D' / T') • (D'⁻¹ • (b' - a'))) +
        T' • ((u.2.2.2.1 * (T * D') / (D * T')) • (D'⁻¹ • (b' - a')) +
          (D' / T') • (D'⁻¹ • ω)) = v'.2 - v'.1 := by
      have hω' : v'.2 - v'.1 = γ • (b' - a') + ω := by
        have hA' : A (v.2 - v.1) = γ • A (b - a) + D • A u.2.2.2.2 := by
          rw [hdiff, map_add, map_smul, map_smul]
        simp only [ω, hedef, hA', smul_sub]
        abel
      rw [hω', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, ← add_assoc,
        ← add_smul, smul_smul]
      congr 1
      · congr 1
        rw [hγ]
        field_simp
      · rw [show T' * (D' / T') * D'⁻¹ = 1 by field_simp, one_smul]
    rw [fderiv_nearbyPairMap]
    simp only [pairCoordinates, ← hD'def, ← hT'def]
    refine Prod.ext e1 ?_
    show _ = v'.2
    rw [← add_sub_cancel v'.1 v'.2, ← e2]
    conv_rhs => arg 1; rw [← e1]
    simp only [smul_add]
    abel

/-- The map of the half space given by a map of horizontal coordinates. -/
def horizontalMap (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  horizontalLift n (φ (horizontalProj n a)) + a 0 • EuclideanSpace.single 0 1

/-- The linear map of the half space given by a linear map of horizontal coordinates. -/
def horizontalMapDeriv (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (horizontalLift n).comp (A.comp (horizontalProj n)) +
    (EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (EuclideanSpace.single 0 1)

variable {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The value of the linear map. -/
theorem horizontalMapDeriv_apply (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalMapDeriv A a =
      horizontalLift n (A (horizontalProj n a)) + a 0 • EuclideanSpace.single 0 1 :=
  rfl

/-- The derivative of the map of the half space. -/
theorem hasFDerivAt_horizontalMap {a : EuclideanSpace ℝ (Fin (n + 1))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : HasFDerivAt φ A (horizontalProj n a)) :
    HasFDerivAt (horizontalMap φ) (horizontalMapDeriv A) a :=
  ((horizontalLift n).hasFDerivAt.comp a (h.comp a (horizontalProj n).hasFDerivAt)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.smul_const _)

/-- The heights are kept. -/
theorem horizontalMap_apply_zero (a : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalMap φ a 0 = a 0 := by
  simp [horizontalMap, horizontalLift_apply_zero]

/-- The horizontal part is mapped. -/
theorem horizontalProj_horizontalMap (a : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalProj n (horizontalMap φ a) = φ (horizontalProj n a) := by
  ext j
  simp [horizontalMap, _root_.BVBFV.horizontalProj_apply,
    _root_.BVBFV.horizontalLift_apply_succ, Fin.succ_ne_zero]

/-- Boundary points stay on the boundary. -/
theorem horizontalMap_horizontalLift (h : EuclideanSpace ℝ (Fin n)) :
    horizontalMap φ (horizontalLift n h) = horizontalLift n (φ h) := by
  have hp : horizontalProj n (horizontalLift n h) = h := by
    ext j
    simp [_root_.BVBFV.horizontalProj_apply, _root_.BVBFV.horizontalLift_apply_succ]
  simp [horizontalMap, hp, horizontalLift_apply_zero]

/-- Boundary velocities stay on the boundary. -/
theorem horizontalMapDeriv_horizontalLift
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n)) :
    horizontalMapDeriv A (horizontalLift n h) = horizontalLift n (A h) := by
  have hp : horizontalProj n (horizontalLift n h) = h := by
    ext j
    simp [_root_.BVBFV.horizontalProj_apply, _root_.BVBFV.horizontalLift_apply_succ]
  rw [horizontalMapDeriv_apply, hp, horizontalLift_apply_zero, zero_smul, add_zero]

/-- A map of horizontal coordinates with derivative `φ'` distorts distances on `B` by at most the
factor `L`, up to second order. -/
def HasDistortionBound (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ x ∈ B, ‖φ' x‖ ≤ L ∧ ∀ y ∈ B, ‖x - y‖ ≤ L * ‖φ x - φ y‖ ∧
    ‖φ x - φ y‖ ≤ L * ‖x - y‖ ∧ ‖φ' x - φ' y‖ ≤ L * ‖x - y‖ ∧
    ‖φ x - φ y - φ' x (x - y)‖ ≤ L * ‖x - y‖ * ‖x - y‖

variable {φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {B : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}

/-- **The change of horizontal coordinates distorts pairs by a bounded amount.** -/
theorem exists_horizontalMap_bounds (h : HasDistortionBound φ φ' B L) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
      horizontalProj n a ∈ B → horizontalProj n b ∈ B →
      ‖horizontalMapDeriv (φ' (horizontalProj n a))‖ ≤ Λ ∧
      coordinateNorm (b - a) ≤ Λ * coordinateNorm (horizontalMap φ b - horizontalMap φ a) ∧
      coordinateNorm (horizontalMap φ b - horizontalMap φ a) ≤ Λ * coordinateNorm (b - a) ∧
      ‖horizontalMapDeriv (φ' (horizontalProj n b)) - horizontalMapDeriv (φ' (horizontalProj n a))‖
        ≤ Λ * coordinateNorm (b - a) ∧
      ‖horizontalMapDeriv (φ' (horizontalProj n b)) (b - a) -
          (horizontalMap φ b - horizontalMap φ a)‖ ≤
        Λ * (coordinateNorm (b - a) * coordinateNorm (b - a)) := by
  obtain ⟨hL1, hL⟩ := h
  obtain ⟨κ, hκ, hκle⟩ := exists_coordinateNorm_le (n := n)
  obtain ⟨K, hK, hKle⟩ := exists_norm_le_coordinateNorm (n := n)
  set i := ‖horizontalLift n‖ with hi
  set p := ‖horizontalProj n‖ with hp
  set s := ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))‖
  have hi0 : 0 ≤ i := norm_nonneg _
  have hp0 : 0 ≤ p := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hs : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), |x 0| ≤ s * ‖x‖ := fun x =>
    (Real.norm_eq_abs _).ge.trans
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).le_opNorm x)
  have hsingle : ∀ t : ℝ,
      ‖t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = |t| :=
    fun t => by rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  set Z := κ * (i * L * p + s) * K
  have h1 : 0 ≤ i * L * p + s := by positivity
  have h2 : 0 ≤ Z := by positivity
  have h3 : 0 ≤ i * L * p * p * K := by positivity
  have h4 : 0 ≤ i * L * p * p * K * K := by positivity
  refine ⟨1 + (i * L * p + s) + Z + i * L * p * p * K + i * L * p * p * K * K, by linarith,
    fun a b ha hb => ?_⟩
  obtain ⟨hanti, hlip, hder, hsec⟩ := (hL _ hb).2 _ ha
  set x := horizontalProj n b
  set y := horizontalProj n a
  set D := coordinateNorm (b - a)
  have hD : 0 ≤ D := norm_nonneg _
  have hxy : x - y = horizontalProj n (b - a) := (map_sub _ b a).symm
  have hxyD : ‖x - y‖ ≤ p * (K * D) := by
    rw [hxy]
    exact ((horizontalProj n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hKle _) hp0)
  have hdiff : horizontalMap φ b - horizontalMap φ a =
      horizontalLift n (φ x - φ y) + (b - a) 0 • EuclideanSpace.single 0 1 := by
    simp only [horizontalMap, map_sub, PiLp.sub_apply, sub_smul, x, y]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (ContinuousLinearMap.opNorm_le_bound _ h1 fun w => ?_).trans (by linarith)
    rw [horizontalMapDeriv_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hsingle _).trans_le (hs w)))
    refine ((horizontalLift n).le_opNorm _).trans ?_
    rw [mul_assoc i, mul_assoc i]
    refine mul_le_mul_of_nonneg_left (((φ' y).le_opNorm _).trans ?_) hi0
    rw [mul_assoc L]
    exact mul_le_mul (hL y ha).1 ((horizontalProj n).le_opNorm w) (norm_nonneg _) hL0
  · set w := horizontalMap φ b - horizontalMap φ a with hw
    have hwD : 0 ≤ coordinateNorm w := norm_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show Z ≤ _ by linarith) hwD)
    rw [show Z * coordinateNorm w = κ * ((i * L * p + s) * (K * coordinateNorm w)) by
      simp only [Z]; ring]
    refine (hκle _).trans (mul_le_mul_of_nonneg_left ?_ hκ0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hKle w) h1)
    conv_lhs => rw [← horizontalLift_add_vertical (b - a), ← hxy]
    refine (norm_add_le _ _).trans ?_
    rw [hsingle, add_mul]
    refine add_le_add ?_ ?_
    · refine ((horizontalLift n).le_opNorm _).trans ?_
      rw [mul_assoc i, mul_assoc i, mul_assoc L]
      refine mul_le_mul_of_nonneg_left (hanti.trans (mul_le_mul_of_nonneg_left ?_ hL0)) hi0
      have hpr : horizontalProj n w = φ x - φ y := by
        rw [hw, map_sub, horizontalProj_horizontalMap, horizontalProj_horizontalMap]
      rw [← hpr]
      exact (horizontalProj n).le_opNorm _
    · have hb0 : (b - a) 0 = w 0 := by simp [hw, horizontalMap_apply_zero]
      rw [hb0]
      exact hs _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (show Z ≤ _ by linarith) hD)
    rw [show Z * D = κ * (i * (L * (p * (K * D))) + s * (K * D)) by simp only [Z]; ring]
    refine (hκle _).trans (mul_le_mul_of_nonneg_left ?_ hκ0)
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [hsingle]
    exact add_le_add (((horizontalLift n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hlip.trans (mul_le_mul_of_nonneg_left hxyD hL0)) hi0))
      ((hs _).trans (mul_le_mul_of_nonneg_left (hKle _) hs0))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (show i * L * p * p * K ≤ _ by linarith) hD)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hsub : (horizontalMapDeriv (φ' x) - horizontalMapDeriv (φ' y)) w =
        horizontalLift n ((φ' x - φ' y) (horizontalProj n w)) := by
      simp only [sub_apply, horizontalMapDeriv_apply, map_sub]
      abel
    rw [hsub, show i * L * p * p * K * D * ‖w‖ = i * (L * (p * (K * D)) * (p * ‖w‖)) by ring]
    exact ((horizontalLift n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((φ' x - φ' y).le_opNorm _).trans (mul_le_mul (hder.trans
        (mul_le_mul_of_nonneg_left hxyD hL0)) ((horizontalProj n).le_opNorm w)
          (norm_nonneg _) (by positivity))) hi0)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (show i * L * p * p * K * K ≤ _ by linarith)
      (mul_nonneg hD hD))
    have hsub : horizontalMapDeriv (φ' x) (b - a) - (horizontalMap φ b - horizontalMap φ a) =
        -horizontalLift n (φ x - φ y - φ' x (x - y)) := by
      rw [hdiff, horizontalMapDeriv_apply, ← hxy]
      simp only [map_sub]
      abel
    rw [hsub, norm_neg,
      show i * L * p * p * K * K * (D * D) = i * (L * (p * (K * D)) * (p * (K * D))) by ring]
    exact ((horizontalLift n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hsec.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hxyD hL0) hxyD (norm_nonneg _) (by positivity))) hi0)

/-- **Velocities respecting the scales keep bounded lifts** under a change of horizontal
coordinates. -/
theorem exists_lift_horizontalMap (h : HasDistortionBound φ φ' B L) (C R : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ a b : EuclideanSpace ℝ (Fin (n + 1)), a ≠ b → 0 ≤ a 0 →
      ‖a‖ ≤ R → ‖b‖ ≤ R → horizontalProj n a ∈ B → horizontalProj n b ∈ B →
      ∀ v, IsPairTame C a b v →
        ∃ u : _root_.BVBFV.NearbyPair n, ‖u‖ ≤ C' ∧
          fderiv ℝ nearbyPairMap (pairCoordinates (horizontalMap φ a) (horizontalMap φ b)) u =
            (horizontalMapDeriv (φ' (horizontalProj n a)) v.1,
              horizontalMapDeriv (φ' (horizontalProj n b)) v.2) := by
  obtain ⟨κ, hκ, hκle⟩ := exists_coordinateNorm_le (n := n)
  obtain ⟨Λ, hΛ, hbd⟩ := exists_horizontalMap_bounds h
  obtain ⟨C₁, -, hlift⟩ := exists_lift_of_isPairTame (n := n) C
  set W := max R 0 + max C 0
  have hW0 : 0 ≤ W := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  obtain ⟨C', hC', htr⟩ := exists_lift_transport (n := n) C₁ (2 * κ * W + Λ * W + Λ)
  have h1 : 0 ≤ κ * W := mul_nonneg hκ0 hW0
  have h2 : 0 ≤ Λ * W := mul_nonneg hΛ0 hW0
  refine ⟨C', hC', fun a b hab ha haR hbR haB hbB v hv => ?_⟩
  obtain ⟨u, hu, huv⟩ := hlift a b hab ha v hv
  obtain ⟨hnb, -, -, -, -⟩ := hbd b a hbB haB
  obtain ⟨hna, hdown, hup, hder, hsec⟩ := hbd a b haB hbB
  have hWa : ‖a‖ ≤ W := haR.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
  have hWb : ‖b‖ ≤ W := hbR.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
  have hWv : ‖v.1‖ ≤ W :=
    hv.1.trans ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _)))
  have hD : 0 < coordinateNorm (b - a) := coordinateNorm_pos (sub_ne_zero.2 hab.symm)
  have hne : horizontalMap φ a ≠ horizontalMap φ b := fun heq => by
    rw [heq, sub_self] at hdown
    simp [coordinateNorm] at hdown
    linarith [show coordinateNorm (b - a) ≤ 0 from by simpa [coordinateNorm] using hdown]
  refine htr a b _ _ (horizontalMapDeriv (φ' (horizontalProj n b))) v _ u hab hne ha hu huv
    (horizontalMap_apply_zero a) (by simp [horizontalMapDeriv_apply, horizontalLift_apply_zero])
    ?_ ?_ ?_ ?_ ?_ (hnb.trans (by linarith)) ?_ ?_
  · refine ((le_abs_self _).trans ((_root_.BVBFV.abs_apply_le_coordinateNorm a 0).trans
      ((hκle a).trans (mul_le_mul_of_nonneg_left hWa hκ0)))).trans ?_
    linarith
  · refine ((hκle _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le b a).trans
      (add_le_add hWb hWa)) hκ0)).trans ?_
    linarith
  · exact hdown.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact hup.trans (mul_le_mul_of_nonneg_right (by linarith) hD.le)
  · exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hna hWv (norm_nonneg _) hΛ0)).trans (by linarith)
  · have hsub : horizontalMapDeriv (φ' (horizontalProj n b)) v.2 -
        horizontalMapDeriv (φ' (horizontalProj n a)) v.1 -
        horizontalMapDeriv (φ' (horizontalProj n b)) (v.2 - v.1) =
        (horizontalMapDeriv (φ' (horizontalProj n b)) -
          horizontalMapDeriv (φ' (horizontalProj n a))) v.1 := by
      rw [map_sub, sub_apply]
      abel
    rw [hsub]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hder hWv (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hD.le
  · exact hsec.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hD.le hD.le))

/-- **Local coordinates distort by a bounded amount**, and so have local inverses. -/
theorem exists_horizontalChart {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsOpen T)
    (hφ : ContDiffOn ℝ 2 φ T) {h₀ : EuclideanSpace ℝ (Fin n)} (h₀T : h₀ ∈ T)
    (hinj : Function.Injective (fderiv ℝ φ h₀)) :
    ∃ (B W : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ)
      (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      B ∈ 𝓝 h₀ ∧ B ⊆ T ∧ HasDistortionBound φ (fderiv ℝ φ) B L ∧ IsOpen W ∧ φ h₀ ∈ W ∧
        ContDiffOn ℝ 1 ψ W ∧ ∀ w ∈ W, ψ w ∈ B ∧ φ (ψ w) = w := by
  have hat : ∀ x ∈ T, ContDiffAt ℝ 2 φ x := fun x hx => hφ.contDiffAt (hT.mem_nhds hx)
  have hd : ∀ x ∈ T, HasFDerivAt φ (fderiv ℝ φ x) x := fun x hx =>
    ((hat x hx).differentiableAt (by norm_num)).hasFDerivAt
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ h₀).toLinearMap hinj).toContinuousLinearEquiv
  have hA : HasFDerivAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] _) h₀ := hd h₀ h₀T
  set e := (hat h₀ h₀T).toOpenPartialHomeomorph φ hA two_ne_zero
  set ψ := (hat h₀ h₀T).localInverse hA two_ne_zero
  have hψ : ContDiffAt ℝ 2 ψ (φ h₀) := (hat h₀ h₀T).to_localInverse hA two_ne_zero
  have hψ0 : ψ (φ h₀) = h₀ := (hat h₀ h₀T).localInverse_apply_image hA two_ne_zero
  obtain ⟨Lψ, t, ht, hLψ⟩ := (hψ.of_le one_le_two).exists_lipschitzOnWith
  obtain ⟨Lφ, t', ht', hLφ⟩ :=
    ((hat h₀ h₀T).fderiv_right (m := 1) le_rfl).exists_lipschitzOnWith
  have hnhds : e.source ∩ (T ∩ (φ ⁻¹' t ∩ t')) ∈ 𝓝 h₀ :=
    inter_mem (e.open_source.mem_nhds
      ((hat h₀ h₀T).mem_toOpenPartialHomeomorph_source hA two_ne_zero))
      (inter_mem (hT.mem_nhds h₀T) (inter_mem ((hat h₀ h₀T).continuousAt.preimage_mem_nhds ht) ht'))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  set B := Metric.closedBall h₀ r
  obtain ⟨R, hR⟩ := (isCompact_closedBall h₀ r).exists_bound_of_continuousOn
    ((hφ.continuousOn_fderiv_of_isOpen hT one_le_two).mono fun x hx => (hsub hx).2.1)
  set L : ℝ := max 1 (max R (max Lψ Lφ))
  have hRL : R ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hψL : (Lψ : ℝ) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hφL : (Lφ : ℝ) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hleft : ∀ x ∈ B, ψ (φ x) = x := fun x hx => e.left_inv (hsub hx).1
  have h1 : ∀ᶠ w in 𝓝 (φ h₀), w ∈ e.target := e.open_target.mem_nhds
    ((hat h₀ h₀T).image_mem_toOpenPartialHomeomorph_target hA two_ne_zero)
  have h2 : ∀ᶠ w in 𝓝 (φ h₀), ψ w ∈ B :=
    hψ.continuousAt.preimage_mem_nhds (hψ0.symm ▸ Metric.closedBall_mem_nhds h₀ hr)
  obtain ⟨W, hWe, hWo, hW0⟩ := eventually_nhds_iff.1 ((h1.and h2).and (hψ.eventually (by simp)))
  refine ⟨B, W, L, ψ, Metric.closedBall_mem_nhds h₀ hr, fun x hx => (hsub hx).2.1,
    ⟨le_max_left _ _, fun x hx => ⟨(hR x hx).trans hRL, fun y hy => ⟨?_, ?_, ?_, ?_⟩⟩⟩, hWo, hW0,
    fun w hw => ((hWe w hw).2.of_le one_le_two).contDiffWithinAt,
    fun w hw => ⟨(hWe w hw).1.2, e.right_inv (hWe w hw).1.1⟩⟩
  · have h := hLψ.dist_le_mul (φ x) (hsub hx).2.2.1 (φ y) (hsub hy).2.2.1
    rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hψL (norm_nonneg _))
  · exact (convex_closedBall h₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z (hsub hz).2.1).hasFDerivWithinAt) (fun z hz => (hR z hz).trans hRL) hy hx
  · have h := hLφ.dist_le_mul x (hsub hx).2.2.2 y (hsub hy).2.2.2
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hφL (norm_nonneg _))
  · have hy' : y ∈ B ∩ Metric.closedBall x ‖x - y‖ :=
      ⟨hy, (mem_closedBall_iff_norm.2 (le_of_eq (norm_sub_rev y x)))⟩
    refine ((convex_closedBall h₀ r).inter (convex_closedBall x ‖x - y‖))
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := fderiv ℝ φ x)
        (fun z hz => (hd z (hsub hz.1).2.1).hasFDerivWithinAt) (fun z hz => ?_) hy'
        ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
    have h := hLφ.dist_le_mul z (hsub hz.1).2.2.2 x (hsub hx).2.2.2
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul hφL (mem_closedBall_iff_norm.1 hz.2) (norm_nonneg _)
      ((le_max_left 1 _).trans' zero_le_one))

end QuantisationTheory.BVBFV
