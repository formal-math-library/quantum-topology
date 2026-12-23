/-
Conormal functions composed with maps that keep the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Conormal functions under maps that keep the boundary

A map smooth up to `y = 0` that sends the boundary into itself and does not flatten `y` keeps the
conormal orders under composition.  The normal component of such a map is conormal of order one
and its reciprocal of order minus one.

## Main definitions

* `KapustinWitten.IsBoundaryMap V V' T`: the maps.

## Main results

* `KapustinWitten.IsConormal.comp`: composition keeps the order.
* `KapustinWitten.IsBoundaryMap.isConormal_sub_height`: `y ∂_y T³ - T³` is conormal of order two.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {V V' W : Set Coord} {T : Coord → Coord} {a b : ℝ} {n : ℕ}

/-- A product with a conormal scalar: the orders add. -/
theorem IsConormalUpTo.smul (hW : IsOpen W) {k : Coord → ℝ} {f : Coord → E}
    (hk : IsConormalUpTo n a W k) (hf : IsConormalUpTo n b W f) :
    IsConormalUpTo n (a + b) W fun z => k z • f z :=
  IsConormalUpTo.bilinear hW (ContinuousLinearMap.lsmul ℝ ℝ) hk hf

/-- A product with a conormal scalar: the orders add. -/
theorem IsConormal.smul (hW : IsOpen W) {k : Coord → ℝ} {f : Coord → E} (hk : IsConormal a W k)
    (hf : IsConormal b W f) : IsConormal (a + b) W fun z => k z • f z :=
  fun n => (hk n).smul hW (hf n)

/-- The normal coordinate is conormal of order one. -/
theorem isConormal_height (hW : IsOpen W) : IsConormal 1 W fun z => z 3 :=
  (isConormal_rpow hW 1).congr hW fun _ _ => Real.rpow_one _

/-- A function smooth up to the boundary that vanishes on it is conormal of order one. -/
theorem isConormal_one_of_contDiffOn (hW : IsOpen W) {f : Coord → E}
    (hf : ContDiffOn ℝ ∞ f (W ∩ closedUpperPart)) (h0 : ∀ z ∈ W, z 3 = 0 → f z = 0) :
    IsConormal 1 W f := fun n => by
  simpa using isConormalUpTo_add_one_of_halfDeriv hW le_rfl hf h0
    (isConormal_of_contDiffOn hW (contDiffOn_halfDeriv hW hf 3)) (n := n)

/-- The reciprocal of a conormal function of order one bounded below by `y`. -/
theorem IsConormal.inv (hW : IsOpen W) {g : Coord → ℝ} (hg : IsConormal 1 W g)
    (hlow : ∀ K, IsCompact K → K ⊆ W → ∃ c > 0, ∀ z ∈ K ∩ upperPart, c * z 3 ≤ g z) :
    IsConormal (-1) W fun z => (g z)⁻¹ := by
  have hpos : ∀ z ∈ W ∩ upperPart, 0 < g z := fun z hz => by
    obtain ⟨c, hc, h⟩ := hlow {z} isCompact_singleton (singleton_subset_iff.2 hz.1)
    exact (mul_pos hc hz.2).trans_le (h z ⟨rfl, hz.2⟩)
  intro n
  induction n with
  | zero =>
    refine ⟨fun z hz => ((hg 0).1 z hz).inv (hpos z hz).ne', fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨c, hc, h⟩ := hlow K hK hKW
    refine ⟨c⁻¹, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    simp only [conormalDeriv, norm_inv, Real.norm_of_nonneg (hpos z ⟨hKW hz.1, hz.2⟩).le,
      Real.rpow_neg_one, ← mul_inv]
    exact inv_anti₀ (by positivity) (h z hz)
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨ih.of_le (Nat.zero_le _), fun μ => ?_⟩
    have h1 := (((hg.deriv μ) n).smul hW (ih.smul hW ih)).clm hW
      (-ContinuousLinearMap.id ℝ ℝ)
    rw [show (1 : ℝ) + (-1 + -1) = -1 by norm_num] at h1
    refine h1.congr hW fun z hz => ?_
    have hne := (hpos z hz).ne'
    have hd : HasFDerivAt (fun w => (g w)⁻¹) (-(g z ^ 2)⁻¹ • fderiv ℝ g z) z :=
      (hasDerivAt_inv hne).comp_hasFDerivAt z
        (((hg 0).1 z hz).differentiableAt (by simp)).hasFDerivAt
    simp only [conormalDeriv, hd.fderiv, smul_apply, smul_eq_mul, neg_apply,
      ContinuousLinearMap.id_apply]
    ring

/-- A map of the closed half spaces of `V` and `V'` smooth up to the boundary that keeps the
boundary and the interior and does not flatten the normal coordinate. -/
structure IsBoundaryMap (V V' : Set Coord) (T : Coord → Coord) : Prop where
  /-- The source is open. -/
  isOpen : IsOpen V
  /-- The target is open. -/
  isOpen_target : IsOpen V'
  /-- The map is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ T (V ∩ closedUpperPart)
  /-- The map goes to the target. -/
  mapsTo : MapsTo T (V ∩ closedUpperPart) (V' ∩ closedUpperPart)
  /-- The boundary goes to the boundary. -/
  height_eq_zero : ∀ z ∈ V, z 3 = 0 → T z 3 = 0
  /-- The normal coordinate is not flattened. -/
  exists_le_height : ∀ K, IsCompact K → K ⊆ V → ∃ c > 0, ∀ z ∈ K ∩ upperPart, c * z 3 ≤ T z 3

namespace IsBoundaryMap

variable (h : IsBoundaryMap V V' T)
include h

/-- The interior goes to the interior. -/
theorem mapsTo_upperPart : MapsTo T (V ∩ upperPart) (V' ∩ upperPart) := fun z hz => by
  obtain ⟨c, hc, hle⟩ := h.exists_le_height {z} isCompact_singleton (singleton_subset_iff.2 hz.1)
  exact ⟨(h.mapsTo ⟨hz.1, upperPart_subset hz.2⟩).1,
    (mul_pos hc hz.2).trans_le (hle z ⟨rfl, hz.2⟩)⟩

/-- The components are smooth up to the boundary. -/
theorem contDiffOn_component (ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => T z ν) (V ∩ closedUpperPart) :=
  contDiffOn_pi.1 h.contDiffOn ν

/-- The normal component is conormal of order one. -/
theorem isConormal_height : IsConormal 1 V fun z => T z 3 :=
  isConormal_one_of_contDiffOn h.isOpen (h.contDiffOn_component 3) h.height_eq_zero

/-- Its reciprocal is conormal of order minus one. -/
theorem isConormal_inv_height : IsConormal (-1) V fun z => (T z 3)⁻¹ :=
  h.isConormal_height.inv h.isOpen h.exists_le_height

/-- **The Euler relation to second order.**  `y ∂_y T³ - T³` is conormal of order two. -/
theorem isConormal_sub_height :
    IsConormal 2 V fun z => conormalDeriv [3] (fun w => T w 3) z - T z 3 := by
  set f := fun z => T z 3
  set S := V ∩ closedUpperPart
  have hS := uniqueDiffOn_inter_closedUpperPart h.isOpen
  have hf : ContDiffOn ℝ ∞ f S := h.contDiffOn_component 3
  have hk := contDiffOn_halfDeriv h.isOpen hf 3
  have hy : ∀ z, HasFDerivAt (fun w : Coord => w 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z :=
    fun z => hasFDerivAt_apply (3 : Fin 4) z
  set g := fun z : Coord => z 3 * halfDeriv V 3 f z - f z
  have hg : ContDiffOn ℝ ∞ g S := ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.mul hk).sub hf
  have hdg : EqOn (fun z => z 3 * halfDeriv V 3 (halfDeriv V 3 f) z) (halfDeriv V 3 g) S :=
    fun z hz => by
    have h1 : HasFDerivWithinAt g _ S z :=
      ((hy z).hasFDerivWithinAt.mul
        ((hk z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt).sub
        ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    simp only [halfDeriv]
    rw [show fderivWithin ℝ g (V ∩ closedUpperPart) z = _ from h1.fderivWithin (hS z hz)]
    simp [S, halfDeriv]
  have hk2 := contDiffOn_halfDeriv h.isOpen hk 3
  have hdg' : ContDiffOn ℝ ∞ (fun z : Coord => z 3 * halfDeriv V 3 (halfDeriv V 3 f) z) S :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.mul hk2
  have h2 : IsConormal 1 V (halfDeriv V 3 g) :=
    (isConormal_one_of_contDiffOn h.isOpen hdg' fun z _ hz => by simp [hz]).congr h.isOpen
      fun z hz => hdg ⟨hz.1, upperPart_subset hz.2⟩
  intro n
  have h3 := isConormalUpTo_add_one_of_halfDeriv h.isOpen zero_le_one hg
    (fun z hz h0 => by simp [g, h0, f, h.height_eq_zero z hz h0]) h2 (n := n)
  rw [one_add_one_eq_two] at h3
  exact h3.congr h.isOpen fun z hz => by simp [g, f, conormalDeriv, halfDeriv_eq h.isOpen hz]

end IsBoundaryMap

/-- **Composition.**  A conormal function composed with a map that keeps the boundary is conormal
of the same order. -/
theorem IsConormal.comp (hT : IsBoundaryMap V V' T) {f : Coord → E} (hf : IsConormal a V' f) :
    IsConormal a V fun z => f (T z) := by
  have hV := hT.isOpen
  set s : Fin 4 → Coord → ℝ := fun ν z => if ν = 3 then T z 3 else 1
  have hc : ∀ μ ν, IsConormal 0 V
      fun z => conormalDeriv [μ] (fun w => T w ν) z * (s ν z)⁻¹ := fun μ ν => by
    by_cases hν : ν = 3
    · subst hν
      have := (hT.isConormal_height.deriv μ).smul hV hT.isConormal_inv_height
      rw [add_neg_cancel] at this
      exact this.congr hV fun z _ => by simp [s]
    · exact ((isConormal_of_contDiffOn hV (hT.contDiffOn_component ν)).deriv μ).congr hV
        fun z _ => by simp [s, hν]
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨fun z hz => ((hf 0).1 _ (hT.mapsTo_upperPart hz)).comp z
      (contDiffAt_of_contDiffOn_closedUpperPart hV hT.contDiffOn hz), fun l hl K hK hKV => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have hKc := hK.inter_right isClosed_closedUpperPart
    have hsub : K ∩ closedUpperPart ⊆ V ∩ closedUpperPart := fun z hz => ⟨hKV hz.1, hz.2⟩
    obtain ⟨C, hC⟩ := (hf 0).2 [] le_rfl _
      (hKc.image_of_continuousOn (hT.contDiffOn.continuousOn.mono hsub))
      (image_subset_iff.2 fun z hz => (hT.mapsTo (hsub hz)).1)
    obtain ⟨c, hc, hlow⟩ := hT.exists_le_height K hK hKV
    obtain ⟨B, hB⟩ := (hT.isConormal_height 0).2 [] le_rfl K hK hKV
    refine ⟨max C 0 * max ((max B c) ^ a) (c ^ a), fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hTz := (hT.mapsTo_upperPart ⟨hKV hz.1, hz.2⟩).2
    have h1 : T z 3 ≤ max B c * z 3 := by
      have := (le_abs_self _).trans (hB z hz)
      rw [Real.rpow_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le)
    have hle : T z 3 ^ a ≤ max ((max B c) ^ a) (c ^ a) * z 3 ^ a := by
      rcases le_total 0 a with ha | ha
      · refine (Real.rpow_le_rpow (le_of_lt hTz) h1 ha).trans ?_
        rw [Real.mul_rpow (le_max_of_le_right hc.le) hy.le]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · refine (Real.rpow_le_rpow_of_nonpos (mul_pos hc hy) (hlow z hz) ha).trans ?_
        rw [Real.mul_rpow hc.le hy.le]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    refine (hC (T z) ⟨mem_image_of_mem _ ⟨hz.1, upperPart_subset hz.2⟩, hTz⟩).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) hle (Real.rpow_nonneg (le_of_lt hTz) _) (le_max_right _ _)
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨(ih hf).of_le (Nat.zero_le _), fun μ => ?_⟩
    refine (IsConormalUpTo.sum hV Finset.univ fun ν _ => ((hc μ ν n).smul hV
      (ih (hf.deriv ν))).mono (zero_add a).ge).congr hV fun z hz => ?_
    have hTz := hT.mapsTo_upperPart hz
    have hTd : ∀ ν, DifferentiableAt ℝ (fun w => T w ν) z := fun ν =>
      (contDiffAt_of_contDiffOn_closedUpperPart hV (hT.contDiffOn_component ν) hz).differentiableAt
        (by simp)
    have hne : ∀ ν, s ν z ≠ 0 := fun ν => by
      simp only [s]; split_ifs
      exacts [(show 0 < T z 3 from hTz.2).ne', one_ne_zero]
    simp only [conormalDeriv]
    rw [fderiv_fun_comp z (((hf 0).1 _ hTz).differentiableAt (by simp))
      (differentiableAt_pi.2 hTd), ContinuousLinearMap.comp_apply,
      pi_eq_sum_univ' (fderiv ℝ T z (Pi.single μ 1)), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_smul, show (fderiv ℝ (fun w => T w ν) z) (Pi.single μ 1) =
      fderiv ℝ T z (Pi.single μ 1) ν from by
        rw [fderiv_pi hTd]; rfl,
      show (if ν = 3 then T z 3 else (1 : ℝ)) = s ν z from rfl, smul_smul]
    congr 1
    by_cases hμ : μ = 3 <;> simp [hμ, hne ν, mul_comm, mul_left_comm]

end KapustinWitten
