/-
Bounds on derivatives by powers of the height.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds by powers of the height

On an open set `O` where `0 < y ≤ 1` a function is height bounded of weight `s` up to order `m`
when its derivatives of order `k ≤ m` are `O(y^(s-k))`.  The classes are closed under sums,
bilinear maps, where the weights add, and composition with smooth maps at weight zero, and a
bound of order `m + 1` is one of order zero and one of order `m` and weight `s - 1` for the
derivative.

## Main definitions

* `KapustinWitten.StatementNotions.IsHeightBounded`: the bounds.

## Main results

* `KapustinWitten.StatementNotions.IsHeightBounded.succ`: the step in the order.
* `KapustinWitten.StatementNotions.IsHeightBounded.comp_smooth`: composition.
* `KapustinWitten.StatementNotions.norm_partialDeriv_le`: the bounds on partial derivatives.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {O : Set Coord}

/-- The derivatives of order at most `m` of a smooth function on `O` are `O(y^(s-k))`. -/
def IsHeightBounded (m : ℕ) (s : ℝ) (O : Set Coord) (f : Coord → E) : Prop :=
  ContDiffOn ℝ ∞ f O ∧ ∀ k ≤ m, ∃ C : ℝ, ∀ z ∈ O,
    ‖iteratedFDerivWithin ℝ k f O z‖ ≤ C * z 3 ^ (s - k)

/-- An open set in the slab `0 < y ≤ 1`. -/
structure IsSlab (O : Set Coord) : Prop where
  isOpen : IsOpen O
  pos : ∀ z ∈ O, 0 < z 3
  le_one : ∀ z ∈ O, z 3 ≤ 1

namespace IsHeightBounded

variable {m : ℕ} {s s' : ℝ} {f g : Coord → E}

/-- Functions equal on the set have the same bounds. -/
theorem congr (hf : IsHeightBounded m s O f) (h : EqOn f g O) : IsHeightBounded m s O g := by
  refine ⟨hf.1.congr fun z hz => (h hz).symm, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k hk
  exact ⟨C, fun z hz => by
    rw [iteratedFDerivWithin_congr (fun w hw => (h hw).symm) hz]; exact hC z hz⟩

/-- A smaller weight. -/
theorem mono (hO : IsSlab O) (hf : IsHeightBounded m s O f) (h : s' ≤ s) :
    IsHeightBounded m s' O f :=
  ⟨hf.1, fun k hk => by
    obtain ⟨C, hC⟩ := hf.2 k hk
    exact ⟨max C 0, fun z hz => (hC z hz).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge (hO.pos z hz) (hO.le_one z hz) (by linarith))
      (Real.rpow_nonneg (hO.pos z hz).le _) (le_max_right _ _))⟩⟩

/-- The bound of the values. -/
theorem exists_norm_le (hf : IsHeightBounded m s O f) :
    ∃ C : ℝ, ∀ z ∈ O, ‖f z‖ ≤ C * z 3 ^ s := by
  obtain ⟨C, hC⟩ := hf.2 0 (Nat.zero_le m)
  exact ⟨C, fun z hz => by simpa using hC z hz⟩

/-- A bound of the values is one of order zero. -/
theorem of_norm_le (hf : ContDiffOn ℝ ∞ f O) {C : ℝ} (h : ∀ z ∈ O, ‖f z‖ ≤ C * z 3 ^ s) :
    IsHeightBounded 0 s O f :=
  ⟨hf, fun k hk => ⟨C, fun z hz => by
    obtain rfl := Nat.le_zero.1 hk
    simpa using h z hz⟩⟩

/-- Sums. -/
theorem add (hO : IsSlab O) (hf : IsHeightBounded m s O f) (hg : IsHeightBounded m s O g) :
    IsHeightBounded m s O fun z => f z + g z := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k hk
  obtain ⟨C', hC'⟩ := hg.2 k hk
  refine ⟨C + C', fun z hz => ?_⟩
  rw [show (fun w => f w + g w) = f + g from rfl, iteratedFDerivWithin_add_apply
    ((hf.1 z hz).of_le (by exact_mod_cast le_top)) ((hg.1 z hz).of_le (by exact_mod_cast le_top))
    hO.isOpen.uniqueDiffOn hz, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC z hz) (hC' z hz))

/-- A linear image. -/
theorem clm (hO : IsSlab O) (L : E →L[ℝ] F) (hf : IsHeightBounded m s O f) :
    IsHeightBounded m s O fun z => L (f z) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k hk
  exact ⟨‖L‖ * C, fun z hz => ((L.norm_iteratedFDerivWithin_comp_left (hf.1 z hz)
    hO.isOpen.uniqueDiffOn hz (by exact_mod_cast le_top)).trans
      (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _))).trans_eq (by ring)⟩

/-- The zero function. -/
theorem zero (m : ℕ) (s : ℝ) (O : Set Coord) : IsHeightBounded m s O fun _ => (0 : E) :=
  ⟨contDiffOn_const, fun k _ => ⟨0, fun z _ => by simp⟩⟩

/-- Finite sums. -/
theorem sum (hO : IsSlab O) {ι : Type*} (t : Finset ι) {f : ι → Coord → E}
    (h : ∀ i ∈ t, IsHeightBounded m s O (f i)) :
    IsHeightBounded m s O fun z => ∑ i ∈ t, f i z := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero (E := E) m s O
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hO
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Bilinear images: the weights add. -/
theorem bilinear (hO : IsSlab O) (B : E →L[ℝ] F →L[ℝ] H) (hf : IsHeightBounded m s O f)
    {g : Coord → F} (hg : IsHeightBounded m s' O g) :
    IsHeightBounded m (s + s') O fun z => B (f z) (g z) := by
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, fun k hk => ?_⟩
  choose! C hC using hf.2
  choose! C' hC' using hg.2
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (k + 1), k.choose i * |C i| * |C' (k - i)|, fun z hz => ?_⟩
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear (N := ∞) hf.1 hg.1
    hO.isOpen.uniqueDiffOn hz (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) B.opNorm_nonneg
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hy := hO.pos z hz
  calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f O z‖ * ‖iteratedFDerivWithin ℝ (k - i) g O z‖
      ≤ k.choose i * (|C i| * z 3 ^ (s - i)) * (|C' (k - i)| * z 3 ^ (s' - (k - i : ℕ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ((hC i (hik.trans hk) z hz).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hy.le _)))
            (Nat.cast_nonneg _))
          ((hC' (k - i) ((Nat.sub_le k i).trans hk) z hz).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hy.le _)))
          (norm_nonneg _) (by positivity)
    _ = k.choose i * |C i| * |C' (k - i)| * z 3 ^ (s + s' - k) := by
        rw [show s + s' - k = (s - i) + (s' - (k - i : ℕ)) by rw [Nat.cast_sub hik]; ring,
          Real.rpow_add hy]
        ring

/-- Smooth functions with bounded derivatives have weight zero. -/
theorem of_contDiffOn (hO : IsSlab O) {U K : Set Coord} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hOK : O ⊆ K) (hf : ContDiffOn ℝ ∞ f U) : IsHeightBounded m 0 O f := by
  refine ⟨hf.mono (hOK.trans hKU), fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hU.uniqueDiffOn).mono hKU)
  refine ⟨C, fun z hz => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen k hO.isOpen hz,
    ← iteratedFDerivWithin_of_isOpen k hU (hKU (hOK hz))]
  exact (hC z (hOK hz)).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hC z (hOK hz)))
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hO.pos z hz) (hO.le_one z hz) (by simp)))

/-- The bounds from those of the derivative. -/
theorem succ_of_fderivWithin (hO : IsSlab O) (h0 : IsHeightBounded 0 s O f)
    (h : IsHeightBounded m (s - 1) O (fderivWithin ℝ f O)) : IsHeightBounded (m + 1) s O f := by
  refine ⟨h0.1, fun k hk => ?_⟩
  cases k with
  | zero => exact h0.2 0 le_rfl
  | succ k =>
    obtain ⟨C, hC⟩ := h.2 k (Nat.succ_le_succ_iff.1 hk)
    refine ⟨C, fun z hz => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin hO.isOpen.uniqueDiffOn hz,
      show s - ((k + 1 : ℕ) : ℝ) = s - 1 - k by push_cast; ring]
    exact hC z hz

/-- **The bounds from those of the partial derivatives.** -/
theorem succ (hO : IsSlab O) (h0 : IsHeightBounded 0 s O f) {f' : Fin 4 → Coord → E}
    (hd : ∀ μ, ∀ z ∈ O, fderiv ℝ f z (Pi.single μ 1) = f' μ z)
    (h : ∀ μ, IsHeightBounded m (s - 1) O (f' μ)) : IsHeightBounded (m + 1) s O f := by
  refine h0.succ_of_fderivWithin hO ((sum hO Finset.univ fun μ _ =>
    (h μ).clm hO (ContinuousLinearMap.smulRightL ℝ Coord E
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ))).congr fun z hz => ?_)
  rw [fderivWithin_of_isOpen hO.isOpen hz]
  ext v
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [show Pi.single μ (v μ) = v μ • Pi.single μ (1 : ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, hd μ z hz]
  simp

/-- The derivative loses one weight and one order. -/
theorem fderiv_apply (hO : IsSlab O) (hf : IsHeightBounded (m + 1) s O f) (v : Coord) :
    IsHeightBounded m (s - 1) O fun z => fderiv ℝ f z v := by
  have h : IsHeightBounded m (s - 1) O (fderivWithin ℝ f O) := by
    refine ⟨hf.1.fderivWithin hO.isOpen.uniqueDiffOn le_rfl, fun k hk => ?_⟩
    obtain ⟨C, hC⟩ := hf.2 (k + 1) (by omega)
    refine ⟨C, fun z hz => ?_⟩
    rw [norm_iteratedFDerivWithin_fderivWithin hO.isOpen.uniqueDiffOn hz,
      show s - 1 - (k : ℝ) = s - (k + 1 : ℕ) by push_cast; ring]
    exact hC z hz
  exact (h.clm hO (ContinuousLinearMap.apply ℝ E v)).congr fun z hz => by
    simp [fderivWithin_of_isOpen hO.isOpen hz]

/-- **Composition with a smooth map** at weight zero. -/
theorem comp_smooth (hO : IsSlab O) (hf : IsHeightBounded m 0 O f) {U K : Set E} {R : E → F}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hR : ContDiffOn ℝ ∞ R U)
    (hfK : MapsTo f O K) : IsHeightBounded m 0 O fun z => R (f z) := by
  refine ⟨hR.comp hf.1 fun z hz => hKU (hfK hz), fun k hk => ?_⟩
  choose! C hC using hf.2
  have hb : ∀ i, ∃ B, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i R U x‖ ≤ B := fun i =>
    hK.exists_bound_of_continuousOn ((hR.continuousOn_iteratedFDerivWithin (m := i)
      (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKU)
  choose B hB using hb
  set D := 1 + ∑ i ∈ Finset.range (k + 1), |C i|
  refine ⟨k.factorial * (∑ i ∈ Finset.range (k + 1), |B i|) * D ^ k, fun z hz => ?_⟩
  have hy := hO.pos z hz
  have hD : ∀ i, i ≤ k → |C i| ≤ D := fun i hi => by
    have := Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine (norm_iteratedFDerivWithin_comp_le (N := ∞) hR hf.1 (by exact_mod_cast le_top)
    hU.uniqueDiffOn hO.isOpen.uniqueDiffOn (fun w hw => hKU (hfK hw)) hz
    (C := ∑ i ∈ Finset.range (k + 1), |B i|) (D := D * (z 3)⁻¹) (fun i hi => ?_)
    fun i hi hi' => ?_).trans_eq ?_
  · exact ((hB i _ (hfK hz)).trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun i => |B i|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  · refine (hC i (hi'.trans hk) z hz).trans ?_
    rw [mul_pow, zero_sub, Real.rpow_neg hy.le, Real.rpow_natCast, inv_pow]
    exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans (hD i hi')).trans
      (le_self_pow₀ hD1 (by omega))) (by positivity)
  · rw [mul_pow, zero_sub, Real.rpow_neg hy.le, Real.rpow_natCast, inv_pow]
    ring

end IsHeightBounded

/-- The inverse of the height has weight minus one. -/
theorem isHeightBounded_inv_height (hO : IsSlab O) :
    ∀ m, IsHeightBounded m (-1) O fun z : Coord => (z 3)⁻¹ := by
  have h0 : IsHeightBounded 0 (-1) O fun z : Coord => (z 3)⁻¹ :=
    .of_norm_le ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => (hO.pos z hz).ne')
      (C := 1) fun z hz => by
        rw [one_mul, Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hO.pos z hz))]
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    refine h0.succ hO (f' := fun μ z => if μ = 3 then -((z 3)⁻¹ * (z 3)⁻¹) else 0)
      (fun μ z hz => ?_) fun μ => ?_
    · have h := ((hasDerivAt_inv (hO.pos z hz).ne').comp_hasFDerivAt z
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (3 : Fin 4) z)).fderiv
      rw [show (fun w : Coord => (w 3)⁻¹) = Inv.inv ∘ fun w => w 3 from rfl, h]
      obtain rfl | hμ := eq_or_ne μ 3
      · simp [sq]
      · simp [hμ]
    · obtain rfl | hμ := eq_or_ne μ 3
      · simp only [if_pos]
        rw [show (-1 : ℝ) - 1 = -1 + -1 by norm_num]
        exact (ih.bilinear hO (-ContinuousLinearMap.mul ℝ ℝ) ih).congr fun z _ => by simp
      · simp only [if_neg hμ]
        exact .zero _ _ _

/-- The partial derivatives are bounded by the derivatives of their order. -/
theorem norm_partialDeriv_le (hO : IsOpen O) {f : Coord → E} (hf : ContDiffOn ℝ ∞ f O) :
    ∀ (l : List (Fin 4)) (j : ℕ), ContDiffOn ℝ ∞ (partialDeriv l f) O ∧ ∀ z ∈ O,
      ‖iteratedFDerivWithin ℝ j (partialDeriv l f) O z‖ ≤
        ‖iteratedFDerivWithin ℝ (j + l.length) f O z‖
  | [], j => ⟨hf, fun z _ => by simp [partialDeriv]⟩
  | μ :: l, j => by
    obtain ⟨hs, hb⟩ := norm_partialDeriv_le hO hf l (j + 1)
    have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (partialDeriv l f) O) O :=
      hs.fderivWithin hO.uniqueDiffOn le_rfl
    have heq : EqOn (partialDeriv (μ :: l) f)
        (fun z => fderivWithin ℝ (partialDeriv l f) O z (Pi.single μ 1)) O := fun z hz => by
      simp [partialDeriv, fderivWithin_of_isOpen hO hz]
    refine ⟨(hd.clm_apply contDiffOn_const).congr heq, fun z hz => ?_⟩
    rw [iteratedFDerivWithin_congr heq hz]
    refine (norm_iteratedFDerivWithin_clm_apply_const (hd z hz) hO.uniqueDiffOn hz
      (by exact_mod_cast le_top)).trans ?_
    rw [Pi.norm_single, norm_one, one_mul,
      norm_iteratedFDerivWithin_fderivWithin hO.uniqueDiffOn hz]
    rw [List.length_cons, show j + (l.length + 1) = j + 1 + l.length by omega]
    exact hb z hz

end KapustinWitten.StatementNotions

end
