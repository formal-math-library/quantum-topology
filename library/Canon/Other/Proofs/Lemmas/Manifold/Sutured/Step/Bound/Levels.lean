import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.DoubleSum
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# The levels of a double sum

For narrow windows the levels `i + 1/2` of the level function of two transverse sheets are
transversal compact surfaces in the piece, empty for all but finitely many `i`, and their Euler
characteristics add up to those of the two sheets.

## Main definitions

* `Canon.Sutured.Piece.levelSlice`

## Main results

* `Canon.Sutured.Piece.IsLiftedPair.exists_width`
* `Canon.Sutured.Piece.exists_sum_levelSlice`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w r : ℝ}

/-- The points of the piece where the function is `i` and a half. -/
def levelSlice (P : Piece N) (U : N → ℝ) (i : ℤ) : Set N :=
  {x | 0 ≤ P.height x ∧ U x = i + 1 / 2}

theorem isCompact_levelSlice {U : N → ℝ} (hU : Continuous U) (i : ℤ) :
    IsCompact (P.levelSlice U i) :=
  P.isCompact_side.inter_right (isClosed_eq hU continuous_const)

theorem levelSlice_eq (U : N → ℝ) (i : ℤ) :
    P.levelSlice U i = {x | x ∈ univ ∧ 0 ≤ P.height x ∧ U x - (i + 1 / 2) = 0} := by
  simp [levelSlice, sub_eq_zero]

/-- The transversality of the levels. -/
def AreLevelsTransversal (P : Piece N) (U : N → ℝ) : Prop :=
  ∀ x ∈ P.side, ∀ i : ℤ, U x = i + 1 / 2 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x ≠ 0 ∧
    (P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (U y, P.height y)) x))

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- For narrow windows the levels are transversal and their union is the double sum. -/
theorem IsLiftedPair.exists_width (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) :
    ∃ w₀ > (0 : ℝ), w₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 w₀,
      P.AreLevelsTransversal (levelFun w v φ ψ) := by
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  obtain ⟨hsurj, -⟩ := hbox r ⟨hr, le_rfl⟩
  refine ⟨r, hr, hr4, fun w ⟨hw, hwr⟩ x hx i hU => ?_⟩
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  obtain ⟨A, B, -, -, hdU, hcase⟩ := hd.mfderiv_levelFun_cases hw hw4 hx hU
  have hh := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  have hUd := ((hd.contMDiff_levelFun hw hw4) x).mdifferentiableAt (n := ∞) (by simp)
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFun w v φ ψ) x
  set H : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
  set α : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x
  set β : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x
  have hLe : ∀ u, L u = A * α u - B * β u := hdU
  -- it is enough to move the level function, on the edge keeping the height where one likes
  suffices key : (∃ u, L u = 1) ∧ (P.height x = 0 → ∀ t : ℝ, ∀ s : ℝ, ∃ u, L u = t ∧ H u = s) by
    obtain ⟨⟨u, hu⟩, h2⟩ := key
    refine ⟨fun h0 => ?_, fun h0 p => ?_⟩
    · have hu' : L u = (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u := DFunLike.congr_fun h0 u
      simp [hu] at hu'
    · obtain ⟨z, hz, hz'⟩ := h2 h0 (show ℝ × ℝ from p).1 (show ℝ × ℝ from p).2
      exact ⟨z, (mfderiv_pair_apply hUd hh z).trans (Prod.ext hz hz')⟩
  -- one sheet alone
  have hone : ∀ {χ : N → ℂ}, P.IsSheet χ → χ x = 1 → ∀ c : ℝ, c ≠ 0 →
      (∀ u, L u = c * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (χ y)) x u)) →
      (∃ u, L u = 1) ∧ (P.height x = 0 → ∀ t : ℝ, ∀ s : ℝ, ∃ u, L u = t ∧ H u = s) := by
    intro χ hχ h1 c hc hL
    set I : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (χ y).im) x
    have hi := (Complex.imCLM.hasFDerivAt (x := χ x)).hasMFDerivAt.comp x
      ((hχ.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    have ht : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (χ y)) x ((2 * π)⁻¹ • I) := by
      refine ((h1 ▸ hasFDerivAt_turn_one).hasMFDerivAt.comp x
        ((hχ.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv ?_
      rw [show I = _ from hi.mfderiv]
      rfl
    have hLI : ∀ u, L u = c * (2 * π)⁻¹ * I u := fun u => by
      rw [hL u, ht.mfderiv]
      show c * ((2 * π)⁻¹ * I u) = _
      ring
    have hk : c * (2 * π)⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero Real.two_pi_pos.ne')
    refine ⟨?_, fun h0 t s => ?_⟩
    · obtain ⟨u, hu⟩ : ∃ u, I u = (c * (2 * π)⁻¹)⁻¹ :=
        surjective_mfderiv_of_ne_zero (hχ.regular x hx h1) _
      exact ⟨u, by rw [hLI, hu, mul_inv_cancel₀ hk]⟩
    · obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height y, (χ y).im)) x u : ℝ × ℝ) = (s, t * (c * (2 * π)⁻¹)⁻¹) :=
        hχ.transverse x h0 h1 _
      have h2 := (mfderiv_pair_apply hh (hχ.contMDiff_im.mdifferentiableAt (by simp))
        u).symm.trans hu
      obtain ⟨h21, h22⟩ := Prod.ext_iff.1 h2
      refine ⟨u, ?_, h21⟩
      rw [hLI, show I u = _ from h22]
      field_simp
  rcases hcase with ⟨h1, h2, hA, hB⟩ | ⟨h1, -, hA, rfl⟩ | ⟨h1, -, rfl, hB⟩
  · have hxb : x ∈ P.crossBox φ ψ r := ⟨hx, h1.trans hwr, h2.trans hwr⟩
    have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x ∧
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x := by
      have hs : ∀ {χ : N → ℂ}, P.IsSheet χ → |turn (χ x)| < w →
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (χ y)) x := fun {χ} hχ ht => by
        refine ((contDiffAt_turn (Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, fun h => ?_⟩
          )).contMDiffAt.comp x (hχ.contMDiff x)).mdifferentiableAt (by simp)
        · rw [turn, h, abs_of_pos (by positivity)] at ht
          have : π / (2 * π) = 1 / 2 := by field_simp
          linarith
        · simpa [h] using hχ.norm_eq_one x hx
      exact ⟨hs hp.isSheet_left h1, hs hp.isSheet_right h2⟩
    have hp2 : ∀ u, (show ℝ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (turn (φ y), turn (ψ y))) x u) = (α u, β u) := mfderiv_pair_apply hG.1 hG.2
    refine ⟨?_, fun h0 t s => ?_⟩
    · obtain ⟨u, hu⟩ := (hsurj x hxb).1 (A⁻¹, (0 : ℝ))
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 ((hp2 u).symm.trans hu)
      refine ⟨u, (hLe u).trans ?_⟩
      rw [show α u = _ from ha, show β u = _ from hb, mul_zero, sub_zero,
        mul_inv_cancel₀ hA.ne']
    · obtain ⟨u, hu⟩ := (hsurj x hxb).2 h0 ((t * A⁻¹, (0 : ℝ)), s)
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1
        ((mfderiv_pair_apply (hG.1.prodMk_space hG.2) hh u).symm.trans hu)
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 ((hp2 u).symm.trans h3)
      refine ⟨u, (hLe u).trans ?_, h4⟩
      rw [show α u = _ from ha, show β u = _ from hb, mul_zero, sub_zero, mul_comm t,
        mul_inv_cancel_left₀ hA.ne']
  · exact hone hp.isSheet_left h1 A hA.ne' fun u => by rw [hLe u, zero_mul, sub_zero]; rfl
  · exact hone hp.isSheet_right h1 (-B) (neg_ne_zero.2 hB.ne') fun u => by
      rw [hLe u, zero_mul, zero_sub, neg_mul]; rfl

variable [SigmaCompactSpace N]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Transversal levels are regular levels of the shifted function, transversal to the edge. -/
theorem AreLevelsTransversal.slice_regular {U : N → ℝ} (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U)
    (ht : P.AreLevelsTransversal U) (i : ℤ) {x : N} (hx : x ∈ P.levelSlice U i) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => U y - (i + 1 / 2)) x ≠ 0 ∧ (P.height x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (U y - (i + 1 / 2), P.height y)) x)) := by
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => U y - (i + 1 / 2)) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x :=
    (((hU x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const ((i : ℝ) + 1 / 2) x)).mfderiv.trans (sub_zero _)
  refine ⟨by rw [hd]; exact (ht x hx.1 i hx.2).1, fun h0 p => ?_⟩
  obtain ⟨z, hz⟩ := (ht x hx.1 i hx.2).2 h0 p
  refine ⟨z, (mfderiv_pair_apply (((hU.sub contMDiff_const) x).mdifferentiableAt (by simp))
    ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) z).trans ?_⟩
  rw [hd]
  exact (mfderiv_pair_apply ((hU x).mdifferentiableAt (by simp))
    ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) z).symm.trans hz

/-- A component of a transversal slice has an Euler characteristic at most two, at most one when it
meets the edge; off the edge it is not positive unless it is a sphere. -/
theorem exists_hasEulerChar_component_levelSlice (hN : IsOrientableManifold 3 N) {U : N → ℝ}
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U) (i : ℤ)
    (x : P.levelSlice U i) :
    ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ 2 ∧
      ((∃ y ∈ connectedComponent x, P.height y.1 = 0) → χ ≤ 1) ∧
      ((∀ y ∈ connectedComponent x, P.height y.1 ≠ 0) →
        IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → χ ≤ 0) :=
  exists_hasEulerChar_component_levelPart hN P.isCompactSide (hU.sub contMDiff_const) isOpen_univ
    (levelSlice_eq U i) (isCompact_levelSlice hU.continuous i)
    (fun _ hy => (ht.slice_regular hU i hy).1) (fun _ hy => (ht.slice_regular hU i hy).2) x

/-- A transversal slice has finitely many components and an Euler characteristic. -/
theorem exists_hasEulerChar_levelSlice (hN : IsOrientableManifold 3 N) {U : N → ℝ}
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U) (i : ℤ) :
    (range (connectedComponent : P.levelSlice U i → Set (P.levelSlice U i))).Finite ∧
      ∃ χ, HasEulerChar ↥(P.levelSlice U i) χ := by
  obtain ⟨hfin, χ, hχ, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide
    (hU.sub contMDiff_const) isOpen_univ (levelSlice_eq U i) (isCompact_levelSlice hU.continuous i)
    (fun _ hy => (ht.slice_regular hU i hy).1) (fun _ hy => (ht.slice_regular hU i hy).2)
  exact ⟨hfin, χ, hχ⟩

/-- The Euler characteristics of the slices add up to that of all of them. -/
theorem exists_sum_levelSlice (hN : IsOrientableManifold 3 N) {U : N → ℝ}
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U) :
    ∃ m : ℕ, (∀ i : ℤ, (P.levelSlice U i).Nonempty → i ∈ Finset.Icc (-m : ℤ) m) ∧
      ∀ s : Finset ℤ, Finset.Icc (-m : ℤ) m ⊆ s → ∃ χ : ℤ → ℤ,
        (∀ i, HasEulerChar ↥(P.levelSlice U i) (χ i)) ∧
        HasEulerChar ↥{x | 0 ≤ P.height x ∧ ∃ i : ℤ, U x = i + 1 / 2} (∑ i ∈ s, χ i) := by
  choose χ hχ using fun i => (exists_hasEulerChar_levelSlice hN hU ht i).2
  obtain ⟨B, hB⟩ := P.isCompact_side.exists_bound_of_continuousOn hU.continuous.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_ge (B + 1)
  have hmem : ∀ i : ℤ, (P.levelSlice U i).Nonempty → i ∈ Finset.Icc (-m : ℤ) m := by
    rintro i ⟨x, hx, hi⟩
    have h := hB x hx
    rw [Real.norm_eq_abs, hi, abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (show (-(m : ℝ)) ≤ (i : ℝ) by linarith [h.1])
    · exact_mod_cast (show (i : ℝ) ≤ (m : ℝ) by linarith [h.2])
  refine ⟨m, hmem, fun s hs => ⟨χ, hχ, ?_⟩⟩
  set L : Set N := {x | 0 ≤ P.height x ∧ ∃ i : ℤ, U x = i + 1 / 2}
  let A : ℤ → Set L := fun i => {x | |U x - (i + 1 / 2)| < 1 / 2}
  have hA : ∀ i, IsOpen (A i) := fun i =>
    isOpen_lt ((hU.continuous.comp continuous_subtype_val).sub
      continuous_const).abs
      continuous_const
  have hAi : ∀ {i : ℤ} {x : L}, x ∈ A i ↔ U x = i + 1 / 2 := fun {i x} => by
    obtain ⟨j, hj⟩ := x.2.2
    show |U x - (i + 1 / 2)| < 1 / 2 ↔ _
    refine ⟨fun h => ?_, fun h => by rw [h, sub_self, abs_zero]; norm_num⟩
    rw [hj, add_sub_add_right_eq_sub, ← Int.cast_sub, ← Int.cast_abs] at h
    have : |j - i| < 1 := Int.cast_lt.1 (h.trans (by norm_num))
    rw [hj, show j = i from sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
  have hsum := HasEulerChar.iUnion_sum A hA s (fun i _ j _ hij => disjoint_left.2 fun x hxi hxj =>
    hij (by exact_mod_cast add_right_cancel ((hAi.1 hxi).symm.trans (hAi.1 hxj)))) χ fun i _ =>
    (hχ i).of_homeomorph {
      toFun := fun x => ⟨⟨x.1, x.2.1, i, x.2.2⟩, hAi.2 x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2.1, hAi.1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine hsum.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall fun x => ?_)).trans
    (Homeomorph.Set.univ L))
  obtain ⟨i, hi⟩ := x.2.2
  exact mem_iUnion₂.2 ⟨i, hs (hmem i ⟨x, x.2.1, hi⟩), hAi.2 hi⟩

end Canon.Sutured.Piece
