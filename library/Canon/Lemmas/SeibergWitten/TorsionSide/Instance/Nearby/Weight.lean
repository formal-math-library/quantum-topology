/-
The weights of the moves to nearby classes.
-/
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftWeight
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The moves to nearby classes

Let a class be near that of a datum.  Cut off where the form of the class of the datum is near one
on the field, the difference of the forms gives a weight, and the frame moved by it takes the new
form to the field on the ends.  The weight and its derivatives are bounded by the distance of the
classes.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_bound_of_eq_zero`: functions vanishing
  on the ends are bounded.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_cutoff`: the cut-off.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_shift`: the moves, with their bounds.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Manifold Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- A continuous function vanishing on the ends is bounded. -/
theorem exists_bound_of_eq_zero {g : P.carrier → ℝ} (hg : Continuous g)
    (h : ∀ x, 0 < d.exhaustion x → g x = 0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |g x| ≤ B := by
  obtain ⟨B, hB⟩ := ((d.isCompact_le 0).image hg.abs).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : d.exhaustion x ≤ 0
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · rw [h x (not_le.1 hx), abs_zero]
    exact le_max_right _ _

/-- The form combining the circle maps with given coefficients, in the frame. -/
def combinedForm (c : Fin n → ℝ) (x : P.carrier) : Fin 3 → ℝ :=
  fun i => ∑ j, c j * angularForm (𝓡 3) (d.circleMap j) x (fun _ => d.frame i x)

theorem contMDiff_combinedForm (c : Fin n → ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (d.combinedForm c) :=
  contMDiff_pi_space.2 fun i => contMDiff_finsetSum fun j _ =>
    contMDiff_const.mul (contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j) i)

/-- On the ends the form of the class of the datum is one on the field. -/
theorem dotProduct_combinedForm {x : P.carrier} (hx : 0 < d.exhaustion x) :
    direction d.isFrame d.endField x ⬝ᵥ d.combinedForm d.periods x = 1 := by
  rw [← d.isRotatedFlatRegion.sum_direction_sq x hx, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by
    rw [combinedForm, d.angularForm_eq x hx i, sq]

theorem contMDiff_dotProduct_combinedForm (c : Fin n → ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => direction d.isFrame d.endField x ⬝ᵥ d.combinedForm c x := by
  simp only [dotProduct]
  exact contMDiff_finsetSum fun i _ =>
    (contMDiff_pi_space.1 d.contMDiff_direction_endField i).mul
      (contMDiff_pi_space.1 (d.contMDiff_combinedForm c) i)

/-- **The cut-off**: one on the ends and zero where the form of the class is less than a half on
the field. -/
theorem exists_cutoff : ∃ ρ : P.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ ∧
    (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, 0 < d.exhaustion x → ρ x = 1) ∧
    ∀ x, ρ x ≠ 0 → 1 / 2 ≤ direction d.isFrame d.endField x ⬝ᵥ d.combinedForm d.periods x := by
  set g : P.carrier → ℝ := fun x =>
    direction d.isFrame d.endField x ⬝ᵥ d.combinedForm d.periods x
  have hg : Continuous g := (d.contMDiff_dotProduct_combinedForm d.periods).continuous
  have hs : closure {x | 0 < d.exhaustion x} ⊆ {x | g x = 1} :=
    closure_minimal (fun x hx => d.dotProduct_combinedForm hx) (isClosed_eq hg continuous_const)
  have hd : Disjoint {x | g x ≤ 1 / 2} (closure {x | 0 < d.exhaustion x}) :=
    Set.disjoint_left.2 fun x hx hx' => by
      have h1 : g x = 1 := hs hx'
      have h2 : g x ≤ 1 / 2 := hx
      linarith
  obtain ⟨ρ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    (isClosed_le hg continuous_const) isClosed_closure hd
  refine ⟨ρ, ρ.contMDiff, h01, fun x hx => h1 (subset_closure hx), fun x hx => ?_⟩
  by_contra h
  exact hx (h0 (le_of_lt (not_le.1 h)))

/-- The forms of a class are bounded by it, with their derivatives. -/
theorem exists_bound_combinedForm : ∃ B : ℝ, 0 ≤ B ∧ ∀ c x i,
    |d.combinedForm c x i| ≤ B * ‖c‖ ∧
      ∀ k, |frameDeriv d.frame k (fun y => d.combinedForm c y i) x| ≤ B * ‖c‖ := by
  obtain ⟨B, hB⟩ := d.exists_bound_angularForm
  refine ⟨n * |B|, by positivity, fun c x i => ⟨?_, fun k => ?_⟩⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
      (le_of_eq (by simp; ring : ∑ _j : Fin n, ‖c‖ * |B| = n * |B| * ‖c‖)))
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm c j) ((hB x j i).1.trans (le_abs_self _)) (abs_nonneg _)
      (norm_nonneg _)
  · have hd : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ)
        (fun y => angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame i y)) x := fun j =>
      (contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j) i).mdifferentiableAt
        (by simp)
    have e : frameDeriv d.frame k (fun y => d.combinedForm c y i) x = ∑ j, c j *
        frameDeriv d.frame k
          (fun y => angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame i y)) x := by
      simp only [combinedForm]
      rw [frameDeriv_finsetSum d.frame k Finset.univ
        (f := fun j y => c j * angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame i y))
        fun j _ => mdifferentiableAt_const.mul (hd j)]
      exact Finset.sum_congr rfl fun j _ =>
        frameDeriv_clm_apply d.frame k (ContinuousLinearMap.mul ℝ ℝ (c j)) (hd j)
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
      (le_of_eq (by simp; ring : ∑ _j : Fin n, ‖c‖ * |B| = n * |B| * ‖c‖)))
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm c j) (((hB x j i).2 k).trans (le_abs_self _))
      (abs_nonneg _) (norm_nonneg _)

/-- The remainders of the Weitzenböck formula of the frames moved by the weights of small classes
are bounded in common on the compact part: the weights form a smooth family in the class. -/
theorem exists_bound_spinorRemainder_shiftWeight {ρ : P.carrier → ℝ}
    (hρs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ) (hρ01 : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (hρθ : ∀ x, ρ x ≠ 0 →
      1 / 2 ≤ direction d.isFrame d.endField x ⬝ᵥ d.combinedForm d.periods x) :
    ∃ δ K : ℝ, 0 < δ ∧ ∀ c : Fin n → ℝ, ‖c‖ ≤ δ →
      ∀ he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (shiftFrame d.isFrame d.endField (shiftWeight (direction d.isFrame d.endField)
          (d.combinedForm d.periods) ρ (d.combinedForm c))) univ,
      ∀ y, d.exhaustion y ≤ 0 → ∀ k, ‖spinorRemainder he' d.endField k y‖ ≤ K := by
  obtain ⟨A, hA0, hA⟩ := d.exists_bound_combinedForm
  set δ := 1 / (12 * (A + 1))
  have hδ : 0 < δ := by positivity
  set v := direction d.isFrame d.endField
  set θ := d.combinedForm d.periods
  set c : (Fin n → ℝ) → Fin n → ℝ := fun t j => δ * Real.sin (t j)
  have hc : ∀ t, A * ‖c t‖ ≤ 1 / 12 := fun t => by
    have h : ‖c t‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ.le).2 fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
    refine (mul_le_mul_of_nonneg_left h hA0).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hn1 : ∀ y i, |v y i| ≤ 1 := fun y i =>
    (norm_le_pi_norm (v y) i).trans (norm_direction_le_one d.isFrame d.endField y)
  have hL : ∀ t y, |v y ⬝ᵥ d.combinedForm (c t) y| ≤ 1 / 4 := fun t y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_of_eq (by norm_num : ∑ _i : Fin 3, (1 / 12 : ℝ) = 1 / 4)))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hn1 y i)).trans ((hA _ y i).1.trans (hc t))
  set w := fun t => shiftWeight v θ ρ (d.combinedForm (c t))
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := d.contMDiff_direction_endField
  have hpos : ∀ t y, 0 < 1 + v y ⬝ᵥ w t y := fun t y =>
    one_add_dotProduct_shiftWeight_pos (hρ01 y) (hρθ y) (hL t y)
  have he : ∀ t, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (shiftFrame d.isFrame d.endField (w t)) univ := fun t =>
    isLocalFrameOn_shiftFrame hv (contMDiff_shiftWeight hv (d.contMDiff_combinedForm _) hρs
      (d.contMDiff_combinedForm _) hρ01 hρθ (hL t)) (hpos t)
  have hfam : ∀ {g : P.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g →
      ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : (Fin n → ℝ) × P.carrier => g p.2 :=
    fun hg => contMDiff_family_of_point hg
  have hLs : ∀ i, ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (Fin n → ℝ) × P.carrier => d.combinedForm (c p.1) p.2 i := fun i =>
    contMDiff_finsetSum fun j _ => (contMDiff_const.mul (Real.contDiff_sin.contMDiff.comp
      ((contMDiff_pi_space.1 contMDiff_id j).comp contMDiff_fst))).mul
        (hfam (contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j) i))
  have hdot : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (Fin n → ℝ) × P.carrier => v p.2 ⬝ᵥ d.combinedForm (c p.1) p.2 := by
    simp only [dotProduct]
    exact contMDiff_finsetSum fun i _ => (hfam (contMDiff_pi_space.1 hv i)).mul (hLs i)
  have hw : ∀ i, ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (Fin n → ℝ) × P.carrier => w p.1 p.2 i := fun i => by
    have hden : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : (Fin n → ℝ) × P.carrier =>
        1 + ρ p.2 * (v p.2 ⬝ᵥ θ p.2 + v p.2 ⬝ᵥ d.combinedForm (c p.1) p.2 - 1) :=
      contMDiff_const.add ((hfam hρs).mul
      (((hfam (d.contMDiff_dotProduct_combinedForm d.periods)).add hdot).sub contMDiff_const))
    exact ((hfam hρs).div₀ hden fun p => by
      linarith [le_shiftDenominator (hρ01 p.2) (hρθ p.2) (hL p.1 p.2)]).neg.mul (hLs i)
  have hR : ∀ k, Continuous fun p : (Fin n → ℝ) × P.carrier =>
      ‖spinorRemainder (he p.1) d.endField k p.2‖ := fun k => by
    refine Continuous.norm (f := fun p : (Fin n → ℝ) × P.carrier =>
      spinorRemainder (he p.1) d.endField k p.2) (continuous_spinorRemainder_family d.isFrame he
        (fun i j => ?_) (u := fun _ => d.endField) ?_ k :)
    · simp only [frameMatrix_shiftFrame, shiftMatrix_apply]
      exact contMDiff_const.add ((hw i).mul (hfam (contMDiff_pi_space.1 hv j)))
    · refine (contMDiff_family_of_point hv).congr fun p => ?_
      exact direction_shiftFrame (he p.1) (d.isEndField.ne_zero p.2) (hpos p.1 p.2)
  choose K hK using fun k => (((isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)).prod
      (d.isCompact_le 0)).image (hR k)).bddAbove
  refine ⟨δ, ∑ k, |K k|, hδ, fun c₀ hc₀ he' y hy k => ?_⟩
  set t : Fin n → ℝ := fun j => Real.arcsin (c₀ j / δ)
  have ht : c t = c₀ := funext fun j => by
    have h := abs_le.1 ((norm_le_pi_norm c₀ j).trans hc₀)
    have h1 : -1 ≤ c₀ j / δ ∧ c₀ j / δ ≤ 1 :=
      ⟨(le_div_iff₀ hδ).2 (by linarith [h.1]), (div_le_iff₀ hδ).2 (by linarith [h.2])⟩
    show δ * Real.sin (Real.arcsin (c₀ j / δ)) = c₀ j
    rw [Real.sin_arcsin h1.1 h1.2, mul_div_cancel₀ _ hδ.ne']
  revert he'
  rw [← ht]
  intro he'
  exact ((hK k ⟨(t, y), ⟨fun j _ => Real.arcsin_mem_Icc _, hy⟩, rfl⟩).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))

/-- **The moves to nearby classes**, with any closed perturbation which is that of the datum on
the ends: their weights and derivatives are bounded by the distance of the classes, and on the
compact part their remainders of the Weitzenböck formula are bounded in common. -/
theorem exists_shift : ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 d.periods,
    ∀ η : P.TwoForm, IsSmoothForm (𝓡 3) η →
      (∀ w : P.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w → HasCompactSupport w →
        ∫ y, ∑ i : Fin 3, frameDeriv d.frame i w y * η y ![d.frame (i + 1) y, d.frame (i + 2) y]
          ∂frameVolume d.frame = 0) →
      (∀ y, 0 < d.exhaustion y → η y = d.form d.endField y) →
      ∃ S : d.Shift, S.periods = x ∧ S.form = η ∧
        (∀ y i, |S.weight y i| ≤ C * ‖x - d.periods‖ ∧
          ∀ k, |frameDeriv d.frame k (fun z => S.weight z i) y| ≤ C * ‖x - d.periods‖) ∧
        ∀ y, d.exhaustion y ≤ 0 → ∀ k,
          ‖spinorRemainder S.isFrame d.endField k y‖ ≤ K := by
  obtain ⟨ρ, hρs, hρ01, hρ1, hρθ⟩ := d.exists_cutoff
  obtain ⟨A, hA0, hA⟩ := d.exists_bound_combinedForm
  obtain ⟨D, hD⟩ := d.exists_bound_direction_frameDeriv
  set v : P.carrier → Fin 3 → ℝ := direction d.isFrame d.endField
  set θ : P.carrier → Fin 3 → ℝ := d.combinedForm d.periods
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := d.contMDiff_direction_endField
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => v y ⬝ᵥ θ y :=
    d.contMDiff_dotProduct_combinedForm d.periods
  have hfr : ∀ {g : P.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g → ∀ k,
      Continuous (frameDeriv d.frame k g) := fun hg k => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame k).continuous hg (by simp)
  have hone : ∀ {g : P.carrier → ℝ}, (∀ y, 0 < d.exhaustion y → g y = 1) → ∀ y,
      0 < d.exhaustion y → ∀ k, frameDeriv d.frame k g y = 0 := fun {g} hg y hy k => by
    have hev : g =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [d.isRotatedFlatRegion.isOpen.mem_nhds hy] with z hz
      exact hg z hz
    rw [frameDeriv, hev.mfderiv_eq, mfderiv_const]
    rfl
  choose Bρ hBρ0 hBρ using fun k => d.exists_bound_of_eq_zero (hfr hρs k)
    fun y hy => hone hρ1 y hy k
  choose Bθ hBθ0 hBθ using fun k => d.exists_bound_of_eq_zero (hfr hθ k)
    fun y hy => hone (fun z hz => d.dotProduct_combinedForm hz) y hy k
  obtain ⟨Bv, hBv0, hBv⟩ := d.exists_bound_of_eq_zero (g := fun y => v y ⬝ᵥ θ y - 1)
    (hθ.continuous.sub continuous_const) fun y hy => sub_eq_zero.2 (d.dotProduct_combinedForm hy)
  set B := D + ∑ k, Bρ k + ∑ k, Bθ k + Bv + 1
  obtain ⟨C, hC0, hC⟩ := exists_bound_shiftWeight (I := 𝓡 3) (e := d.frame) (M := P.carrier)
    (B := B)
  obtain ⟨δ, K, hδ, hK⟩ := d.exists_bound_spinorRemainder_shiftWeight hρs hρ01 hρθ
  refine ⟨C * A, K, mul_nonneg hC0 hA0, ?_⟩
  have hsmall : ∀ᶠ x in 𝓝 d.periods, A * ‖x - d.periods‖ ≤ 1 / 12 := by
    have ht : Tendsto (fun x => A * ‖x - d.periods‖) (𝓝 d.periods) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 d.periods))).const_mul A
    exact ht.eventually (eventually_le_nhds (by norm_num))
  have hnear : ∀ᶠ x in 𝓝 d.periods, ‖x - d.periods‖ ≤ δ :=
    (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 d.periods))).eventually
      (eventually_le_nhds hδ)
  filter_upwards [hsmall, hnear] with x hx hxδ η hη hclosed hend
  set L : P.carrier → Fin 3 → ℝ := d.combinedForm (x - d.periods)
  have hn1 : ∀ y i, |v y i| ≤ 1 := fun y i =>
    (norm_le_pi_norm (v y) i).trans (norm_direction_le_one d.isFrame d.endField y)
  have hL : ∀ y, |v y ⬝ᵥ L y| ≤ 1 / 4 := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_of_eq (by norm_num : ∑ _i : Fin 3, (1 / 12 : ℝ) = 1 / 4)))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hn1 y i)).trans ((hA _ y i).1.trans hx)
  set w := shiftWeight v θ ρ L
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w :=
    contMDiff_shiftWeight hv (d.contMDiff_combinedForm _) hρs (d.contMDiff_combinedForm _) hρ01
      hρθ hL
  choose a ha2 ha using d.exists_angularForm_eq
  set Λ : Fin P.numEnds → Fin 3 → ℝ := fun i k => ∑ j, (x - d.periods) j * a i j k
  have hTL : ∀ i (y : Fin 3 → ℝ), 0 < y 2 → ∀ k,
      (axisTurn (v (P.endMap i (d.endCoord i) y)) *ᵥ L (P.endMap i (d.endCoord i) y)) k =
        Λ i k := fun i y hy k => by
    simp only [Matrix.mulVec, dotProduct, L, combinedForm, Finset.mul_sum, Λ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ha i j y hy k, d.angularForm_flatField, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  refine ⟨⟨w, hw, fun y => one_add_dotProduct_shiftWeight_pos (hρ01 y) (hρθ y) (hL y),
    fun i k => -(Λ i k) / (1 + Λ i 0), fun i => ?_, fun i y hy => funext fun k => ?_, x,
    fun y hy i => ?_, η, hη, hclosed, hend⟩, rfl, rfl, fun y i => ?_,
    fun y hy k => hK (x - d.periods) hxδ _ y hy k⟩
  · simp [Λ, ha2]
  · set z := P.endMap i (d.endCoord i) y
    have hz : 0 < d.exhaustion z := by
      show 0 < d.exhaustion (P.endMap i (d.endCoord i) y)
      rwa [d.exhaustion_endMap i hy]
    have hT : ∀ m, (axisTurn (v z) *ᵥ L z) m = Λ i m := hTL i y hy
    have h0 : v z ⬝ᵥ L z = Λ i 0 := by
      rw [← hT 0]
      simp [Matrix.mulVec, dotProduct, axisTurn, Fin.sum_univ_three, v, d.direction_two z hz]
    have h1 : v z ⬝ᵥ θ z = 1 := d.dotProduct_combinedForm hz
    show (axisTurn (v z) *ᵥ w z) k = _
    simp only [w, shiftWeight, hρ1 z hz, h0, h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      hT k, one_mul]
    rw [show 1 + (1 + Λ i 0 - 1) = 1 + Λ i 0 by ring]
    ring
  · have hlin : ∀ j, angularForm (𝓡 3) (d.circleMap j) y
        (fun _ => shiftFrame d.isFrame d.endField w i y) =
        angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame i y) + w y i *
          ∑ l, v y l * angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame l y) := fun j => by
      set l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • (Complex.imCLM ∘L
        (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (d.circleMap j y)) ∘L
          (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from
            mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (d.circleMap j) y)))
      exact apply_shiftFrame (he := d.isFrame) (l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) i
    have key := shiftWeight_apply_of_eq_one (n := v) (θ := θ) (L := L) (hρ1 y hy)
      (d.dotProduct_combinedForm hy) (hL y) i
    refine (Eq.trans ?_ key).trans (d.angularForm_eq y hy i)
    have hsum : ∀ l, θ y l + L y l =
        ∑ j, x j * angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame l y) := fun l => by
      simp only [θ, L, combinedForm, ← Finset.sum_add_distrib, Pi.sub_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hlin, mul_add, Finset.sum_add_distrib, dotProduct, Pi.add_apply, hsum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have hLd : ∀ z i, |L z i| ≤ A * ‖x - d.periods‖ := fun z i => (hA _ z i).1
    have hBk : ∀ (G : Fin 3 → ℝ), (∀ k, 0 ≤ G k) → ∀ k, G k ≤ ∑ k, G k := fun G hG k =>
      Finset.single_le_sum (fun m _ => hG m) (Finset.mem_univ k)
    have hsumρ : 0 ≤ ∑ k, Bρ k := Finset.sum_nonneg fun k _ => hBρ0 k
    have hsumθ : 0 ≤ ∑ k, Bθ k := Finset.sum_nonneg fun k _ => hBθ0 k
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD y 0)
    rw [mul_assoc]
    refine hC hv (d.contMDiff_combinedForm _) hρs (d.contMDiff_combinedForm _) hρ01 hρθ hL
      (hx.trans (by norm_num)) hLd (fun z i k => (hA _ z i).2 k) hn1 (fun z i k => ?_)
      (fun z k => ?_) (fun z => ?_) (fun z k => ?_) y i
    · have e : frameDeriv d.frame k (fun y => v y i) z = frameDeriv d.frame k v z i :=
        frameDeriv_clm_apply d.frame k (ContinuousLinearMap.proj (R := ℝ) i)
          (hv.mdifferentiableAt (by simp))
      rw [e]
      exact ((norm_le_pi_norm _ i).trans (hD z k)).trans (by linarith)
    · exact ((hBρ k z).trans (hBk Bρ hBρ0 k)).trans (by linarith)
    · have := (abs_le.1 (hBv z))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact ((hBθ k z).trans (hBk Bθ hBθ0 k)).trans (by linarith)

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
