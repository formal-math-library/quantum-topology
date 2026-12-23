/-
Columns of the linearised Seiberg-Witten equations along a segment of pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Columns
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionField

/-!
# Estimates with columns at the end of a segment

The formal adjoint of the linearised Seiberg-Witten equations may be bounded below together with
finitely many columns. If the adjoint alone is bounded below along a segment of pairs, and this
holds at its beginning, then it holds at its end, with other columns: the orthogonal complement of
the range does not change its dimension.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.hasColumns_of_segment`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Module
open InnerProductSpace SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

section Hilbert

variable {E H : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J : E →ₗ[ℝ] H} {m : ℕ}

/-- Independent vectors up to the closure of a subspace give orthonormal vectors in its orthogonal
complement. -/
private theorem exists_orthonormal [CompleteSpace H] {R : Submodule ℝ H} {G : Fin m → H}
    (hG : ∀ c : Fin m → ℝ, ∑ i, c i • G i ∈ R.topologicalClosure → c = 0) :
    ∃ v : Fin m → H, Orthonormal ℝ v ∧ ∀ i, v i ∈ Rᗮ := by
  have h1 : LinearIndependent ℝ fun i => Rᗮ.orthogonalProjectionOnto (G i) :=
    Fintype.linearIndependent_iff.2 fun c hc => congrFun (hG c (by
      simp only [← map_smul, ← map_sum, Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.orthogonal_orthogonal_eq_closure] at hc
      exact hc))
  exact ⟨_, (gramSchmidtNormed_orthonormal h1).comp_linearIsometry Rᗮ.subtypeₗᵢ,
    fun i => Subtype.prop _⟩

/-- The dimension of the orthogonal complement does not change for small changes of the range. -/
private theorem exists_orthonormal_of_near [CompleteSpace H] {S T : E →ₗ[ℝ] H}
    (h : ∀ x, ‖S x - T x‖ ≤ 1 / 2 * ‖T x‖) {v : Fin m → H} (hv : Orthonormal ℝ v)
    (hvS : ∀ i, v i ∈ (LinearMap.range S)ᗮ) :
    ∃ v : Fin m → H, Orthonormal ℝ v ∧ ∀ i, v i ∈ (LinearMap.range T)ᗮ := by
  refine exists_orthonormal (G := v) fun c hc => funext <| Fintype.linearIndependent_iff.1
    hv.linearIndependent c (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hc (ε / 3) (by positivity)
  set n := ∑ i, c i • v i
  have h1 : ⟪n, S x⟫ = 0 := (Submodule.mem_orthogonal' _ n).1
    (sum_mem fun i _ => Submodule.smul_mem _ _ (hvS i)) _ ⟨x, rfl⟩
  have h2 : ‖n‖ ≤ ‖n - S x‖ := by
    have h3 := norm_sub_sq_real n (S x)
    rw [h1] at h3
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖S x‖]) (norm_nonneg _)
  rw [dist_eq_norm] at hx
  have h3 := norm_sub_le_norm_sub_add_norm_sub n (T x) (S x)
  have h4 := h x
  rw [norm_sub_rev] at h4
  have h5 := norm_le_insert n (T x)
  linarith

/-- Vectors near an orthonormal basis of the orthogonal complement of a subspace. -/
private theorem norm_add_le_of_orthonormal {v g : Fin m → H} (hv : Orthonormal ℝ v) {x : H}
    (hx : ∀ i, ⟪v i, x⟫ = 0) {δ : ℝ} (hδ : m * δ ≤ 1 / 4) (hg : ∀ i, ‖v i - g i‖ ≤ δ)
    (c : Fin m → ℝ) : ‖x‖ + ‖c‖ ≤ 4 * ‖x + ∑ i, c i • g i‖ := by
  obtain ⟨w, hw⟩ : ∃ w, w = ∑ i, c i • v i := ⟨_, rfl⟩
  have h1 : ‖c‖ ≤ ‖w‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have h1 := abs_real_inner_le_norm (v i) (∑ i, c i • v i)
    rwa [hv.inner_right_fintype, hv.1, one_mul, ← hw] at h1
  have h2 := norm_add_sq_real x w
  have h3 : ⟪x, w⟫ = 0 := by
    rw [real_inner_comm, hw, sum_inner]
    simp [inner_smul_left, hx]
  rw [h3] at h2
  have h4 : ‖w - ∑ i, c i • g i‖ ≤ 1 / 4 * ‖c‖ := by
    rw [hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le Finset.univ (n := fun _ => ‖c‖ * δ) fun i _ => ?_).trans ?_
    · rw [← smul_sub, norm_smul]
      exact mul_le_mul (norm_le_pi_norm c i) (hg i) (norm_nonneg _) (norm_nonneg _)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hδ (norm_nonneg c)]
  have h5 := norm_add_le (x + ∑ i, c i • g i) (w - ∑ i, c i • g i)
  rw [add_add_sub_cancel] at h5
  have h6 : ‖x‖ ≤ ‖x + w‖ := le_of_sq_le_sq (by linarith [sq_nonneg ‖w‖]) (norm_nonneg _)
  have h7 : ‖w‖ ≤ ‖x + w‖ := le_of_sq_le_sq (by linarith [sq_nonneg ‖x‖]) (norm_nonneg _)
  linarith [norm_nonneg x]

end Hilbert

variable {D : SliceDatum} {A φ : ℝ → D.Slice → ℍ[ℝ]} {V : ℝ → D.Slice → SpinorPair}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × D.Slice => V p.1 p.2)

variable (D) in
/-- Test fields as square integrable fields. -/
private def testLp : testFields D.Slice →ₗ[ℝ] Lp PairSpace 2 D.metric.cylinder.volume where
  toFun U := D.quaternionLp U.1
  map_add' U W :=
    quaternionLp_add (isTestField_coe U).isCompactPath (isTestField_coe W).isCompactPath
  map_smul' c U := quaternionLp_smul (isTestField_coe U).isCompactPath c

/-- The norm of test fields. -/
private theorem norm_testLp (U : testFields D.Slice) : ‖testLp D U‖ = pathMean D.frame U.1 :=
  norm_quaternionLp (isTestField_coe U).isCompactPath

include hA hφ in
/-- The formal adjoint on test fields. -/
private theorem exists_adjointMap : ∃ T : testFields D.Slice →ₗ[ℝ] testFields D.Slice,
    ∀ U, (T U).1 = pathHessian D.isLocalFrameOn D.field (-1) A φ U.1 := by
  refine ⟨⟨⟨fun U => ⟨_, (isTestField_coe U).pathHessian (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero hA hφ (-1)⟩, fun U W => ?_⟩, fun c U => ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext (funext₂ fun t y => pathHessian_add
      ((isTestField_coe U).1.mdifferentiableAt (by simp))
        ((isTestField_coe W).1.mdifferentiableAt (by simp)))
  · refine Subtype.ext (funext₂ fun t y => ?_)
    have h := pathHessian_smul (he := D.isLocalFrameOn) (u := D.field) (A := A) (φ := φ) (s := -1)
      (t := t) (y := y) (f := fun _ _ => c) mdifferentiableAt_const
      ((isTestField_coe U).1.mdifferentiableAt (by simp))
    have h1 : pathGradient D.frame (fun _ _ => c) t y = 0 := by
      simp [pathGradient, VortexSurface.pathDeriv, frameDeriv_fun_const]
    rwa [h1, ← symbolBilin_apply, map_zero, zero_apply, add_zero] at h

include hA hφ hV in
/-- **Columns at the end of a segment.** If the formal adjoint of the linearised equations is
bounded below along a segment of pairs, and together with `m` columns at its beginning, then this
holds at its end for other columns. -/
theorem hasColumns_of_segment {C K : ℝ} (hC : ∀ t y, ‖V t y‖ ≤ C)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ U, IsTestField univ U → pathMean D.frame U ≤ K *
      pathMean D.frame (pathHessian D.isLocalFrameOn D.field (-1)
        (fun t y => A t y - 2 * star (s • V t y).fst) (fun t y => φ t y + (s • V t y).snd) U))
    {m : ℕ} (h₀ : HasColumns D.isLocalFrameOn D.field m A φ) :
    HasColumns D.isLocalFrameOn D.field m (fun t y => A t y - 2 * star (V t y).fst)
      fun t y => φ t y + (V t y).snd := by
  obtain ⟨G, K₀, hG, h₀⟩ := h₀
  obtain ⟨C', hC0, hC'⟩ : ∃ C', 0 ≤ C' ∧ ∀ t y, ‖V t y‖ ≤ C' :=
    ⟨|C|, abs_nonneg C, fun t y => (hC t y).trans (le_abs_self C)⟩
  -- the segment
  have hV' (s : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × D.Slice => s • V p.1 p.2 := (contDiff_const_smul s).contMDiff.comp hV
  let A' (s t : ℝ) (y : D.Slice) : ℍ[ℝ] := A t y - 2 * star (s • V t y).fst
  let φ' (s t : ℝ) (y : D.Slice) : ℍ[ℝ] := φ t y + (s • V t y).snd
  choose T hT using fun s => exists_adjointMap (A := A' s) (φ := φ' s)
    (contMDiff_sub_two_mul_star_fst (V := fun t y => s • V t y) hA (hV' s))
    (contMDiff_add_snd (V := fun t y => s • V t y) hφ (hV' s))
  have h1 (s s' : ℝ) (U : testFields D.Slice) :
      ‖testLp D (T s U) - testLp D (T s' U)‖ ≤ 3 * C' * |s - s'| * pathMean D.frame U.1 := by
    rw [← map_sub, norm_testLp]
    refine (isTestField_coe U).isCompactPath.pathMean_le_mul D.isLocalFrameOn (by positivity)
      fun t y => ?_
    have h2 : (T s U - T s' U).1 t y = (T s U).1 t y - (T s' U).1 t y := rfl
    rw [h2, hT, hT, pathHessian_eq_add (A' s') (φ' s'), add_sub_cancel_left]
    refine (norm_fieldTerm_le (.inr rfl) (dotProduct_direction_self D.isLocalFrameOn D.field
      (D.field_ne_zero y)) _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h3 : φ' s t y - φ' s' t y = ((s - s') • V t y).snd := by
      simp [φ', sub_smul]
    have h4 : ‖A' s t y - A' s' t y‖ ≤ 2 * ‖((s - s') • V t y).fst‖ := by
      have h5 : A' s t y - A' s' t y =
          -(star ((s - s') • V t y).fst + star ((s - s') • V t y).fst) := by
        simp only [A', sub_smul, two_mul, WithLp.sub_fst, star_sub]
        abel
      rw [h5, norm_neg, two_mul]
      exact (norm_add_le _ _).trans_eq (by rw [norm_star])
    have h5 : ‖(s - s') • V t y‖ ≤ |s - s'| * C' :=
      (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hC' t y) (abs_nonneg _))
    rw [h3]
    linarith [WithLp.norm_fst_le _ ((s - s') • V t y), WithLp.norm_snd_le _ ((s - s') • V t y)]
  -- the columns
  have h2 (s : ℝ) (U : testFields D.Slice) (c : Fin m → ℝ) (G : Fin m → testFields D.Slice) :
      ‖testLp D (T s U) + ∑ i, c i • testLp D (G i)‖ = pathMean D.frame fun t y =>
        pathHessian D.isLocalFrameOn D.field (-1) (A' s) (φ' s) U.1 t y +
          ∑ i, c i • (G i).1 t y := by
    simp only [← map_smul, ← map_sum, ← map_add, norm_testLp]
    rw [← hT]
    refine congrArg (pathMean D.frame) (funext₂ fun t y => ?_)
    simp
  -- the complements
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℕ, 0 < n ∧ 3 * C' * K / n ≤ 1 / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (6 * C' * K)
    refine ⟨n + 1, n.succ_pos, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h3 (k : ℕ) (hk : k ≤ n) : ∃ v : Fin m → Lp PairSpace 2 D.metric.cylinder.volume,
      Orthonormal ℝ v ∧ ∀ i, v i ∈ (LinearMap.range (testLp D ∘ₗ T (k / n)))ᗮ := by
    induction k with
    | zero =>
      refine exists_orthonormal (G := fun i => testLp D ⟨G i, hG i⟩) fun c hc => ?_
      refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
      obtain ⟨_, ⟨U, rfl⟩, hU⟩ := Metric.mem_closure_iff.1 hc (ε / (|K₀| + 1)) (by positivity)
      have h3 := h₀ (-U).1 (isTestField_coe _) c
      have h4 := h2 0 (-U) c fun i => ⟨G i, hG i⟩
      have h5 : A' 0 = A ∧ φ' 0 = φ :=
        ⟨funext₂ fun t y => by simp [A'], funext₂ fun t y => by simp [φ']⟩
      rw [h5.1, h5.2] at h4
      rw [← h4, map_neg, map_neg, ← sub_eq_neg_add] at h3
      rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hU
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self K₀)
        (norm_nonneg (∑ i, c i • testLp D ⟨G i, hG i⟩ - testLp D (T 0 U)))
      simp only [CharP.cast_eq_zero, zero_div, LinearMap.comp_apply] at hU
      linarith [pathMean_nonneg (e := D.frame) (-U).1, norm_nonneg
        (∑ i, c i • testLp D ⟨G i, hG i⟩ - testLp D (T 0 U))]
    | succ k ih =>
      obtain ⟨v, hv, hvT⟩ := ih (by omega)
      refine exists_orthonormal_of_near (fun U => ?_) hv hvT
      refine (h1 _ _ U).trans ?_
      have h3 := h ((k + 1 : ℕ) / n) ⟨by positivity, (div_le_one hn0').2 (by exact_mod_cast hk)⟩ U.1
        (isTestField_coe U)
      rw [LinearMap.comp_apply, norm_testLp, hT]
      have h4 : |(k / n - (k + 1 : ℕ) / n : ℝ)| = 1 / n := by
        rw [← sub_div, Nat.cast_succ, sub_add_cancel_left, abs_div, abs_neg, abs_one,
          abs_of_pos hn0']
      rw [h4]
      have h5 := pathMean_nonneg (e := D.frame) (pathHessian D.isLocalFrameOn D.field (-1)
        (A' ((k + 1 : ℕ) / n)) (φ' ((k + 1 : ℕ) / n)) U.1)
      calc 3 * C' * (1 / n) * pathMean D.frame U.1 ≤ 3 * C' * (1 / n) * (K * pathMean D.frame
            (pathHessian D.isLocalFrameOn D.field (-1) (A' ((k + 1 : ℕ) / n))
              (φ' ((k + 1 : ℕ) / n)) U.1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 3 * C' * K / n * pathMean D.frame (pathHessian D.isLocalFrameOn D.field (-1)
              (A' ((k + 1 : ℕ) / n)) (φ' ((k + 1 : ℕ) / n)) U.1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn h5
  obtain ⟨v, hv, hvT⟩ := h3 n le_rfl
  rw [div_self hn0'.ne'] at hvT
  -- test fields near them
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ > 0, m * δ ≤ (1 / 4 : ℝ) :=
    ⟨1 / 4 / (m + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith⟩
  have h4 (i : Fin m) : ∃ G : testFields D.Slice, ‖v i - testLp D G‖ < δ := by
    obtain ⟨_, ⟨G, hG, rfl⟩, h4⟩ := Metric.mem_closure_iff.1 (dense_quaternionLp (v i)) δ hδ
    exact ⟨⟨G, hG⟩, (dist_eq_norm _ _).symm.trans_lt h4⟩
  choose G' hG' using h4
  refine ⟨fun i => (G' i).1, 4 * (|K| + 1), fun i => isTestField_coe _, fun U hU c => ?_⟩
  have h5 := h2 1 ⟨U, hU⟩ c G'
  have h6 : A' 1 = (fun t y => A t y - 2 * star (V t y).fst) ∧
      φ' 1 = fun t y => φ t y + (V t y).snd :=
    ⟨funext₂ fun t y => by simp [A'], funext₂ fun t y => by simp [φ']⟩
  have h7 : pathMean D.frame U ≤ K * ‖testLp D (T 1 ⟨U, hU⟩)‖ := by
    rw [norm_testLp, hT]
    exact h 1 (by simp) U hU
  rw [h6.1, h6.2] at h5
  rw [← h5]
  have h8 := norm_add_le_of_orthonormal hv (x := testLp D (T 1 ⟨U, hU⟩)) (fun i =>
    (Submodule.mem_orthogonal' _ _).1 (hvT i) _ ⟨⟨U, hU⟩, rfl⟩) hδm (fun i => (hG' i).le) c
  have h9 := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg (testLp D (T 1 ⟨U, hU⟩)))
  have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ |K| + 1)
  have h11 := mul_nonneg (abs_nonneg K) (norm_nonneg c)
  have h12 := norm_nonneg (testLp D (T 1 ⟨U, hU⟩))
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
