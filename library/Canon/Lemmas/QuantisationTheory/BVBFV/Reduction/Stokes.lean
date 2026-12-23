/-
Stokes' theorem for fibre integrals of formal series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FrameAverage

/-!
# Stokes' theorem for fibre integrals

Along a reduction of the residual fields the Gaussian average of the BV Laplacian of a series is the
BV Laplacian of its average: the Laplacian along the complement is a sum of derivatives along the
lines, whose averages are zero by integration by parts.  So the fibre integral of a closed series is
closed.

## Main results

* `FieldTheoryResults.BVBFV.IsFrameAverage.residualLaplacian`: averages commute with the Laplacians.
* `FieldTheoryResults.BVBFV.IsFibreIntegral.residualLaplacian_eq_zero`: integrals of closed series are closed.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W W' : ResidualSpace P}
  {A F X : List (W.gaugeData.variables ι).Point → StateRing}

/-- The products of the exponential of `A` with series that carry few residual entries. -/
def HasShortFactor (A X : List (W.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ R ∈ formalFunctions (W.gaugeData.variables ι) StateRing, HasShortLists IsResidual R ∧
    X = mul (exp A) R

theorem HasShortFactor.sum {α : Type} [Fintype α]
    {X : α → List (W.gaugeData.variables ι).Point → StateRing}
    (hX : ∀ a, HasShortFactor A (X a)) : HasShortFactor A (∑ a, X a) :=
  Finset.sum_induction X (HasShortFactor A)
    (fun _ _ ⟨R, hR, hs, h⟩ ⟨R', hR', hs', h'⟩ =>
      ⟨R + R', add_mem hR hR', hs.add hs', by rw [h, h', mul_add']⟩)
    ⟨0, zero_mem _, fun _ _ => ⟨0, fun _ _ _ => map_zero _⟩, (mul_zero' _).symm⟩ fun a _ => hX a

theorem HasShortFactor.insertion (hA : HasExponent IsResidual A F) (hX : HasShortFactor A X)
    (x : (W.gaugeData.variables ι).Point) : HasShortFactor A (BVBFV.insertion x X) := by
  obtain ⟨R, hR, hs, rfl⟩ := hX
  exact ⟨_, add_mem (insertion_mem hR x) (mul_mem (insertion_mem hA.mem x) hR),
    (hs.insertion hR x).add ((hasShortLists_of_length 1 fun k hk =>
      hA.eq_zero (x :: k) (by simp; omega)).mul hs), insertion_mul_exp hA.twist_eq R x⟩

variable [Fintype ι] {M : Bool → W'.Res → W.Res → ℝ} {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
  {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × W.Res → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
  {Ψ : List (W'.gaugeData.variables ι).Point → StateRing}

/-- The derivatives of the series along vectors. -/
theorem HasShortFactor.vectorInsertion (hA : HasExponent IsResidual A F)
    (hF : F ∈ formalFunctions (W.gaugeData.variables ι) StateRing) (hX : HasShortFactor A F)
    (v : Bool × ι × W.Res → ℝ) :
    HasShortFactor A (QuantisationTheory.BVBFV.vectorInsertion v F) :=
  .sum fun y => by
    rw [← insertion_smul_of_mem hF (Sum.inl y) (v y) (1 : ℝ)]
    exact hX.insertion hA _

/-- The Laplacian of the series. -/
theorem HasShortFactor.residualLaplacian (hA : HasExponent IsResidual A F)
    (hF : F ∈ formalFunctions (W.gaugeData.variables ι) StateRing) (hX : HasShortFactor A F) :
    HasShortFactor A (BVBFV.residualLaplacian W.gaugeData F) := by
  have h : BVBFV.residualLaplacian W.gaugeData F = ∑ i, ∑ r, BVBFV.insertion
      (residualPoint W.gaugeData true i r) (BVBFV.insertion ⟨Sum.inl (false, i, r),
        koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (W.gaugeData.deg r : ℤ))) • (1 : ℝ)⟩ F) := by
    funext l
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => Eq.symm
      ((congrFun (congrArg (BVBFV.insertion _) (insertion_smul_of_mem hF _ _ _)) l).trans ?_)
    rw [koszulSign, koszulSign, map_intCast]
    rfl
  rw [h]
  exact .sum fun i => .sum fun r => (hX.insertion hA _).insertion hA _

/-- A series with the exponent of `F` carries few lines next to the weight. -/
theorem HasShortFactor.hasShortLists_frameFactor (hA : HasExponent IsResidual A F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsFrameAverage (componentMatrix ι M) L F Ψ de e f q) (hX : HasShortFactor A X) :
    HasShortLists IsLine (frameFactor W'.deg de X (componentMatrix ι M) e q) := by
  obtain ⟨R, hR, hs, rfl⟩ := hX
  have hq := fun r s => (h.symm r s).2
  have hA' := hA.restrict (deg' := W'.deg) (de := de) (e := e) (M := componentMatrix ι M)
  rw [frameFactor, comap_mul, comap_exp _ hA.twist_eq, ← mul_assoc',
    ← exp_add (twist_neg_seriesQuadratic hq) hA'.twist_eq, neg_add_eq_sub]
  refine HasShortLists.mul (HasLeafBound.hasShortLists (w := fun _ => 1)
    (hasLeafBound_exp (fun _ => le_rfl) fun res l hres hl => ?_)) (hs.comap ?_)
  · by_cases h2 : (res ++ l).length = 2
    · rw [List.length_append] at h2
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h2
      exact hA'.sub_apply_lines (fun _ => isMarked_of_isLine) (by rwa [comap_nil]) h.symm
        h.coeff_zero (mul_exp_frameFactor hq).symm (hres x (by simp)) (hres y (by simp))
    · rw [Pi.sub_apply, hA'.eq_zero _ h2, seriesQuadratic_eq_zero de _ _ _ h2, sub_zero]
  · rintro ⟨i | r, t⟩ hx y hy
    · cases hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
      rfl

/-- **Stokes' theorem**: the average of the Laplacian is the Laplacian of the average. -/
theorem IsFrameAverage.residualLaplacian (hM : IsResidualReduction W W' M)
    (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
    (hA : HasExponent IsResidual A F) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsFrameAverage (componentMatrix ι M) L F Ψ de e f q) :
    IsSeriesExpectation de q _ (frameFactor W'.deg de (BVBFV.residualLaplacian W.gaugeData F)
      (componentMatrix ι M) e q) (BVBFV.residualLaplacian W'.gaugeData Ψ) := by
  obtain ⟨R, hR, hs, -, hFR⟩ := hA.factor
  have hF : F ∈ formalFunctions (W.gaugeData.variables ι) StateRing :=
    hFR ▸ mul_mem (exp_mem hA.mem) hR
  have hX : HasShortFactor A F := ⟨R, hR, hs, hFR⟩
  have hq := fun r s => (h.symm r s).2
  have hsymm := fun r s => (h.symm r s).1
  obtain ⟨-, hdeg, horth, hdual, -⟩ := h.frame
  obtain ⟨f', hf'⟩ := exists_truncatedExpectation_residualLaplacian hM σ hdeg horth hdual hsymm
    h.det_ne_zero hq hF
  refine isSeriesExpectation_of_eventually fun l K => ⟨eventually_coeff_iterate_seriesContraction
    ((hX.residualLaplacian hA hF).hasShortLists_frameFactor hA h0 h) _ K, ?_⟩
  have h1 := fun i t => eventually_coeff_truncatedExpectation h.average
    (residualPoint W'.gaugeData false i t :: residualPoint W'.gaugeData true i t :: l) K
  have h2 := fun r => eventually_coeff_iterate_seriesContraction (q := q)
    (((hX.vectorInsertion hA hF (f' r)).hasShortLists_frameFactor hA h0 h).insertion
      (frameFactor_mem (vectorInsertion_mem _ hF) hsymm) (unitLine de _ r))
    (l.map (parameter de _)) K
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all.2 fun i =>
    Filter.eventually_all.2 fun t => h1 i t).and (Filter.eventually_all.2 h2))
  refine Filter.eventually_atTop.2 ⟨B + 1, fun N hN => ?_⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hN)
  refine Eq.trans ?_ (congrArg _ (hf' N l)).symm
  rw [map_add, map_sum, Finset.sum_eq_zero fun r _ => ?_, add_zero]
  · simp only [BVBFV.residualLaplacian, map_sum, koszulSign, ← zsmul_eq_mul, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
      congrArg _ ((hB (N + 1) (by omega)).1 i t)
  · rw [wickCoefficient, constantCoefficient, PowerSeries.coeff_C_mul]
    exact mul_eq_zero_of_right _ ((hB N (by omega)).2 r)

/-- **The fibre integral of a closed series is closed.** -/
theorem IsFibreIntegral.residualLaplacian_eq_zero (hM : IsResidualReduction W W' M)
    (hA : HasExponent IsResidual A F) (h0 : PowerSeries.coeff 0 (F []) ≠ 0) {κ : LaurentSeries ℂ}
    (h : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L F Ψ κ)
    (hF : BVBFV.residualLaplacian W.gaugeData F = 0) :
    BVBFV.residualLaplacian W'.gaugeData Ψ = 0 := by
  obtain ⟨R, hR, -, -, hFR⟩ := hA.factor
  obtain ⟨m, de, e, f, σ, q, hg, -⟩ :=
    (isFibreIntegral_iff_average (hFR ▸ mul_mem (exp_mem hA.mem) hR)).1 h
  have h1 := hg.residualLaplacian hM σ hA h0
  have h2 := map_zero (AddMonoidHom.mk' (comap (R := StateRing)
    (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))) (comap_add _))
  rw [hF, frameFactor, show comap _ _ = _ from h2, mul_zero'] at h1
  refine funext fun l => PowerSeries.ext fun K => ?_
  obtain ⟨N, hN⟩ := (eventually_coeff_truncatedExpectation h1 l K).exists
  exact hN.trans (congrArg (PowerSeries.coeff K)
    (congrFun (map_zero (expectationLinear de q (W'.gaugeData.variables ι) N)) l))

end FieldTheoryResults.BVBFV
