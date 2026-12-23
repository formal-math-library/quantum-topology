/-
Cut-off functions for the parts of a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StartCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation

/-!
# Cut-off functions for the parts of a surface

We cut the approximate solutions along a surface into parts: near the simple part of the surface,
away from it, and in the tubes around multiple orbits.

## Main results

* `SeibergWitten.VortexEnd.exists_pieceCutoffs`: the sum of the squares of the functions is one.
* `SeibergWitten.VortexEnd.exists_simpleCutoff`: a function that is one where the surface is simple.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ι : Type*}
  {T : ι → LinearTube e} {k m m' : ι → ℕ} (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
  {S r : ℝ} (hS : 0 < S) (hr : 0 < r)

include he hk hS hr

/-- Cut-off functions for the parts of a surface: near its simple part, away from it, and in the
tubes. -/
theorem exists_pieceCutoffs [Fintype ι] {r' α d : ℝ} (hr' : r < r') (hα : α < 3 / 5)
    (hrα : ∀ i, r ≤ α * (T i).radius) (hd : 0 < d) {σ : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ) :
    ∃ χ : Option (Option (ι × Fin 3)) → ℝ → Y → ℝ, (∀ t y, ∑ j, χ j t y ^ 2 = 1) ∧
      (∀ j, HasBoundedDerivs e (χ j)) ∧
      (tsupport (fun p : ℝ × Y => χ none p.1 p.2) ⊆
        simpleRegion T k m m' (S + 3 / 2) r α ∩ {p | ‖σ p.1 p.2‖ < d}) ∧
      (tsupport (fun p : ℝ × Y => χ (some none) p.1 p.2) ⊆
        simpleRegion T k m m' (S + 3 / 2) r α ∩ {p | d / 3 ≤ ‖σ p.1 p.2‖}) ∧ ∀ i,
      tsupport (fun p : ℝ × Y => χ (some (some (i, 0))) p.1 p.2) ⊆
        {q | 1 < k i ∧ |q.1| < S + 2 ∧ q.2 ∈ (T i).image r'} ∧
      tsupport (fun p : ℝ × Y => χ (some (some (i, 1))) p.1 p.2) ⊆
        {q | 1 < m i ∧ q.1 < -(S + 1) ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} ∧
      tsupport (fun p : ℝ × Y => χ (some (some (i, 2))) p.1 p.2) ⊆
        {q | 1 < m' i ∧ S + 1 < q.1 ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} := by
  obtain ⟨χ, hχ, hχs, hχ0, hχi⟩ := exists_startCutoffs he (T := T) hk (a := S + 1)
    (b := S + 3 / 2) (c := S + 2) (α' := 3 / 5) (by linarith) (by linarith) (by linarith) hr hr' hα
    (by norm_num) hrα
  have hχb (j : Option (ι × Fin 3)) : HasBoundedDerivs e (χ j) :=
    ⟨(hχs j).1, exists_norm_pathDerivs_le he (hχs j).1 (hχs j).2⟩
  have hF := contDiff_smoothTransition_norm (V := ℍ[ℝ]) hd
  have h1 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
      HasBoundedDerivs e fun t y => g (Real.pi / 2 * tubeCutoff σ d t y) * χ none t y :=
    (hσ.prodMk he (hχb none)).comp he (Φ := fun x : ℍ[ℝ] × ℝ =>
      g (Real.pi / 2 * Real.smoothTransition (2 - 3 * ‖x.1‖ / d)) * x.2)
        ((hg.comp (contDiff_const.mul (hF.comp contDiff_fst))).mul contDiff_snd)
  let X (j : Option (Option (ι × Fin 3))) : ℝ → Y → ℝ := j.elim
    (fun t y => Real.sin (Real.pi / 2 * tubeCutoff σ d t y) * χ none t y) fun j => j.elim
      (fun t y => Real.cos (Real.pi / 2 * tubeCutoff σ d t y) * χ none t y) fun i => χ (some i)
  have hX : ∀ j, HasBoundedDerivs e (X j)
    | none => h1 Real.contDiff_sin
    | some none => h1 Real.contDiff_cos
    | some (some i) => hχb (some i)
  refine ⟨X, fun t y => ?_, hX, ?_, ?_, hχi⟩
  · rw [← hχ t y, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, ← add_assoc]
    simp only [X, Option.elim, mul_pow, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]
  · refine Set.subset_inter ((closure_mono fun p hp => ?_).trans hχ0) fun p hp => ?_
    · exact right_ne_zero_of_mul hp
    · refine lt_of_le_of_lt ?_ (by linarith : 2 * d / 3 < d)
      refine closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d / 3}) (fun q hq => ?_)
        (isClosed_le hσ.contMDiff.continuous.norm continuous_const) hp
      refine (not_lt.1 fun h => hq ?_ : ‖σ q.1 q.2‖ ≤ 2 * d / 3)
      simp [X, tubeCutoff_eq_zero hd h.le]
  · refine Set.subset_inter ((closure_mono fun p hp => ?_).trans hχ0) fun p hp => ?_
    · exact right_ne_zero_of_mul hp
    · refine closure_minimal (t := {p : ℝ × Y | d / 3 ≤ ‖σ p.1 p.2‖}) (fun q hq => ?_)
        (isClosed_le continuous_const hσ.contMDiff.continuous.norm) hp
      refine (not_lt.1 fun h => hq ?_ : d / 3 ≤ ‖σ q.1 q.2‖)
      simp [X, tubeCutoff_eq_one hd h.le]

/-- A function that is one in the closed set `G` where the zeros are simple, and zero in `G'` and
near multiple zeros. -/
theorem exists_simpleCutoff [Finite ι] (hrT : ∀ i, 4 * r < (T i).radius) {G G' : Set Y}
    (hG : IsClosed G) (hG' : IsClosed G') (hd : Disjoint G G') :
    ∃ χ : ℝ → Y → ℝ, HasBoundedDerivs e χ ∧
      (∀ t y, χ t y ≠ 0 → (t, y) ∈ simpleRegion T k m m' (S + 2) r (1 / 2) ∧ y ∉ G') ∧
      ∀ t, ∀ y ∈ G, (t, y) ∈ simpleRegion T k m m' (S + 3 / 2) (6 / 5 * r) (11 / 20) →
        χ t y = 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨χ, hχ, hχs, hχ0, hχi⟩ := exists_startCutoffs he (T := T) hk (a := S + 3 / 2)
    (b := S + 2) (c := S + 3) (r := r) (r' := 6 / 5 * r) (α := 1 / 2) (α' := 11 / 20)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num) fun i => by linarith [hrT i]
  obtain ⟨ζ, hζ0, hζ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hG' hG hd.symm
  have h1 : HasBoundedDerivs e (χ none) :=
    ⟨(hχs none).1, exists_norm_pathDerivs_le he (hχs none).1 (hχs none).2⟩
  refine ⟨fun t y => ζ y * χ none t y ^ 2, ((hasBoundedDerivs_const he ζ.contMDiff).prodMk he
    h1).comp he (Φ := fun x : ℝ × ℝ => x.1 * x.2 ^ 2) (by fun_prop), fun t y h =>
      ⟨?_, fun hy => ?_⟩, fun t y hy hp => ?_⟩
  · have h2 : (t, y) ∈ Function.support fun q : ℝ × Y => χ none q.1 q.2 :=
      fun h2 : χ none t y = 0 => h (by simp [h2])
    exact hχ0 (subset_tsupport _ h2)
  · exact h (by simp [hζ0 hy])
  · have h2 (i : ι × Fin 3) : χ (some i) t y = 0 := by
      refine image_eq_zero_of_notMem_tsupport (f := fun q : ℝ × Y => χ (some i) q.1 q.2)
        (x := (t, y)) fun h3 => ?_
      obtain ⟨i, j⟩ := i
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain ⟨h4, -, h5⟩ := (hχi i).1 h3
        exact (hp i).1 h4 h5
      · obtain ⟨h4, h5, h6⟩ := (hχi i).2.1 h3
        exact (hp i).2.1 h4 h5 h6
      · obtain ⟨h4, h5, h6⟩ := (hχi i).2.2 h3
        exact (hp i).2.2 h4 h5 h6
    have h3 := hχ t y
    rw [Fintype.sum_option] at h3
    simp only [h2] at h3
    have h4 : χ none t y ^ 2 = 1 := by simpa using h3
    simp [h4, hζ1 hy]

end SeibergWitten.VortexEnd
