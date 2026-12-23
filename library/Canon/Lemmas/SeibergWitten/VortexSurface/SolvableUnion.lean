/-
The linearised equation on disjoint parts of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSum
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs

/-!
# The linearised equation on disjoint parts of a curve

If the linearised equation of a holomorphic curve can be solved on finitely many parts, with
supports that do not meet, then it can be solved on their union.

## Main result

* `SeibergWitten.VortexSurface.IsSolvable.iUnion`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The squared norm of a sum with one term at most. -/
theorem norm_sum_sq_of_forall_ne {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W]
    {a : ι → W} (h : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) : ‖∑ j, a j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  by_cases h0 : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := h0
    have h1 (i : ι) (hi : i ≠ j) : a i = 0 := by
      by_contra h2
      exact hi (h i j h2 hj)
    rw [Finset.sum_eq_single j (fun i _ hi => h1 i hi) (by simp),
      Finset.sum_eq_single j (fun i _ hi => by rw [h1 i hi, norm_zero, zero_pow two_ne_zero])
        (by simp)]
  · push Not at h0
    simp [h0]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) [MeasurableSpace Y]
  [BorelSpace Y] {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hd : IsRetraction e σ d foot R)

include hu hu0 hv hv1 hσ hd

/-- **Solvable equations on disjoint parts** of a curve. -/
theorem IsSolvable.iUnion {n : ℕ} {Z Z' : Fin n → Set (ℝ × Y)}
    (hZ : ∀ j, IsClosed (Z j) ∧ IsClosed (Z' j) ∧ Z j ⊆ Z' j ∧ Z' j ⊆ interior Ω)
    (hZd : Pairwise fun i j => Disjoint (Z' i) (Z' j)) {K δ : ℝ}
    (h : ∀ j, IsSolvable he u (fun _ => v) σ P B d foot (curveRegion σ d foot (Z j))
      (curveRegion σ d foot (Z' j)) K δ) :
    IsSolvable he u (fun _ => v) σ P B d foot (curveRegion σ d foot (⋃ j, Z j))
      (curveRegion σ d foot (⋃ j, Z' j)) K δ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl := exists_norm_pathDerivs_const_le he hv
  have hσ1 := hσ.contMDiff
  obtain ⟨d', -, hd', hc⟩ := hd.exists_coordinate hn hn1 hv' hvl (fun _ => hv1) hσ1
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1) hσ.imQ_mul
  intro w hw hws hwc
  -- the values of `w` on the parts of the curve
  have hχ (j : Fin n) := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓘(ℝ, ℝ).prod (𝓡 3))
    (s := ⋃ i ∈ ({j}ᶜ : Set (Fin n)), Z' i) (t := Z' j)
    ((toFinite _).isClosed_biUnion fun i _ => (hZ i).2.1) (hZ j).2.1
    (disjoint_iUnion₂_left.2 fun i hi => hZd hi)
  choose χ hχ0 hχ1 _ using hχ
  have hχ0' (i j : Fin n) (hij : i ≠ j) (p : ℝ × Y) (hp : p ∈ Z' i) : χ j p = 0 :=
    hχ0 j (mem_biUnion (show i ∈ ({j}ᶜ : Set (Fin n)) from hij) hp)
  have hwZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w t y ≠ 0) : ∃ j, (t, y) ∈ Z j := by
    refine mem_iUnion.1 (mem_of_tsupport_spread hd hws.2.2 h0 (subset_tsupport _ ?_))
    show spread σ d foot w t y ≠ 0
    rwa [spread_of_eq_zero hd h0]
  have hww (j : Fin n) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : χ j (t, y) • w t y ≠ 0) :
      (t, y) ∈ Z j := by
    obtain ⟨i, hi⟩ := hwZ t y h0 (right_ne_zero_of_smul hy)
    by_cases hij : i = j
    · exact hij ▸ hi
    · exact absurd (hχ0' i j hij _ ((hZ i).2.2.1 hi)) (left_ne_zero_of_smul hy)
  have hwt (j : Fin n) : IsTestField univ fun t y => χ j (t, y) • w t y :=
    ⟨(χ j).contMDiff.smul hw.1, hw.2.1.mono fun p hp => right_ne_zero_of_smul hp, subset_univ _⟩
  have hws' (j : Fin n) : IsTestField (curveRegion σ d foot (Z j))
      (spread σ d foot fun t y => χ j (t, y) • w t y) := by
    refine ⟨contMDiff_spread hσ1 hd (hwt j).1, hws.2.1.mono fun p hp => ?_,
      tsupport_spread_subset hd hσ1.continuous (hZ j).1 (hww j)⟩
    exact smul_ne_zero (left_ne_zero_of_smul hp) (right_ne_zero_of_smul (right_ne_zero_of_smul hp))
  have hη (j : Fin n) := h j (fun t y => χ j (t, y) • w t y) (hwt j) (hws' j)
    fun t y h0 a b ha hb => by rw [real_inner_smul_left, hwc t y h0 a b ha hb, mul_zero]
  choose η w' h1 h2 h3 h4 h5 h6 h7 using hη
  -- the parts of the solution do not meet
  have hZd' (i j : Fin n) (p : ℝ × Y) (hi : p ∈ Z' i) (hj : p ∈ Z' j) : i = j := by
    by_contra hij
    exact disjoint_left.1 (hZd hij) hi hj
  have hηZ (j : Fin n) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : (t, y) ∉ Z' j) :
      ∀ᶠ p : ℝ × Y in 𝓝 (t, y), spread σ d foot (η j) p.1 p.2 = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hy (mem_of_tsupport_spread hd (h2 j).2.2 h0 h)
  have hη0 (j : Fin n) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : η j t y ≠ 0) : (t, y) ∈ Z' j := by
    by_contra h
    exact hy ((spread_of_eq_zero hd h0).symm.trans (hηZ j t y h0 h).self_of_nhds)
  have hw0 (j : Fin n) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : (t, y) ∉ Z' j) : w' j t y = 0 := by
    rw [h5 j t y h0, curveOperator_congr (η' := fun _ _ => 0), curveOperator_zero]
    filter_upwards [hηZ j t y h0 hy] with p hp
    rw [normalField, hp]
    simp [alphaPart]
  -- the integrals of the parts
  have hI {a : Fin n → ℝ → Y → ℍ[ℝ]} {b : ℝ → Y → ℍ[ℝ]} (ha : ∀ j, IsTestField univ (a j))
      (haZ : ∀ j t y, σ t y = 0 → a j t y ≠ 0 → (t, y) ∈ Z' j)
      (hb : ∀ t y, σ t y = 0 → b t y = ∑ j, a j t y) :
      curveIntegral e σ foot (fun t y => ‖b t y‖ ^ 2) =
        ∑ j, curveIntegral e σ foot fun t y => ‖a j t y‖ ^ 2 := by
    refine curveIntegral_eq_sum hn hn1 hv' (fun _ => hv1) hσ hd' hc hvl
      (fun j => (ha j).1.continuous.norm.pow 2)
      (fun j => (ha j).2.1.mono fun p hp hp' => hp (by simp [hp'])) (fun j t y => sq_nonneg _)
      (fun j => (closure_minimal (fun p hp => haZ j _ _ hp.1 fun h => hp.2 (by simp [h]))
        (hZ j).2.1).trans ((hZ j).2.2.2.trans interior_subset)) fun t y h0 => ?_
    rw [hb t y h0]
    exact norm_sum_sq_of_forall_ne fun i j hi hj => hZd' i j _ (haZ i t y h0 hi) (haZ j t y h0 hj)
  have hws (t : ℝ) (y : Y) (h0 : σ t y = 0) : w t y = ∑ j, χ j (t, y) • w t y := by
    by_cases hy : w t y = 0
    · simp [hy]
    · obtain ⟨i, hi⟩ := hwZ t y h0 hy
      have hi := (hZ i).2.2.1 hi
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hχ0' i j hj.symm _ hi, zero_smul]) (by simp),
        hχ1 i hi, Pi.one_apply, one_smul]
  refine ⟨fun t y => ∑ j, η j t y, fun t y => ∑ j, w' j t y, .sum h1, ?_, fun t y => ?_, .sum h4,
    fun t y h0 => ?_, ?_, ?_⟩
  · have h8 : spread σ d foot (fun t y => ∑ j, η j t y) =
        fun t y => ∑ j, spread σ d foot (η j) t y := by
      funext t y
      simp only [spread, Finset.smul_sum]
    rw [h8]
    exact .sum fun j => ⟨(h2 j).1, (h2 j).2.1,
      (h2 j).2.2.trans fun p hp hpd => mem_iUnion.2 ⟨j, hp hpd⟩⟩
  · simp only [Finset.mul_sum, Finset.sum_mul, h3]
  · have h8 : normalField he u (fun _ => v) σ d foot (fun t y => ∑ j, η j t y) =
        fun t y => alphaPart (v y) (direction he u y) (∑ j, spread σ d foot (η j) t y) := by
      funext t y
      simp only [normalField, spread, Finset.smul_sum]
    rw [h8]
    show ∑ j, w' j t y = _
    by_cases hj : ∃ j, (t, y) ∈ Z' j
    · obtain ⟨j, hj⟩ := hj
      have h9 (i : Fin n) (hi : i ≠ j) : (t, y) ∉ Z' i := fun h => hi (hZd' i j _ h hj)
      rw [Finset.sum_eq_single j (fun i _ hi => hw0 i t y h0 (h9 i hi)) (by simp), h5 j t y h0]
      refine curveOperator_congr ?_
      filter_upwards [eventually_all.2 fun i : {i // i ≠ j} => hηZ i t y h0 (h9 i i.2)] with p hp
      rw [Finset.sum_eq_single j (fun i _ hi => hp ⟨i, hi⟩) (by simp)]
      rfl
    · push Not at hj
      rw [Finset.sum_eq_zero fun i _ => hw0 i t y h0 (hj i), curveOperator_congr
        (η' := fun _ _ => 0), curveOperator_zero]
      filter_upwards [eventually_all.2 fun i => hηZ i t y h0 (hj i)] with p hp
      rw [Finset.sum_eq_zero fun i _ => hp i]
      simp [alphaPart]
  · rw [hI h1 hη0 fun _ _ _ => rfl, hI hwt (fun j t y h0 hy => (hZ j).2.2.1 (hww j t y h0 hy)) hws,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h6 j
  · rw [hI (a := fun j t y => w' j t y - χ j (t, y) • w t y) (fun j => ?_) (fun j t y h0 hy => ?_)
      (fun t y h0 => ?_), hI hwt (fun j t y h0 hy => (hZ j).2.2.1 (hww j t y h0 hy)) hws,
      Finset.mul_sum]
    · exact Finset.sum_le_sum fun j _ => h7 j
    · exact ⟨(h4 j).1.sub (hwt j).1, (h4 j).2.1.sub (hwt j).2.1, subset_univ _⟩
    · by_contra h
      rw [hw0 j t y h0 h, zero_sub, neg_ne_zero] at hy
      exact h ((hZ j).2.2.1 (hww j t y h0 hy))
    · rw [Finset.sum_sub_distrib, ← hws t y h0]

end SeibergWitten.VortexSurface
