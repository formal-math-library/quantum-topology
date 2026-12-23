/-
Corrections on the balls of one colour.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Correction

/-!
# Corrections on the balls of one colour

The points of a fine grid in a chart are coloured by their residues modulo four.  The balls about
the points of one colour are disjoint, so a nearly parallel function can be corrected on all of them
at once.

## Main definition

* `SeibergWitten.FlowAsymptotics.gridCore`: the union of the balls of one colour.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_colour_correction`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The sum of vectors of which at most one is not zero. -/
theorem norm_sum_le_of_unique {ι V : Type*} [SeminormedAddCommGroup V] {Z : Finset ι} {f : ι → V}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ Z, ‖f i‖ ≤ B)
    (h : ∀ i ∈ Z, ∀ j ∈ Z, f i ≠ 0 → f j ≠ 0 → i = j) : ‖∑ i ∈ Z, f i‖ ≤ B := by
  by_cases h0 : ∃ i ∈ Z, f i ≠ 0
  · obtain ⟨i, hi, hi0⟩ := h0
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by_contra fun hj0 =>
      hji (h j hj i hi hj0 hi0)]
    exact hf i hi
  · rw [Finset.sum_eq_zero fun i hi => by_contra fun hi0 => h0 ⟨i, hi, hi0⟩, norm_zero]
    exact hB

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The point of the grid of spacing `t` at `p` with the coordinates `z`. -/
def gridPoint (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (z : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  p + t • WithLp.toLp 2 fun i => (z i : ℝ)

/-- Points of the grid of the same colour are far apart. -/
theorem disjoint_ball_gridPoint (p : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 < t)
    {z z' : Fin 3 → ℤ} (h : ∀ i, (z i : ZMod 4) = z' i) (hz : z ≠ z') :
    Disjoint (Metric.ball (gridPoint p t z) (2 * t)) (Metric.ball (gridPoint p t z') (2 * t)) := by
  refine Metric.ball_disjoint_ball ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have h1 : (4 : ℤ) ∣ z i - z' i := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub (z' i) (z i) 4).1 (h i).symm
  have h2 : (4 : ℝ) ≤ |(z i : ℝ) - z' i| := by
    have := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 h1)
    exact_mod_cast this
  rw [dist_eq_norm, gridPoint, gridPoint, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ht.le]
  set w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i => (z i : ℝ)) - WithLp.toLp 2 fun i => (z' i : ℝ)
  have h3 : (4 : ℝ) ≤ ‖w‖ := h2.trans ((le_of_eq (by simp [w])).trans (PiLp.norm_apply_le w i))
  nlinarith

/-- There are finitely many points of the grid in a ball. -/
theorem finite_gridPoint_mem (p : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 < t) (R : ℝ) :
    {z : Fin 3 → ℤ | gridPoint p t z ∈ Metric.closedBall p R}.Finite := by
  refine (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-⌈R / t⌉) ⌈R / t⌉).finite_toSet.subset
    fun z hz => Fintype.mem_piFinset.2 fun i => ?_
  have h1 : ‖t • (WithLp.toLp 2 fun i => (z i : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ≤ R := by
    have := mem_closedBall_iff_norm.1 hz
    rwa [gridPoint, add_sub_cancel_left] at this
  rw [norm_smul, Real.norm_of_nonneg ht.le, ← le_div_iff₀' ht] at h1
  have h2 : |(z i : ℝ)| ≤ R / t := (PiLp.norm_apply_le
    (WithLp.toLp 2 fun i => (z i : ℝ) : EuclideanSpace ℝ (Fin 3)) i).trans h1
  have h3 : |(z i : ℝ)| ≤ ⌈R / t⌉ := h2.trans (Int.le_ceil _)
  have h4 : |z i| ≤ ⌈R / t⌉ := by exact_mod_cast h3
  exact Finset.mem_Icc.2 (abs_le.1 h4)

/-- The union of the balls of one colour at the scale `1 / r`. -/
def gridCore (x₀ : Y) (p : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (ρ : Fin 3 → ZMod 4) (r : ℝ) : Set Y :=
  {y | ∃ z : Fin 3 → ℤ, (∀ i, (z i : ZMod 4) = ρ i) ∧
    gridPoint p (s / (4 * r)) z ∈ Metric.closedBall p (s / 2) ∧
      y ∈ (extChartAt (𝓡 3) x₀).symm ''
        Metric.closedBall (gridPoint p (s / (4 * r)) z) (s / (4 * r))}

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Corrections on the balls of one colour.** -/
theorem exists_colour_correction
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : Y → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, n y * n y = -1) (x₀ : Y)
    {p : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : 0 < s)
    (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt (𝓡 3) x₀).target) (ρ : Fin 3 → ZMod 4)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ M' η' : ℝ, 0 ≤ M' ∧ 0 < η' ∧ ∀ r ≥ 1, ∀ a : Fin 3 → Y → ℝ,
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a k)) → (∀ k y, |frameCurl he a k y| ≤ r ^ 2) →
        ∀ σ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ → (∀ y, ‖σ y‖ ≤ M) →
          (∀ k y, ‖twistedDeriv e n a k σ y‖ ≤ M * r) →
            ∃ σ' : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ' ∧ (∀ y, ‖σ y - σ' y‖ ≤ η) ∧
              (∀ k y, ‖twistedDeriv e n a k σ' y‖ ≤ M' * r) ∧
                ∀ y ∈ gridCore x₀ p s ρ r, η' ≤ ‖σ' y‖ := by
  obtain ⟨M₁, η₁, hη₁, hcorr⟩ := exists_correction he hn hn1 x₀ hs hs3 hM hη
  refine ⟨M + |M₁|, η₁, by positivity, hη₁, fun r hr a ha hcurl σ hσ hσM hσd => ?_⟩
  have hr0 : 0 < r := by linarith
  set t := s / (4 * r)
  have ht : 0 < t := by positivity
  have hZ := (finite_gridPoint_mem p ht (s / 2)).inter_of_right
    {z : Fin 3 → ℤ | ∀ i, (z i : ZMod 4) = ρ i}
  set Z := hZ.toFinset
  have hZm {z : Fin 3 → ℤ} (hz : z ∈ Z) : (∀ i, (z i : ZMod 4) = ρ i) ∧
      gridPoint p t z ∈ Metric.closedBall p (s / 2) := hZ.mem_toFinset.1 hz
  choose! τ hτ hτs hτδ hτd hτη using fun z (hz : z ∈ Z) =>
    hcorr r hr a ha hcurl (gridPoint p t z) (hZm hz).2 σ hσ hσM hσd
  have huniq {y : Y} {z z' : Fin 3 → ℤ} (hz : z ∈ Z) (hz' : z' ∈ Z) (hy : y ∈ tsupport (τ z))
      (hy' : y ∈ chartPatch (𝓡 3) x₀ (gridPoint p t z') (2 * t)) : z = z' := by
    by_contra hne
    exact (disjoint_ball_gridPoint p ht (fun i => ((hZm hz).1 i).trans ((hZm hz').1 i).symm)
      hne).le_bot ⟨(hτs z hz hy).2, hy'.2⟩
  have hsum : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ∑ z ∈ Z, τ z y :=
    contMDiff_finsetSum fun z hz => hτ z hz
  have hsumδ (y : Y) : ‖∑ z ∈ Z, τ z y‖ ≤ η :=
    norm_sum_le_of_unique hη.le (fun z hz => hτδ z hz y) fun z hz z' hz' h h' =>
      huniq hz hz' (subset_tsupport _ h) (hτs z' hz' (subset_tsupport _ h'))
  refine ⟨fun y => σ y - ∑ z ∈ Z, τ z y, hσ.sub hsum, fun y => ?_, fun k y => ?_, fun y hy => ?_⟩
  · rw [sub_sub_cancel]
    exact hsumδ y
  · have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h1 : twistedDeriv e n a k (fun y => σ y - ∑ z ∈ Z, τ z y) y =
        twistedDeriv e n a k σ y - ∑ z ∈ Z, twistedDeriv e n a k (τ z) y := by
      have h2 : frameDeriv e k (fun y => σ y - ∑ z ∈ Z, τ z y) y =
          frameDeriv e k σ y - ∑ z ∈ Z, frameDeriv e k (τ z) y := by
        rw [← frameDeriv_finsetSum e k Z fun z hz => (hτ z hz y).mdifferentiableAt h0]
        exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e k y))
          (((hσ y).mdifferentiableAt h0).hasMFDerivAt.sub
            ((hsum y).mdifferentiableAt h0).hasMFDerivAt).mfderiv
      simp only [twistedDeriv, h2, sub_mul, smul_sub, Finset.sum_mul, Finset.smul_sum,
        Finset.sum_sub_distrib]
      abel
    have h2 {z} (hz : twistedDeriv e n a k (τ z) y ≠ 0) : y ∈ tsupport (τ z) := by
      by_contra hy
      refine hz ?_
      rw [twistedDeriv, frameDeriv_eq_zero_of_notMem_tsupport e k hy,
        image_eq_zero_of_notMem_tsupport hy, zero_mul, smul_zero, sub_zero]
    have h3 : ‖∑ z ∈ Z, twistedDeriv e n a k (τ z) y‖ ≤ |M₁| * r :=
      norm_sum_le_of_unique (by positivity) (fun z hz => (hτd z hz k y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hr0.le)) fun z hz z' hz' h h' =>
          huniq hz hz' (h2 h) (hτs z' hz' (h2 h'))
    rw [h1]
    exact (norm_sub_le _ _).trans ((add_le_add (hσd k y) h3).trans_eq (add_mul _ _ _).symm)
  · obtain ⟨z, hzρ, hzp, x, hx, rfl⟩ := hy
    have hz : z ∈ Z := hZ.mem_toFinset.2 ⟨hzρ, hzp⟩
    have hxT : x ∈ (extChartAt (𝓡 3) x₀).target := by
      refine hs3 (Metric.mem_closedBall.2 ((dist_triangle x (gridPoint p t z) p).trans ?_))
      have h1 := Metric.mem_closedBall.1 hx
      have h2 := Metric.mem_closedBall.1 hzp
      have h3 : t ≤ s := div_le_self hs.le (by linarith)
      linarith
    have hxz : (extChartAt (𝓡 3) x₀).symm x ∈ chartPatch (𝓡 3) x₀ (gridPoint p t z) (2 * t) := by
      refine ⟨(extChartAt (𝓡 3) x₀).map_target hxT, ?_⟩
      rw [mem_preimage, (extChartAt (𝓡 3) x₀).right_inv hxT]
      exact Metric.closedBall_subset_ball (by linarith) hx
    simp only
    rw [Finset.sum_eq_single_of_mem z hz fun z' hz' hne => by_contra fun h =>
      hne (huniq hz' hz (subset_tsupport _ h) hxz)]
    exact hτη z hz x hx

end SeibergWitten.FlowAsymptotics
