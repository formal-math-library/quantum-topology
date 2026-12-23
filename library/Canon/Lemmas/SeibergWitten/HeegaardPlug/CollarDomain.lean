/-
The collars of the curves behind the pages of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteepFactor

/-!
# Narrow collars

Behind the pages of an aligned field the lines near a curve run to a handle. If the handles are
small, they are near the pages. The heights of the strips along the lines are bounded, and in narrow
strips the coordinates of the lines are defined.

## Main results

* `SeibergWitten.HeegaardPlug.exists_collarHeight_mem`: the heights.
* `SeibergWitten.HeegaardPlug.AlignedField.eventually_delay_le`: the handles are near the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_abs_im_lt`: the domains of the coordinates.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ B : ℝ}

/-- **Small handles** are near the pages. How small they have to be depends only on the lines at the
ends of the handles. -/
theorem AlignedField.eventually_delay_le (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
    (H : Handle w d) {D : ℝ} (hD : 0 < D) : ∀ᶠ μ in 𝓝[>] 0, ∀ {A : Set M} {H' : Handle w d} {B : ℝ}
      (N : AlignedField F A H' P ν ε δ μ B), H'.stretch = H.stretch → ∀ j, N.delay j ≤ D := by
  choose k hk hkν using fun j => (hν j).exists_eq_exp
  obtain ⟨K, hK⟩ := Finite.exists_le k
  set q := (H.stretch (d + 1) * Real.exp (-(d + 1))) ^ 2 with hq
  have hq0 : 0 < q := pow_pos (mul_pos (H.stretch_pos _) (Real.exp_pos _)) 2
  have h1 : Tendsto (fun μ : ℝ => |K| * ((2 * D * μ⁻¹) ^ 2 * Real.exp (-(2 * D * μ⁻¹)))) (𝓝[>] 0)
      (𝓝 (|K| * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity))).const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const (mul_pos (by positivity : 0 < (2 * D) ^ 2) hq0),
    self_mem_nhdsWithin] with μ h1 hμ A H' B N hH' j
  replace hμ : 0 < μ := hμ
  by_contra! h2
  have h3 := N.mul_exp_eq hδ hμ j (hkν j)
  rw [mul_pow, hH', ← hq] at h3
  have h4 : Real.exp (-2 * (N.delay j / μ)) ≤ Real.exp (-(2 * D * μ⁻¹)) := by
    refine Real.exp_le_exp.2 ?_
    have h5 := (mul_lt_mul_of_pos_right h2 (inv_pos.2 hμ)).le
    rw [div_eq_mul_inv]
    linarith
  have h5 : μ ^ 2 * q ≤ |K| * Real.exp (-(2 * D * μ⁻¹)) :=
    h3.symm.le.trans (mul_le_mul ((hK j).trans (le_abs_self K)) h4 (Real.exp_pos _).le
      (abs_nonneg K))
  have h6 : |K| * ((2 * D * μ⁻¹) ^ 2 * Real.exp (-(2 * D * μ⁻¹))) =
      (2 * D) ^ 2 * (μ⁻¹ ^ 2 * (|K| * Real.exp (-(2 * D * μ⁻¹)))) := by ring
  rw [h6, mul_lt_mul_iff_right₀ (by positivity), inv_pow, inv_mul_lt_iff₀ (by positivity)] at h1
  linarith

/-- **The heights** of the strips near the curves are bounded, and at the edges of the pages they do
not depend on the handle. -/
theorem exists_collarHeight_mem (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
    (H : Handle w d) : ∃ k : Fin g ⊕ Fin g → ℝ, (∀ j, 0 < k j) ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ j D,
      IsNeck H μ D (ν j) → let h := neckHeight H.stretch μ D
      0 < D ∧ h 0 = k j ∧ (∀ t ≤ μ / 16, collarHeight μ h t ≤ k j) ∧
        ∀ t, collarHeight μ h t ∈ Icc 0 (k j + 1) := by
  choose k hk _ h using fun j => (hν j).exists_neckHeight_eq hδ H
  refine ⟨k, hk, ?_⟩
  filter_upwards [eventually_all.2 fun j => h j 0 1 one_pos, self_mem_nhdsWithin] with μ h hμ j D hN
  replace hμ : 0 < μ := hμ
  obtain ⟨h1, h2, h3⟩ := h j D hN
  have h4 : μ / 16 ≤ D - μ * (d + 1) := by linarith [hN.le]
  have h0 : neckHeight H.stretch μ D 0 = k j := by
    rw [h2 0 (by linarith)]
    simp
  have hpos (t : ℝ) : 0 < neckHeight H.stretch μ D t := neckHeight_pos H.stretch_pos hμ.ne' t
  have h5 (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ D - μ * (d + 1)) : neckHeight H.stretch μ D t ≤ k j := by
    rw [h2 t ht']
    refine mul_le_of_le_one_right (hk j).le (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
  have h6 (t : ℝ) (ht : 0 ≤ t) : neckHeight H.stretch μ D t ≤ k j + 1 := by
    rcases le_total t (D - μ * (d + 1)) with h6 | h6
    · linarith [h5 t ht h6]
    · linarith [h3 t h6, hk j]
  have h7 (t : ℝ) (ht : t ≤ 0) : collarHeight μ (neckHeight H.stretch μ D) t = k j := by
    rw [collarHeight, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero, h0]
    have := div_nonpos_of_nonpos_of_nonneg (by linarith : 32 * t ≤ 0) hμ.le
    linarith
  have h8 (t : ℝ) : ∃ χ ∈ Icc (0 : ℝ) 1, collarHeight μ (neckHeight H.stretch μ D) t =
      (1 - χ) * k j + χ * neckHeight H.stretch μ D t := by
    refine ⟨_, ⟨Real.smoothTransition.nonneg (32 * t / μ - 1), Real.smoothTransition.le_one _⟩, ?_⟩
    rw [collarHeight, h0]
    ring
  refine ⟨by linarith, h0, fun t ht => ?_, fun t => ?_⟩
  · rcases le_total t 0 with h9 | h9
    · exact (h7 t h9).le
    · obtain ⟨χ, hχ, h10⟩ := h8 t
      rw [h10]
      nlinarith [h5 t h9 (ht.trans h4), hχ.1, hχ.2]
  · rcases le_total t 0 with h9 | h9
    · rw [h7 t h9]
      exact ⟨(hk j).le, by linarith⟩
    · obtain ⟨χ, hχ, h10⟩ := h8 t
      rw [h10]
      constructor
      · nlinarith [hpos t, hk j, hχ.1, hχ.2, mul_nonneg hχ.1 (hpos t).le,
          mul_nonneg (sub_nonneg.2 hχ.2) (hk j).le]
      · nlinarith [h6 t h9, hk j, hχ.1, hχ.2, mul_nonneg hχ.1 (sub_nonneg.2 (h6 t h9))]

namespace AlignedField

/-- **Narrow collars** lie in the domains of the lines. -/
theorem exists_abs_im_lt (hw : 0 < w) (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
    (hB : H.radius (d + 1) + 1 ≤ B) :
    ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ (N : AlignedField F A H P ν ε δ μ B) j (z : ℂ),
      ∀ t < N.delay j, |z.im| ≤ η * collarHeight μ (N.height j) t →
        |z.im| < δ * Real.exp (-2 * max t 0 / μ) := by
  obtain ⟨η₃, hη₃, hstrip⟩ := exists_forall_mem_strip (F := F) (A := A) (ε := ε) hw hδ hν hB
  obtain ⟨k, hk, h⟩ := exists_collarHeight_mem hδ hν H
  obtain ⟨K, hK⟩ := Finite.exists_le k
  have hK0 : 0 < |K| + 1 := by positivity
  refine ⟨min (η₃ / 2) (δ * Real.exp (-1) / (|K| + 1)), lt_min (half_pos hη₃) (by positivity),
    fun η hη => ?_⟩
  obtain ⟨h3, h4⟩ := le_min_iff.1 hη.2
  rw [le_div_iff₀ hK0] at h4
  filter_upwards [h, self_mem_nhdsWithin] with μ h hμ N j z t ht hz
  replace hμ : 0 < μ := hμ
  obtain ⟨-, -, h1, -⟩ := h j _ (N.isNeck hδ j)
  rcases le_or_gt t (μ / 16) with h2 | h2
  · calc |z.im| ≤ η * collarHeight μ (N.height j) t := hz
      _ ≤ η * |K| := mul_le_mul_of_nonneg_left ((h1 t h2).trans ((hK j).trans (le_abs_self K)))
        hη.1.le
      _ < η * (|K| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη.1
      _ ≤ δ * Real.exp (-1) := h4
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hδ.le
        rw [neg_mul, neg_div, neg_le_neg_iff, div_le_one hμ]
        linarith [max_le h2 (by positivity : 0 ≤ μ / 16)]
  · rw [collarHeight_eq hμ h2.le] at hz
    exact (hstrip μ hμ N j (z, t) ⟨⟨by linarith, ht⟩, hz.trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (neckHeight_pos H.stretch_pos hμ.ne' t))⟩).1.2

/-- The weight of the strips is bounded near the edges of the pages. -/
theorem exists_abs_collarWeight_le (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (B₁ : ℝ) :
    ∃ C, ∀ᶠ μ in 𝓝[>] 0, ∀ (N : AlignedField F A H P ν ε δ μ B) j, ∀ t ∈ Icc (-1) 0,
      |collarWeight B₁ μ d (N.delay j) (N.height j) t| ≤ C := by
  obtain ⟨k, hk, h⟩ := exists_collarHeight_mem hδ hν H
  obtain ⟨K, hK⟩ := Finite.exists_le k
  refine ⟨|B₁| * ((K + 1) * 2), ?_⟩
  filter_upwards [h, eventually_delay_le (F := F) (ε := ε) hδ hν H one_pos] with μ h hD N j t ht
  obtain ⟨hD0, -, -, h1⟩ := h j _ (N.isNeck hδ j)
  rw [collarWeight, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (C := K + 1)
    fun r _ => ?_).trans ?_
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_neckCut_le r)).trans ?_
    exact (Real.norm_of_nonneg (h1 r).1).trans_le (by linarith [(h1 r).2, hK j])
  · refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by linarith [hk j, hK j])
    · linarith [ht.2]
    · linarith [hD N rfl j, ht.1]

end AlignedField

end SeibergWitten.HeegaardPlug
