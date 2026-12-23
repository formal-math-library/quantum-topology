/-
Functions of the time near the edges of the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Barrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm

/-!
# Functions of the time near the edges of the pages

The pages of an aligned field end near its zeros. There we can multiply a function of the time by a
cut-off function of the distance from the zeros, such that the product is constant near the points
that are far from the edges.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_isPageCutoff`: these functions.
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The logarithm gives the time. -/
private theorem exp_time {T : ℝ} (hT : 6 < T) {h t : ℝ} (ht : t ∈ Ioo 0 3) :
    exp (2 * π / T * (h + t * I)) ∈ slitPlane ∧
      T / (2 * π) * (log (exp (2 * π / T * (h + t * I)))).im = t := by
  have h1 : (2 * π / T * (h + t * I) : ℂ) = (2 * π / T * h : ℝ) + (2 * π / T * t : ℝ) * I := by
    push_cast
    ring
  have h2 : 2 * π / T * t < π := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos, ht.2]
  have h3 : 0 < 2 * π / T * t := mul_pos (by positivity) ht.1
  rw [h1, log_exp (by simp; linarith [Real.pi_pos]) (by simpa using h2.le), mem_slitPlane_iff,
    exp_add, ← ofReal_exp, im_ofReal_mul, exp_ofReal_mul_I_im]
  refine ⟨.inr (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h3 h2)).ne', ?_⟩
  simp
  field_simp

/-- Flat balls are contained in closed balls. -/
private theorem mem_closedBall_of_sq_le {r : ℝ} (hr : 0 ≤ r) {p : ℂ × ℝ}
    (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2) : p ∈ Metric.closedBall 0 r := by
  rw [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs]
  exact ⟨by nlinarith [norm_nonneg p.1, sq_nonneg p.2],
    abs_le_of_sq_le_sq (by nlinarith [norm_nonneg p.1]) hr⟩

/-- Cut-off functions for flat balls. -/
private theorem exists_cutoff [T2Space M] [CompactSpace M] {J : Type*} [Finite J] {r : ℝ}
    (hr : 0 < r) {f : J → OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ∀ j, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 → p ∈ (f j).source) :
    ∃ K : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ K ∧ (∀ x, K x ∈ Icc 0 1) ∧
      (∀ x, (∀ j, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 → f j p ≠ x) → ∀ᶠ y in 𝓝 x, K y = 0) ∧
        ∀ j, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ (r / 2) ^ 2 → ∀ᶠ y in 𝓝 (f j p), K y = 1 := by
  have h1 : IsOpen (⋃ j, f j '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2}) :=
    isOpen_iUnion fun j => (f j).isOpen_image_of_subset_source
      (isOpen_lt (by fun_prop) continuous_const) fun p (hp : _ < _) => hf j p hp.le
  have h2 {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ (r / 2) ^ 2) : ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2 := by
    nlinarith
  have h3 : IsClosed (⋃ j, f j '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ (r / 2) ^ 2}) := by
    have h3 : IsCompact {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ (r / 2) ^ 2} :=
      (isCompact_closedBall 0 (r / 2)).of_isClosed_subset (isClosed_le (by fun_prop)
        continuous_const) fun p => mem_closedBall_of_sq_le (by positivity)
    exact isClosed_iUnion_of_finite fun j => (h3.image_of_continuousOn
      ((f j).continuousOn.mono fun p hp => hf j p (h2 hp).le)).isClosed
  obtain ⟨K, hK0, hK1, hK⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    h1.isClosed_compl h3
    (disjoint_compl_left_iff_subset.2 (iUnion_mono fun j => image_mono fun p => h2))
  refine ⟨K, K.contMDiff, hK, fun x hx => ?_, fun j p hp => ?_⟩
  · refine eventually_nhdsSet_iff_forall.1 hK0 x fun h => ?_
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
    exact hx j p (le_of_lt hp) rfl
  · exact eventually_nhdsSet_iff_forall.1 hK1 _ (mem_iUnion.2 ⟨j, p, hp, rfl⟩)

/-- **Functions of the time** near the edges of the pages, cut off in the flat balls about the
zeros. -/
theorem PlugField.exists_isPageCutoff [T2Space M] [CompactSpace M] {thin₀ : Set (S × ℝ)}
    (F₀ : PlugField o ι a b c thin₀ T L) (hD : IsPlugDiagram a b c T) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
      {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
      {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B), F.winding = F₀.winding →
      ε ∈ Ioo 0 (1 / 16) → ∀ ℓ ∈ Ioo 0 (1 / 16), ∀ δ₁ ℓ₁ : ℝ,
      let φ := Sum.elim F₀.lower F₀.upper
      let O := (N.back (r / 2) 0 φ ∪ F.slab (1 + ε + ℓ) (2 - ε - ℓ))ᶜ
      (∀ j, ∀ z : ℂ, |z.im| < δ₁ → ∀ t ∈ Ioo (-ℓ) 0, N.edgePoint j (P j z) t ∈ F.page.source ∧
        F.page (N.edgePoint j (P j z) t) ∈ N.back (r / 2) ℓ₁ φ) →
      ∃ k : (ℝ → ℝ) → M → ℝ, ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ t, ψ t ∈ Icc 0 1) →
        (∀ t ≤ -ℓ / 2, ψ t = 0) → (∃ t₁ < 0, ∀ t ≥ t₁, ψ t = ψ 0) →
          N.IsPageCutoff (N.back r ℓ φ) O δ₁ ℓ ψ (k ψ) ∧ (∀ x ∈ N.back (r / 2) 0 φ, k ψ x = ψ 0) ∧
            (ψ 0 = 0 → ∀ x ∉ O, k ψ x = 0) ∧
              ∀ ψ' : ℝ → ℝ, (∀ t, ψ' t ≤ ψ t) → ∀ x, k ψ' x ≤ k ψ x := by
  have hT := hD.lt
  let f := Sum.elim F₀.lower F₀.upper
  let θ (x : M) : ℝ := T / (2 * π) * (log (F₀.winding x)).im
  have hθ {x : M} {h t : ℝ} (hx : F₀.winding x = exp (2 * π / T * (h + t * I)))
      (ht : t ∈ Ioo 0 3) : F₀.winding x ∈ slitPlane ∧ θ x = t := by
    have h1 := exp_time hT (h := h) ht
    rwa [← hx] at h1
  have hθc {x : M} (hx : F₀.winding x ∈ slitPlane) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ x := by
    have h1 := (contDiffAt_log (n := ∞) hx).restrict_scalars ℝ
    exact (contDiffAt_const.mul (imCLM.contDiff.contDiffAt.comp _ h1)).contMDiffAt.comp x
      F₀.contMDiff_winding.contMDiffAt
  obtain ⟨r₀, hr₀, hr⟩ : ∃ r₀ > 0, ∀ j, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r₀ ^ 2 →
      p ∈ (f j).source ∧ θ (f j p) ≠ 3 / 2 := by
    have h1 (j) : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), p ∈ (f j).source ∧ θ (f j p) ≠ 3 / 2 := by
      have h1 := F₀.zero_mem_source j
      obtain ⟨h2, h3⟩ := hθ (x := f j 0) (h := 0) (t := (3 - zeroSign j) / 2)
        (by simpa using F₀.winding_zero hD j) (by cases j <;> norm_num [zeroSign])
      refine .and ((f j).open_source.mem_nhds h1) (((hθc h2).continuousAt.comp
        ((f j).continuousAt h1)).eventually_ne (h3.trans_ne ?_))
      cases j <;> norm_num [zeroSign]
    obtain ⟨r₀, hr₀, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 h1)
    exact ⟨r₀, hr₀, fun j p hp => h2 (mem_closedBall_of_sq_le hr₀.le hp) j⟩
  refine ⟨r₀, hr₀, fun r hrr thin F A w d H P ν ε δ μ B N hF hε ℓ hℓ δ₁ ℓ₁ => ?_⟩
  intro φ O hP
  have hball {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2) :
      p ∈ (f j).source ∧ θ (f j p) ≠ 3 / 2 ∧ ∃ t ∈ Ioo (3 / 4 : ℝ) (9 / 4),
        F₀.winding (f j p) = exp (2 * π / T * (t * I)) := by
    obtain ⟨h1, h2⟩ := hr j p (hp.trans (pow_le_pow_left₀ hrr.1.le hrr.2 2))
    exact ⟨h1, h2, F₀.winding_handles _ (F₀.target_subset j ((f j).map_source h1))⟩
  have hpage {q : S × ℝ} (hq : q ∈ F.page.source) : θ (F.page q) = q.2 := by
    have h1 : q.2 ∈ Ioo (3 / 4 : ℝ) (9 / 4) := (F.page_source ▸ hq).2.1
    exact (hθ (hF ▸ F.winding_page q hq) ⟨by linarith [h1.1], by linarith [h1.2]⟩).2
  let u (x : M) : ℝ := |θ x - 3 / 2| - 1 / 2 + ε
  obtain ⟨K, hKs, hK, hK0, hK1⟩ := exists_cutoff hrr.1 (f := f) fun j p hp => (hball hp).1
  refine ⟨fun ψ x => K x * ψ (u x), fun ψ hψ hψ1 hψ0 hψt => ?_⟩
  obtain ⟨t₁, ht₁, hψt⟩ := hψt
  have hu (x : M) : u x = |θ x - 3 / 2| - 1 / 2 + ε := rfl
  have huc {x : M} (hx : F₀.winding x ∈ slitPlane) : ContinuousAt u x := by
    have h1 := (hθc hx).continuousAt
    fun_prop
  have h1 (x : M) (hx : x ∈ N.back (r / 2) 0 φ) : ∀ᶠ y in 𝓝 x, K y * ψ (u y) = ψ 0 := by
    obtain ⟨⟨j, p, hp, rfl⟩, h2⟩ := hx
    obtain ⟨-, -, t, ht, h3⟩ := hball (j := j) (hp.trans (by nlinarith [hrr.1]))
    obtain ⟨h4, h5⟩ := hθ (h := 0) (by simpa using h3) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h6 : 0 ≤ u (f j p) := by
      by_contra h6
      have h7 : |t - 3 / 2| < 1 / 2 - ε := by
        rw [← h5]
        linarith [not_le.1 h6, hu (f j p)]
      obtain ⟨h8, h9⟩ := abs_lt.1 h7
      have h10 : f j p ∈ F.page.target := by
        refine F.mem_page _ (t * I) ?_ (hF ▸ h3)
        rw [mul_I_im, ofReal_re]
        exact ⟨by linarith [hε.1], by linarith [hε.1]⟩
      have h11 := hpage (F.page.map_target h10)
      rw [F.page.right_inv h10, h5] at h11
      exact h2 _ (F.page.map_target h10) (h11 ▸ ⟨by linarith, by linarith⟩) (F.page.right_inv h10)
    filter_upwards [hK1 j p hp, (huc h4).eventually (lt_mem_nhds (ht₁.trans_le h6))] with y h7 h8
    rw [h7, one_mul, hψt _ h8.le]
  have h2 (x : M) (hx : x ∈ F.slab (1 + ε + ℓ) (2 - ε - ℓ)) : ∀ᶠ y in 𝓝 x, K y * ψ (u y) = 0 := by
    by_cases h0 : F.winding x = 0
    · refine (hK0 x fun j p hp h2 => ?_).mono fun y hy => mul_eq_zero_of_left hy _
      obtain ⟨-, -, t, -, h3⟩ := hball (j := j) hp
      exact exp_ne_zero _ (h3.symm.trans (hF ▸ h2 ▸ h0))
    · obtain ⟨h, t, ht, h2⟩ := F.exists_winding_eq (by linarith) hx h0
      obtain ⟨h3, h4⟩ := hθ (hF ▸ h2)
        ⟨by linarith [ht.1, hε.1, hℓ.1], by linarith [ht.2, hε.1, hℓ.1]⟩
      have h5 : u x < -ℓ / 2 := by
        have h5 : |t - 3 / 2| ≤ 1 / 2 - ε - ℓ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [← h4] at h5
        linarith [hℓ.1, hu x]
      exact ((huc h3).eventually (gt_mem_nhds h5)).mono fun y hy =>
        mul_eq_zero_of_right _ (hψ0 _ (le_of_lt hy))
  refine ⟨⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun j z t hz ht => ?_⟩,
    fun x hx => (h1 x hx).self_of_nhds, fun h0 x hx => ?_, fun ψ' hψ' x => ?_⟩
  · by_cases h3 : ∃ j, ∃ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ f j p = x
    · obtain ⟨j, p, hp, rfl⟩ := h3
      obtain ⟨-, h3, t, ht, h4⟩ := hball (j := j) hp
      have h5 := hθc (hθ (h := 0) (by simpa using h4) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      have h6 : ContDiffAt ℝ ∞ (fun t => |t - 3 / 2|) (θ (f j p)) :=
        (contDiffAt_abs (sub_ne_zero.2 h3)).comp (θ (f j p)) (contDiffAt_id.sub contDiffAt_const)
      exact hKs.contMDiffAt.mul ((hψ.contDiffAt.comp _
        ((h6.sub contDiffAt_const).add contDiffAt_const)).contMDiffAt.comp _ h5)
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
        (hK0 x fun j p hp hx => h3 ⟨j, p, hp, hx⟩).mono fun y hy => mul_eq_zero_of_left hy _
  · exact ⟨mul_nonneg (hK x).1 (hψ1 _).1, mul_le_one₀ (hK x).2 (hψ1 _).1 (hψ1 _).2⟩
  · by_cases h3 : ∃ j, ∃ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ f j p = x
    · have h4 := not_and.1 hx h3
      push Not at h4
      obtain ⟨q, hq, h5, rfl⟩ := h4
      have h6 : u (F.page q) ≤ -ℓ / 2 := by
        have h6 : |q.2 - 3 / 2| ≤ 1 / 2 - ε - ℓ := abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩
        rw [← hpage hq] at h6
        linarith [hℓ.1, hu (F.page q)]
      exact mul_eq_zero_of_right _ (hψ0 _ h6)
    · exact mul_eq_zero_of_left (hK0 x fun j p hp hx => h3 ⟨j, p, hp, hx⟩).self_of_nhds _
  · rcases not_not.1 hx with hx | hx
    · filter_upwards [h1 x hx] with y hy
      exact hy.trans (h1 x hx).self_of_nhds.symm
    · filter_upwards [h2 x hx] with y hy
      exact hy.trans (h2 x hx).self_of_nhds.symm
  · obtain ⟨h3, ⟨i, p, hp, h4⟩, -⟩ := hP j z hz t ht
    have h5 : u (N.pageLine j (z, t)) = t := by
      have h5 : θ (N.pageLine j (z, t)) = 3 / 2 - zeroSign j * (1 / 2 - ε + t) := hpage h3
      have h6 : |θ (N.pageLine j (z, t)) - 3 / 2| = 1 / 2 - ε + t := by
        rw [h5, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (a := 1 / 2 - ε + t)
          (by linarith [ht.1, hε.2, hℓ.2])]
        cases j <;> simp [zeroSign]
      linarith [hu (N.pageLine j (z, t))]
    have h6 : K (N.pageLine j (z, t)) = 1 :=
      (congrArg K h4.symm).trans (hK1 i p hp).self_of_nhds
    change K _ * ψ (u _) = ψ t
    rw [h5, h6, one_mul]
  · rcases not_not.1 hx with hx | hx
    exacts [(h1 x hx).self_of_nhds.trans h0, (h2 x hx).self_of_nhds]
  · exact mul_le_mul_of_nonneg_left (hψ' _) (hK x).1

end SeibergWitten.HeegaardPlug
