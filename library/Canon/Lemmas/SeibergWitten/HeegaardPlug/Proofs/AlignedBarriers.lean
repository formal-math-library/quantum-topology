/-
Aligned fields with barriers in the flat balls about the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DisjointBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsAlignedField

/-!
# Aligned fields with barriers

The aligned fields of a thinning sequence can be chosen such that there are barriers behind the
pages, in small balls about the zeros.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_barrier`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} [RiemannSurface S] [T2Space M]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
  [CompactSpace S] [CompactSpace M]

/-- **Aligned fields with barriers exist**, if the frames of a thinning sequence are multiples of
each other near the zeros. They are joined to the fields of the sequence: if these have mild zeros,
nothing grows on the way from the one to the other. -/
theorem IsThinning.exists_barrier (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
    (hT : (F 0).HasTime) (hw : 0 < w) (hfe : ∀ n x, (F 0).field x = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ k, (F n).frame k y = r • (F 0).frame k y) :
    ∃ (A : ℕ → Set M) (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ)
      (δ₀ : ℝ), IsAligning F w A P ν ε δ δ₀ ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ δ₁ in 𝓝[>] (0 : ℝ), ∀ d > 0, ∀ H : Handle w d, ∀ᶠ n in atTop,
        ∀ H' : Handle w d, H'.stretch = H.stretch → H'.radius = H.radius → H'.core = H.core →
          ∀ᶠ B in atTop, ∃ ℓ > 0, ∃ κ > 0, ∃ k > 0, ∀ C, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
            ∃ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B,
              N.HasBarrier r δ₁ ℓ (F 0).scale (Sum.elim (F 0).lower (F 0).upper) κ (k * μ) C ∧
              ((F n).HasMildZeros → ∃ G : ℝ → ExactField o, IsGrowing G 0 ∧
                G 0 = (F n).toExactField ∧ (G 1).form = (F n).form ∧ (G 1).frame = N.frame) := by
  obtain ⟨A, P, ν, ε, δ, δ₀, hA, hfr, h⟩ := hF.exists_alignedField hD hw hfe
  obtain ⟨q, hq, hP⟩ := hA.exists_hasCollar
  choose τ hτ hτ0 hτF using fun j => (F 0).exists_time hD hT j
  replace hτF (j) (p) (hp : p ∈ (Sum.elim (F 0).lower (F 0).upper j).source) :=
    And.intro (hτF j p hp).1 (hτF j p hp).2.2
  have hdisj : Pairwise fun i j => Disjoint (Sum.elim (F 0).lower (F 0).upper i).target
      (Sum.elim (F 0).lower (F 0).upper j).target := fun i j hij =>
    ((F 0).isFlatZero i).disjoint_target ((F 0).isFlatZero j) (F 0).scale_pos
      (by cases i <;> simp [zeroSign]) (((F 0).injective_zero hD hw hq hq hP).ne hij)
  refine ⟨A, P, ν, ε, fun n => δ n / 4, δ₀,
    { hA with
      pos_right := fun n => by linarith [hA.pos_right n]
      tendsto_right := by simpa using hA.tendsto_right.div_const 4 }, ?_⟩
  -- the time near the zeros
  have h1 (j) : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), |τ j p - (3 - zeroSign j) / 2| < 1 / 8 := by
    have h1 : (0 : ℂ × ℝ) ∈ (Sum.elim (F 0).lower (F 0).upper j).source := by
      rw [((F 0).isFlatZero j).source_eq]
      simp
    have h2 := ((hτ j).continuousOn.continuousAt
      ((Sum.elim (F 0).lower (F 0).upper j).open_source.mem_nhds h1)).sub_const
        ((3 - zeroSign j) / 2)
    refine h2.abs.eventually_lt_const ?_
    rw [hτ0, sub_self, abs_zero]
    norm_num
  obtain ⟨κ, hκ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h1)
  have hev {x : ℝ} (hx : 0 < x) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < x :=
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev hκ, hev (by norm_num : (0 : ℝ) < 1 / 4)]
    with r hr hrκ hr4
  have hr0 : 0 < r := hr
  -- the pages near the zeros
  choose δ' hδ' t hpt using fun j =>
    (hP j).exists_form_eq_near hD hw hq hq (hτ j) (hτ0 j) (hτF j) (half_pos hr0)
  choose ht hpages using hpt
  obtain ⟨⟨t₁, ht₁⟩, htt⟩ := Finite.exists_ge fun j => (⟨t j, ht j⟩ : Ioi (0 : ℝ))
  replace htt (j) : t₁ ≤ t j := htt j
  replace ht₁ : 0 < t₁ := ht₁
  filter_upwards [eventually_all.2 fun j => hev (hδ' j)] with δ₁ hδ₁ d hd H
  -- the lines behind the pages
  obtain ⟨x, hx, hxr⟩ : ∃ x > 0, x ^ 2 + (w * x / (π * (F 0).scale ^ 2)) ^ 2 ≤ (2 * r) ^ 2 := by
    have h2 : Continuous fun x : ℝ => x ^ 2 + (w * x / (π * (F 0).scale ^ 2)) ^ 2 := by fun_prop
    obtain ⟨x, hx, hx0⟩ := (((h2.tendsto' 0 0 (by simp)).eventually_le_const
      (by positivity : 0 < (2 * r) ^ 2)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) |>.exists
    exact ⟨x, hx0, hx⟩
  have hδw : Tendsto (fun n => 8 * g * w * δ n ^ 2) atTop (𝓝 0) := by
    simpa using (hA.tendsto_right.pow 2).const_mul (8 * g * w)
  filter_upwards [h d hd H x hx, hfr q hq, hA.tendsto.eventually_lt_const
    (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (half_pos ht₁)), hA.tendsto_right.eventually_lt_const
    (lt_min (by norm_num : (0 : ℝ) < 1 / 4) hA.pos), hδw.eventually_lt_const one_pos]
    with n hN hfrn hεn hδn hδw H' hs hr' hc
  have hεn0 := hA.pos_left n
  have hδn0 := hA.pos_right n
  obtain ⟨hεn, hεt⟩ := lt_min_iff.1 hεn
  obtain ⟨hδn, hδn'⟩ := lt_min_iff.1 hδn
  obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, hfrn⟩ := hfrn
  choose s₀ hs₀ hsA using fun j => (hfrn j).exists_forall_mem_interior hD
    ((hP j).mono hρ₁.2 hρ₂.2) (hA.isClosed n) hw hρ₁.1 (by positivity) (hτ j) (hτ0 j) (hτF j)
  obtain ⟨⟨s₁, hs₁⟩, hss⟩ := Finite.exists_ge fun j => (⟨s₀ j, hs₀ j⟩ : Ioi (0 : ℝ))
  replace hss (j) : s₁ ≤ s₀ j := hss j
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
  let ℓ := min (δ n / 8) (min (1 / 16) (t₁ / 4))
  have hℓ : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ δ n / 8 := min_le_left _ _
  have hℓ2 : ℓ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hℓ3 : ℓ ≤ t₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hAs (j) (p : ℂ × ℝ) (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ (2 * r) ^ 2) (hps : |p.2| < s₁)
      (hpt : 0 < backTime (zeroSign j) (ε n) (τ j) p) :
      Sum.elim (F 0).lower (F 0).upper j p ∈ interior (A n) := by
    refine hsA j p (by nlinarith) (hps.trans_le (hss j)) ?_
    rw [backTime] at hpt
    rcases hσ j with h2 | h2 <;> rw [h2] at hpt ⊢ <;> linarith
  have hrt (j) (p : ℂ × ℝ) (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2) :
      |backTime (zeroSign j) (ε n) (τ j) p| < 1 / 4 := by
    have h2 : ‖p‖ ≤ r := norm_prod_le_iff.2
      ⟨le_of_sq_le_sq (by linarith [sq_nonneg p.2]) hr0.le,
        abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖p.1‖]) hr0.le⟩
    have h3 := abs_lt.1 (h1 p (mem_ball_zero_iff.2 (h2.trans_lt hrκ)) j)
    rw [backTime, abs_lt]
    rcases hσ j with h4 | h4 <;> rw [h4] at h3 ⊢ <;> constructor <;> linarith
  obtain ⟨κ', hκ', e, hB⟩ := exists_isBarrier (A := A n) (F₀ := F 0) (F := F n) hD (hF.form_eq n)
    (hF.page_eq n) (hF.winding_eq n) hw hd hA.isSqueeze (fun j => (hA.isCollar j).injective_mfderiv)
    ⟨hεn0, hεn⟩ ⟨hδn0, hδn'⟩ hδn.le hδw (r₀ := 2 * r) ⟨by positivity, by linarith⟩ hxr hτ hτ0 hτF
    (hA.isClosed n) (hA.handles_subset n) hs₁ hAs hdisj (r' := r) ⟨hr0.le, by linarith⟩ hrt
    ⟨hℓ, by linarith⟩ (by linarith) (δ₁ := δ₁) (by linarith : ε n + ℓ < t₁)
    (fun j z hz t' ht' => hpages j z (hz.trans (hδ₁ j)) t' ⟨ht'.1, ht'.2.trans_le (htt j)⟩) H'
  filter_upwards [hB] with B hB
  obtain ⟨B₁, k, hk, hB⟩ := hB
  refine ⟨ℓ, hℓ, κ', hκ', k, hk, fun C => ?_⟩
  filter_upwards [hB C, hN H' hc hr' hs B₁] with μ h3 ⟨N, h4, h5, h6⟩
  obtain ⟨N', h7, hv, h8, m, f, α, h9⟩ := h3 N h4 h5
  refine ⟨N', ⟨h7, ⟨e, m, f, α, h9⟩, hv⟩, fun h10 => ?_⟩
  obtain ⟨G, h11, h12, h13, h14⟩ := h10.exists_isGrowing (h6.trans h8)
  exact ⟨G, h11, h12, h13 1, h14⟩

end SeibergWitten.HeegaardPlug
