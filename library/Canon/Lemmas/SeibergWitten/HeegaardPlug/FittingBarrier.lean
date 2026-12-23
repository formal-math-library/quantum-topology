/-
Barriers in the flat balls that fit to an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsFlatBarrier

/-!
# Barriers that fit to a field

If the handles of an aligned field are small, then there are barriers in the flat balls about the
zeros that fit to the field.

## Main result

* `SeibergWitten.HeegaardPlug.exists_hasFlatBarrier`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin₀ : Set (S × ℝ)} {T L w d : ℝ}
  {F₀ : PlugField o ι a b c thin₀ T L} {F : PlugField o ι a b c thin T L} {A : Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ δ₀ r : ℝ}

/-- Larger constants in the conditions on the factor of a barrier. -/
theorem AlignedField.IsBarrierFactor.of_le {H : Handle w d} {μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {K K' C C' : ℝ} {j : Fin g ⊕ Fin g} {m : ℝ → ℝ}
    (h : N.IsBarrierFactor K C j m) (hK : K ≤ K') (hC : C' * K' ≤ C * K) :
    N.IsBarrierFactor K' C' j m :=
  { h with
    turn_mul_le := fun p hp ht => (h.turn_mul_le p hp ht).trans
      (mul_le_mul_of_nonneg_right hK (h.pos _ ht).2.le)
    le_turn_mul := fun p hp ht => hC.trans (h.le_turn_mul p hp ht)
    sq_mul_turn_mul_le := fun p hp ht => (h.sq_mul_turn_mul_le p hp ht).trans hK }

/-- **Barriers that fit to a field** exist, for small handles. -/
theorem exists_hasFlatBarrier [T2Space M] (hD : IsPlugDiagram a b c T)
    (hform : F.form = F₀.form) (hpage : F.page = F₀.page) (hwind : F.winding = F₀.winding)
    (hw : 0 < w) (hd : 0 < d) (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j))
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ₀ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z))
    (hε : 0 < ε) (hδ : δ ∈ Ioo 0 δ₀) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 1)
    (hr : r ^ 2 + (w * r / (π * F₀.scale ^ 2)) ^ 2 ≤ r₀ ^ 2) {τ : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
    (hτ : ∀ j, ContDiffOn ℝ ∞ (τ j) (Sum.elim F₀.lower F₀.upper j).source)
    (hτ0 : ∀ j, τ j 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ j, ∀ p ∈ (Sum.elim F₀.lower F₀.upper j).source,
      F₀.winding (Sum.elim F₀.lower F₀.upper j p) = exp (2 * π / T * (τ j p * I)) ∧
      (p ≠ 0 → 0 < zeroSign j * fderiv ℝ (τ j) p (p.1, -2 * p.2)))
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (he' : ∀ y, e y ≤ y ^ 2 ∧ (y ≠ 0 → 0 < e y))
    (heδ : ∀ y, |y| ≤ δ / 2 → e y = y ^ 2) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hA : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → |q.2| < s₀ →
      0 < backTime (zeroSign j) ε (τ j) q → Sum.elim F₀.lower F₀.upper j q ∈ interior A)
    (hdisj : Pairwise fun i j => Disjoint (Sum.elim F₀.lower F₀.upper i).target
      (Sum.elim F₀.lower F₀.upper j).target)
    (H : Handle w d) {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ p, H.radius (1 / 2) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 → G p =
      (π * (p 0 ^ 2 + p 1 ^ 2) * p 2 / w) ^ 2 * (1 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2))))
    (hG0 : ∀ p, p 2 ≠ 0 → 0 < G p ∧ fderiv ℝ G p (H.vector (H.field p) p) < 0) (B' : ℝ) :
    ∃ B > B', (∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| ≤ H.stretch t ^ 2 →
        neckPoint w H.radius (z, t) ∈ ball 0 B) ∧
      ∃ k > 0, ∀ k' ≥ k, ∀ C, ∃ M₀ > 0, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
        ∀ N : AlignedField F A H P ν ε δ μ B,
          N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) →
          N.HasFlatLines F₀.scale r (Sum.elim F₀.lower F₀.upper) →
          ∃ m u, N.HasFlatBarrier F₀.toExactField F₀.scale r r₀ s₀ B' (M₀ * μ ^ 3) (k' * μ) C
            (Sum.elim F₀.lower F₀.upper) (fun j => backTime (zeroSign j) ε (τ j)) e m G u := by
  have hr₀1 : r₀ ^ 2 < 1 := pow_lt_one₀ hr₀.1.le hr₀.2 two_ne_zero
  obtain ⟨B, hB, hneck, k, hk, h1⟩ := exists_isFlatBarrier (A := A) hD hform hpage hw hd hν hP hε hδ
    (hr.trans_lt hr₀1) hτ hτ0 hτF he he' heδ hr₀ hs₀ H hG hG' hG0 B'
  refine ⟨B, hB, hneck, k, hk, fun k' hk' C => ?_⟩
  have hk0 : 0 < k' := hk.trans_le hk'
  obtain ⟨M₀, hM₀, h1⟩ := h1 (|C| * k' / k)
  refine ⟨M₀, hM₀, ?_⟩
  have hsrc (j) : (Sum.elim F₀.lower F₀.upper j).source = {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1} :=
    (F₀.isFlatZero j).source_eq
  have ht (j) := contDiffOn_backTime (σ := zeroSign j) (ε := ε) (hτ j)
  -- the time at the handles
  have h2 (j) : ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), ε / 2 < backTime (zeroSign j) ε (τ j) q := by
    have h2 : (0 : ℂ × ℝ) ∈ (Sum.elim F₀.lower F₀.upper j).source := by simp [hsrc]
    refine ((ht j).continuousOn.continuousAt
      ((Sum.elim F₀.lower F₀.upper j).open_source.mem_nhds h2)).eventually_const_lt ?_
    rw [backTime, hτ0, sub_self, mul_zero, sub_zero]
    exact half_lt_self hε
  obtain ⟨κ, hκ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h2)
  have h3 : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < ε := (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h3, h1, eventually_mul_le_of_cube_eq F₀.scale_pos
    (lt_min (half_pos hκ) hr₀.1) B'] with μ hμ hμε h1 hl N hN hN'
  have hμ0 : 0 < μ := hμ
  obtain ⟨m, u, h4, h5⟩ := h1 N hN hN'
  refine ⟨m, u,
    { isFlatBarrier := h4
      isBarrierFactor := fun j => ?_
      form_eq := hform.symm
      isFlatZero := F₀.isFlatZero
      disjoint := hdisj
      isFlat := hN
      hasFlatLines := hN'
      sq_add_sq_le := hr
      sq_lt_one := hr₀1
      exists_eq_handle := fun j p hp => ?_
      contDiffOn_time := ht
      fderiv_time_neg := fun j q hq hq0 => ?_
      winding_eq := fun j q hq => ?_
      time_line := fun j p hp => ?_
      mem_interior := hA }⟩
  · refine (h5 j).of_le (mul_le_mul_of_nonneg_right hk' hμ0.le) ?_
    calc C * (k' * μ) ≤ |C| * (k' * μ) := by gcongr; exact le_abs_self C
      _ = |C| * k' / k * (k * μ) := by field_simp
  · obtain ⟨l, E, hl0, hlμ, hE, hE'⟩ := hN.exists_linear j
    obtain ⟨-, h6⟩ := hE' p (ball_subset_ball hB.le hp)
    have h7 : l * ‖p‖ ≤ min (κ / 2) r₀ :=
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hp).le hl0.le).trans (hl l hlμ)
    have h8 : ‖(E p).1‖ ^ 2 + (E p).2 ^ 2 = (l * ‖p‖) ^ 2 := by
      rw [(hE p).1, (hE p).2.1, mul_pow l ‖p‖, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      ring
    have h9 : 0 ≤ l * ‖p‖ := by positivity
    refine ⟨E p, h8 ▸ pow_le_pow_left₀ h9 (h7.trans (min_le_right _ _)) 2, h6.symm, ?_⟩
    have h10 : ‖E p‖ ≤ l * ‖p‖ := norm_prod_le_iff.2
      ⟨le_of_sq_le_sq (by linarith [sq_nonneg (E p).2]) h9,
        abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖(E p).1‖]) h9⟩
    have h11 := h2 (E p) (mem_ball_zero_iff.2 (by linarith [h7.trans (min_le_left _ _)])) j
    linarith
  · exact fderiv_backTime_neg (((hτ j).contDiffAt
      ((Sum.elim F₀.lower F₀.upper j).open_source.mem_nhds hq)).differentiableAt (by simp))
      ((hτF j q hq).2 hq0)
  · have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
    have h6 : 3 / 2 - zeroSign j * (1 / 2 - ε + backTime (zeroSign j) ε (τ j) q) = τ j q := by
      rw [backTime]
      linear_combination (τ j q - 3 / 2 + zeroSign j / 2) * hσ
    rw [hwind, (hτF j q hq).1, h6]
  · exact hN'.backTime_line hD hpage hw hd.le hμ0 hδ.1.le (hr.trans_lt hr₀1) (hτ j) (hτ0 j)
      (fun q hq => (hτF j q hq).1) hp

end SeibergWitten.HeegaardPlug
