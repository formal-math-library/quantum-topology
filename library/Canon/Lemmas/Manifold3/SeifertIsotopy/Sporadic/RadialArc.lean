/-
An embedded arc near a simple path with radial ends in two discs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelArc

/-!
# An arc between two centres

A simple path of a level from a point near the centre of one disc to a point near the centre of
another is followed by a smooth embedded arc. Inside the discs the arc is continued to the centres,
as a radius at unit speed after turns that may be prescribed by logarithms.

## Main results

* `Manifold3.SeifertIsotopy.exists_radial_arc`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {h : M → ℝ} {T : ℝ}

/-- **An arc with radial ends and prescribed turns.** Near the path `x`, whose ends are near the
centres of two discs, there is an arc `A` up to a time `w₂`. For every logarithm of its end in the
second disc it has a time `w₀` in the first disc so that, for every logarithm there, its part over
`[w₀, w₂]` lies in a curve `C` that runs from centre to centre, begins and ends as a radius
at unit speed and has in the discs lifts with these values. -/
theorem exists_radial_arc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) {q₀ q₂ : ℂ → M} {Q₀ Q₂ : M → ℂ}
    {O₀ O₂ : Set M} {R₀ R₂ r₀ r₂ : ℝ} (hq₀ : IsLevelDisc h T q₀ Q₀ O₀ R₀)
    (hq₂ : IsLevelDisc h T q₂ Q₂ O₂ R₂) (hdisj : Disjoint (q₀ '' ball 0 R₀) (q₂ '' ball 0 R₂))
    {K : Set M} (hK : IsClosed K) (hK₀ : ∀ y ∈ q₀ '' ball 0 R₀, y ∈ K → y = q₀ 0)
    (hK₂ : ∀ y ∈ q₂ '' ball 0 R₂, y ∈ K → y = q₂ 0) (hr₀ : 0 < r₀) (hr₀R : r₀ < R₀)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R₂) {x : ℝ → M} {e₀ e₂ : ℝ} (he : e₀ < e₂)
    (hx : ContinuousOn x (Icc e₀ e₂)) (hxt : ∀ u ∈ Icc e₀ e₂, h (x u) = T)
    (hxi : InjOn x (Icc e₀ e₂)) (hxK : ∀ u ∈ Icc e₀ e₂, x u ∉ K) {N : Set M} (hN : IsOpen N)
    (hxN : ∀ u ∈ Icc e₀ e₂, x u ∈ N) (hx₀ : x e₀ ∈ q₀ '' closedBall 0 (r₀ / 4))
    (hx₂ : x e₂ ∈ q₂ '' closedBall 0 (r₂ / 4)) :
    ∃ (A : ℝ → M) (v₀ w₂ : ℝ), v₀ < w₂ ∧ ContinuousOn A (Icc v₀ w₂) ∧
      (∀ u ∈ Icc v₀ w₂, A u ∈ N ∧ h (A u) = T ∧ A u ∉ K) ∧
      A w₂ ∈ q₂ '' closedBall 0 (r₂ / 2) ∧
      ∀ L₂ : ℂ, Complex.exp L₂ = Q₂ (A w₂) → ∃ w₀ ∈ Ico v₀ w₂,
        A w₀ ∈ q₀ '' closedBall 0 (r₀ / 2) ∧ ∀ L₀ : ℂ, Complex.exp L₀ = Q₀ (A w₀) →
        ∃ (C : ℝ → M) (J : Set ℝ) (c₀ c₂ κ : ℝ) (Λ₀ Λ₂ : ℝ → ℂ), IsLevelCurve h T C J ∧
          c₀ < w₀ ∧ w₂ < c₂ ∧ Icc c₀ c₂ ⊆ J ∧ 0 < κ ∧ EqOn C A (Icc w₀ w₂) ∧
          (∀ u ∈ Ioo c₀ c₂, C u ∉ K) ∧
          (ContinuousOn Λ₀ (Ioc c₀ w₀) ∧ Λ₀ w₀ = L₀ ∧
            (∀ u ∈ Ioc c₀ w₀, C u = q₀ (Complex.exp (Λ₀ u)) ∧ (Λ₀ u).re < Real.log R₀) ∧
            (∀ u ∈ Icc c₀ (c₀ + κ), C u = q₀ ((u - c₀ : ℝ) : ℂ)) ∧
            ∀ u ∈ Ioc c₀ (c₀ + κ), (Λ₀ u).im = 0) ∧
          ContinuousOn Λ₂ (Ico w₂ c₂) ∧ Λ₂ w₂ = L₂ ∧
            (∀ u ∈ Ico w₂ c₂, C u = q₂ (Complex.exp (Λ₂ u)) ∧ (Λ₂ u).re < Real.log R₂) ∧
            (∀ u ∈ Icc (c₂ - κ) c₂, C u = q₂ ((c₂ - u : ℝ) : ℂ)) ∧
            ∀ u ∈ Ico (c₂ - κ) c₂, (Λ₂ u).im = 0 := by
  obtain ⟨A, J, a, b, hA, hab, habJ, hAa, hAb, hAN⟩ :=
    exists_levelCurve_join hh hreg he hx hxt hxi (hN.sdiff hK) fun u hu => ⟨hxN u hu, hxK u hu⟩
  obtain ⟨ρ₂, hρ₂, v₂, hv₂, hv₂O, hv₂ρ, hd₂, hout₂⟩ := hA.exists_first_crossing hq₂ hab.le habJ
    (by linarith : 0 ≤ r₂ / 4) (by linarith : r₂ / 4 < r₂ / 3) (by linarith)
    (by
      rw [hAa]
      exact fun hm => disjoint_left.1 hdisj
        (image_mono (closedBall_subset_ball (by linarith)) hx₀)
        (image_mono (closedBall_subset_ball (by linarith)) hm))
    (hAb ▸ hx₂)
  have hv₂q : A v₂ ∈ q₂ '' ball 0 R₂ :=
    (hq₂.mem_image_iff le_rfl).2 ⟨hA.level _ (habJ ⟨hv₂.1.le, hv₂.2.le⟩), hv₂O, by
      rw [hv₂ρ]
      linarith [hρ₂.2]⟩
  obtain ⟨ρ₀, hρ₀, v', hv', hv'O, hv'ρ, hd₀, hout₀⟩ := hA.comp_neg.exists_first_crossing hq₀
    (a := -v₂) (b := -a) (neg_le_neg hv₂.1.le)
    (fun u hu => habJ ⟨by linarith [hu.2], by linarith [hu.1, hv₂.2]⟩)
    (by linarith : 0 ≤ r₀ / 4) (by linarith : r₀ / 4 < r₀ / 3) (by linarith)
    (by
      simp only [neg_neg]
      exact fun hm => disjoint_left.1 hdisj
        (image_mono (closedBall_subset_ball (by linarith)) hm) hv₂q)
    (by simp only [neg_neg]; exact hAa ▸ hx₀)
  set v₀ := -v'
  have hv₀v₂ : a < v₀ ∧ v₀ < v₂ := ⟨by linarith [hv'.2], by linarith [hv'.1]⟩
  obtain ⟨w₂, hw₂, hw₂O, hw₂0, hend₂⟩ := hA.exists_radialEnd hq₂ (a := v₀) (v := v₂)
    (w₀ := (v₀ + v₂) / 2) (ρ := ρ₂) (ρ₁ := r₂ / 2) (by linarith [hv₀v₂.2])
    (by linarith [hv₀v₂.2]) (fun u hu => habJ ⟨by linarith [hu.1], by linarith [hu.2, hv₂.2]⟩)
    (by linarith [hρ₂.1]) (by linarith [hρ₂.2]) (by linarith) hv₂O hv₂ρ hd₂
    fun u hu => hout₂ u ⟨by linarith [hu.1], hu.2⟩
  have hw₂v₀ : v₀ < w₂ := by linarith [hw₂.1, hv₀v₂.2]
  -- a logarithm of the second end, to place the first
  obtain ⟨A', J', c', -, -, hA', hc', hJ', -, hA'A, -, hA'B, -, -, -, -, -⟩ :=
    hend₂ (Complex.log (Q₂ (A w₂))) (Complex.exp_log hw₂0) 0
  have hw₂B : A w₂ ∈ q₂ '' closedBall 0 (r₂ / 2) :=
    hA'A w₂ le_rfl ▸ image_mono ball_subset_closedBall (hA'B w₂ ⟨le_rfl, by linarith [hw₂.2]⟩)
  have hAI : ∀ u ∈ Icc v₀ w₂, u ∈ Icc a b := fun u hu =>
    ⟨by linarith [hu.1, hv₀v₂.1], by linarith [hu.2, hw₂.2, hv₂.2]⟩
  refine ⟨A, v₀, w₂, hw₂v₀, hA.smooth.continuousOn.mono fun u hu => habJ (hAI u hu),
    fun u hu => ⟨(hAN u (hAI u hu)).1, hA.level u (habJ (hAI u hu)), (hAN u (hAI u hu)).2⟩,
    hw₂B, fun L₂ hL₂ => ?_⟩
  obtain ⟨A₂, J₂, c₂, κ₂, Λ₂, hA₂, hc₂, hJ₂, hκ₂, hA₂A, -, hA₂B, hΛ₂, hΛ₂w, hΛ₂v, hA₂end,
    hΛ₂im⟩ := hend₂ L₂ hL₂ 0
  -- the first end is turned on the continued arc
  have hw₂c : w₂ < c₂ := by linarith [hw₂.2]
  have heq : ∀ u, -w₂ ≤ u → A₂ (-u) = A (-u) := fun u hu => hA₂A _ (by linarith)
  have hv'2 : -w₂ < v' := by linarith [hw₂v₀]
  obtain ⟨w', hw', hw'O, hw'0, hend₀⟩ := hA₂.comp_neg.exists_radialEnd hq₀ (a := -c₂)
    (v := v') (w₀ := -w₂) (ρ := ρ₀) (ρ₁ := r₀ / 2) (by linarith) hv'2
    (fun u hu => hJ₂ ⟨by linarith [hu.2], by linarith [hu.1]⟩) (by linarith [hρ₀.1])
    (by linarith [hρ₀.2]) (by linarith) (by rw [heq v' hv'2.le]; exact hv'O)
    (by rw [heq v' hv'2.le]; exact hv'ρ) (by
      have hev : (fun u => ‖Q₀ (A₂ (-u))‖) =ᶠ[𝓝 v'] fun u => ‖Q₀ (A (-u))‖ := by
        filter_upwards [Ioi_mem_nhds hv'2] with u hu
        rw [heq u (le_of_lt hu)]
      rw [hev.deriv_eq]
      exact hd₀) fun u hu => by
      rcases le_or_gt (-w₂) u with h1 | h1
      · rw [heq u h1]
        exact hout₀ u ⟨by linarith [hw₂.2], hu.2⟩
      · exact fun hm => disjoint_left.1 hdisj
          (image_mono (closedBall_subset_ball (by linarith [hρ₀.2])) hm)
          (image_mono (ball_subset_ball (by linarith))
            (hA₂B _ ⟨by linarith, by linarith [hu.1]⟩))
  set w₀ := -w'
  have hw₀ : v₀ < w₀ ∧ w₀ < w₂ := ⟨by linarith [hw'.2], by linarith [hw'.1]⟩
  have hA₂w₀ : A₂ w₀ = A w₀ := hA₂A _ hw₀.2.le
  obtain ⟨A'', J'', c'', -, -, -, hc'', -, -, hA''A, -, hA''B, -, -, -, -, -⟩ :=
    hend₀ (Complex.log (Q₀ (A₂ (-w')))) (Complex.exp_log hw'0) 0
  have hw₀B : A₂ w₀ ∈ q₀ '' closedBall 0 (r₀ / 2) :=
    hA''A w' le_rfl ▸ image_mono ball_subset_closedBall (hA''B w' ⟨le_rfl, by linarith [hw'.2]⟩)
  refine ⟨w₀, ⟨hw₀.1.le, hw₀.2⟩, hA₂w₀ ▸ hw₀B, fun L₀ hL₀ => ?_⟩
  obtain ⟨C', J₃, c', κ₀, Λ₀, hC', hc', hJ₃, hκ₀, hC'A, -, -, hΛ₀, hΛ₀w, hΛ₀v, hC'end,
    hΛ₀im⟩ := hend₀ L₀ (by
      show Complex.exp L₀ = Q₀ (A₂ w₀)
      rw [hA₂w₀]
      exact hL₀) 0
  set c₀ := -c'
  have hc₀w : c₀ < w₀ := by linarith [hw'.2]
  have hC₂ : ∀ u ∈ Icc w₀ c₂, C' (-u) = A₂ u := fun u hu => by
    rw [hC'A _ (by linarith [hu.1]), neg_neg]
  have hC₀ : ∀ u ∈ Ioc c₀ w₀, C' (-u) = q₀ (Complex.exp (Λ₀ (-u))) ∧
      (Λ₀ (-u)).re < Real.log R₀ := fun u hu => by
    obtain ⟨h1, h2⟩ := hΛ₀v (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ⟨h1, h2.trans (Real.log_lt_log (by linarith) (by linarith))⟩
  have hCA : EqOn (fun u => C' (-u)) A (Icc w₀ w₂) := fun u hu => by
    show C' (-u) = A u
    rw [hC₂ u ⟨hu.1, by linarith [hu.2]⟩, hA₂A u hu.2]
  have hC₂v : ∀ u ∈ Ico w₂ c₂, C' (-u) = q₂ (Complex.exp (Λ₂ u)) ∧
      (Λ₂ u).re < Real.log R₂ := fun u hu => by
    obtain ⟨h1, h2⟩ := hΛ₂v u hu
    exact ⟨(hC₂ u ⟨by linarith [hu.1, hw₀.2], hu.2.le⟩).trans h1,
      h2.trans (Real.log_lt_log (by linarith) (by linarith))⟩
  have hoff : ∀ {R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M}, IsLevelDisc h T q Q O R →
      (∀ y ∈ q '' ball 0 R, y ∈ K → y = q 0) → ∀ z : ℂ, z.re < Real.log R →
        q (Complex.exp z) ∉ K := fun {R q Q O} hd hc z hz hm => by
    have hb : Complex.exp z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_exp]
      exact (Real.lt_log_iff_exp_lt hd.pos).1 hz
    exact Complex.exp_ne_zero z
      (hd.injOn hb (mem_ball_self hd.pos) (hc _ (mem_image_of_mem q hb) hm))
  obtain ⟨κ, hκ, hκκ₀, hκκ₂, hκw₀, hκw₂⟩ :
      ∃ κ > 0, κ ≤ κ₀ ∧ κ ≤ κ₂ ∧ κ ≤ c' - w' ∧ κ ≤ c₂ - w₂ :=
    ⟨min (min κ₀ κ₂) (min (c' - w') (c₂ - w₂)),
      lt_min (lt_min hκ₀ hκ₂) (lt_min (by linarith [hw'.2]) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨fun u => C' (-u), (fun u => -u) ⁻¹' J₃, c₀, c₂, κ, fun u => Λ₀ (-u), Λ₂, hC'.comp_neg,
    hc₀w, hw₂c, fun u hu => hJ₃ ⟨by linarith [hu.2], by linarith [hu.1]⟩, hκ, hCA,
    fun u hu => ?_, ⟨hΛ₀.comp continuous_neg.continuousOn fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, hC₀, fun u hu => ?_, fun u hu => ?_⟩,
    hΛ₂, hΛ₂w, hC₂v, fun u hu => ?_, fun u hu => hΛ₂im u ⟨by linarith [hu.1], hu.2⟩⟩
  · rcases le_or_gt u w₀ with h1 | h1
    · obtain ⟨hv, hre⟩ := hC₀ u ⟨hu.1, h1⟩
      show C' (-u) ∉ K
      rw [hv]
      exact hoff hq₀ hK₀ _ hre
    rcases le_or_gt u w₂ with h2 | h2
    · exact hCA ⟨h1.le, h2⟩ ▸ (hAN u (hAI u ⟨by linarith [hw₀.1], h2⟩)).2
    · obtain ⟨hv, hre⟩ := hC₂v u ⟨h2.le, hu.2⟩
      show C' (-u) ∉ K
      rw [hv]
      exact hoff hq₂ hK₂ _ hre
  · simpa [w₀] using hΛ₀w
  · show C' (-u) = _
    rw [hC'end _ ⟨by linarith [hu.2], by linarith [hu.1]⟩, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, show c' - -u = u - c₀ by simp only [c₀]; ring]
  · exact hΛ₀im _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · show C' (-u) = _
    rw [hC₂ u ⟨by linarith [hu.1, hw₀.2], hu.2⟩, hA₂end _ ⟨by linarith [hu.1], hu.2⟩,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

end Manifold3.SeifertIsotopy
