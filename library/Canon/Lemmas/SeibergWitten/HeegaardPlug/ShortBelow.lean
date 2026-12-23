/-
The short orbit of a plug in limits of solutions.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.LineOrder
import Canon.Lemmas.FloerAnalysis.SheetCurves.WholePages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FarCrossings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LowTube

/-!
# The short orbit below

If the limit of the zeros of a sequence of solutions tends to crossings far down, then there it
contains the short orbit always equally often, and nothing else near it. It contains the orbit at
least as often at all times.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_short_eq`: limits that tend to crossings.
* `SeibergWitten.HeegaardPlug.IsLevelSequence.exists_short_eq`: solutions that leave a generator.
-/

open Complex Filter FloerAnalysis Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {P : PathSequence o} {N : ℂ → S → ℕ∞}
  {B E : ℂ → ℂ → ℕ∞} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ}

section Tube

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  (hf : HasPolynomials F B E k δ η k₀ f)
include hf

/-- If the limit contains the short orbit at least `l` times, this power of the variable divides the
polynomials, also the one at the end. -/
theorem HasPolynomials.X_pow_dvd {l : ℕ} (hl : ∀ Z : ℂ, 0 < Z.re → l ≤ E (I * Z) 0) {X : ℂ}
    (hX : X ∈ ball 0 1) : Polynomial.X ^ l ∣ f X := by
  refine Polynomial.X_pow_dvd_iff.2 fun d hd => ?_
  have h1 (X : ℂ) (hX : X ∈ ball 0 1) (hX0 : X ≠ 0) : (f X).coeff d = 0 := by
    obtain ⟨Z, hZ, rfl⟩ : ∃ Z : ℂ, 0 < Z.re ∧ exp (-(2 * π * Z)) = X := by
      refine ⟨-log X / (2 * π : ℝ), ?_, ?_⟩
      · rw [div_ofReal_re, neg_re, log_re]
        exact div_pos (neg_pos.2 (Real.log_neg (norm_pos_iff.2 hX0) (by simpa using hX)))
          Real.two_pi_pos
      · rw [← ofReal_ofNat, ← ofReal_mul, mul_div_cancel₀ _ (ofReal_ne_zero.2 Real.two_pi_pos.ne'),
          neg_neg, exp_log hX0]
    have h2 := hl Z hZ
    rw [hf.short_eq_rootMultiplicity hZ (by simpa using half_pos F.short.radius_pos), mul_zero,
      Nat.cast_le, Polynomial.le_rootMultiplicity_iff (hf.monic_exp hZ).1.ne_zero,
      Polynomial.C_0, sub_zero] at h2
    exact Polynomial.X_pow_dvd_iff.1 h2 d hd
  obtain rfl | hX0 := eq_or_ne X 0
  · refine tendsto_nhds_unique (f := fun X => (f X).coeff d) (l := 𝓝[≠] 0)
      ((hf.analyticOnNhd_coeff d 0 hX).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos), self_mem_nhdsWithin]
      with X hX hX0 using (h1 X hX hX0).symm
  · exact h1 X hX hX0

/-- If there is nothing near the short orbit far down but the orbit, it is contained there always
equally often, and at least as often at all times. -/
theorem HasPolynomials.exists_short_eq
    (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.TendstoAt F.tubeMap E q) {S₁ : ℝ}
    (hS : ∀ Z w : ℂ, Z.re < -S₁ → w ≠ 0 → ‖w‖ ≤ F.short.radius / 2 → E (I * Z) w = 0) :
    ∃ l : ℕ, (∀ X ∈ ball 0 1, Polynomial.X ^ l ∣ f X) ∧ ∀ Z w : ℂ, Z.re < -S₁ →
      ‖w‖ ≤ F.short.radius / 2 → E (I * Z) w = if w = 0 then (l : ℕ∞) else 0 := by
  have hR := F.short.radius_pos
  have hs (ζ : ℂ) {w : ℂ} (hw : w ∈ ball 0 F.short.radius) : IsSheetCurveAt E (ζ, w) :=
    (hE (ζ, w) (mem_ball_zero_iff.1 hw)).isSheetCurveAt
  have h1 (ζ : ℂ) (hζ : ζ.im < -S₁) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ F.short.radius / 2) :
      E ζ w = 0 := by
    have h2 := hS (-I * ζ) w (by simpa using hζ) hw0 hw
    rwa [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at h2
  have h2 (ζ : ℂ) (hζ : ζ.im < -S₁) : ∀ᶠ s in 𝓝 ζ, E s 0 = E ζ 0 := by
    refine (hs ζ (mem_ball_self hR)).eventually_eq ?_
    filter_upwards [prod_mem_nhds ((isOpen_lt continuous_im continuous_const).mem_nhds hζ)
      (ball_mem_nhds 0 (half_pos hR))] with x hx hx0
    exact h1 x.1 hx.1 hx0 (mem_ball_zero_iff.1 hx.2).le
  set ζ₀ : ℂ := (-S₁ - 1 : ℝ) * I
  have hζ₀ : ζ₀.im < -S₁ := by simp [ζ₀]
  have hl (ζ : ℂ) (hζ : ζ.im < -S₁) : E ζ 0 = E ζ₀ 0 :=
    (convex_halfSpace_im_lt (-S₁)).isPreconnected.induction₂ (fun x y => E x 0 = E y 0)
      (fun x hx => (h2 x hx).filter_mono nhdsWithin_le_nhds |>.mono fun _ => Eq.symm)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hζ hζ₀
  obtain ⟨l, hl₀⟩ : ∃ l : ℕ, (l : ℕ∞) = E ζ₀ 0 := by
    refine ENat.ne_top_iff_exists.1 fun h3 => ?_
    have h4 : ((F.short.radius / 2 : ℝ) : ℂ) ∈ ball 0 F.short.radius := by
      simpa [abs_of_pos hR] using half_lt_self hR
    have h5 := eq_top_of_isPreconnected (convex_ball 0 F.short.radius).isPreconnected
      (fun w => hs ζ₀) (mem_ball_self hR) h4 h3
    rw [h1 ζ₀ hζ₀ (ofReal_ne_zero.2 (half_pos hR).ne') (by simp [abs_of_pos hR])] at h5
    exact ENat.zero_ne_top h5
  refine ⟨l, fun X => hf.X_pow_dvd fun Z _ => le_of_eventually_le (fun ζ => hs ζ (mem_ball_self hR))
    ((h2 ζ₀ hζ₀).mono fun ζ hζ => (hl₀.trans hζ.symm).le) _, fun Z w hZ hw => ?_⟩
  split_ifs with hw0
  · rw [hw0, hl _ (by simpa using hZ), hl₀]
  · exact hS Z w hZ hw0 hw

end Tube

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ}

/-- **The short orbit below**: if the limit tends to crossings far down, then there it contains the
short orbit `l` times, and nothing else near it. -/
theorem IsPlugSequence.exists_short_eq (h : IsPlugSequence F A D P)
    (hD : IsPlugDiagram a b c T) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) (hN : TendsToCrossings a b N atBot) :
    ∃ (l : ℕ) (S₁ : ℝ), Polynomial.X ^ l ∣ f 0 ∧ ∀ Z w : ℂ, Z.re < -S₁ →
      ‖w‖ ≤ (F 0).short.radius / 2 → E (I * Z) w = if w = 0 then (l : ℕ∞) else 0 := by
  obtain ⟨S₁, hS⟩ := h.exists_forall_short_eq_zero hD hL hf hN
  obtain ⟨l, hl, h1⟩ := hf.exists_short_eq hL.short hS
  exact ⟨l, S₁, hl 0 (mem_ball_self one_pos), h1⟩

/-- **The short orbit below**: far down the limit of solutions that leave a generator contains the
short orbit `l` times, and nothing else near it. -/
theorem IsLevelSequence.exists_short_eq [CompactSpace S] [ConnectedSpace S] {ε : ℝ}
    {x : SymmetricProductSpace S g} (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) (hN : IsStripLimit (F 0) N (f 0)) :
    ∃ (l : ℕ) (S₁ : ℝ), Polynomial.X ^ l ∣ f 0 ∧ ∀ Z w : ℂ, Z.re < -S₁ →
      ‖w‖ ≤ (F 0).short.radius / 2 → E (I * Z) w = if w = 0 then (l : ℕ∞) else 0 :=
  h.toIsPlugSequence.exists_short_eq hD hL hf (h.tendsToCrossings hD hL hf hN (.inr rfl)).1

end SeibergWitten.HeegaardPlug
