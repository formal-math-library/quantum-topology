/-
The slides of the closed way.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidField

/-!
# The slides of the closed way

Lemmas only.  A diffeomorphism that leads a still field to the beginning of a slide, and an isotopy
of the neck that goes on from there, give a slide.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.isSlide`: the slide.
-/

open Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **A slide of the closed way.** `Φ` leads the still field to the beginning of the slide. -/
theorem AlignedField.IsStill.isSlide (N : AlignedField F A H P ν ε δ μ B)
    {η κ m ρ : ℝ} (hμ : 0 < μ) (hη : η ∈ Ioc 0 1)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hN : ∀ j, ∀ p ∈ N.strip η j, p ∈ lineDomain δ μ (-δ) (N.delay j)) {x : Fin g ⊕ Fin g → ℝ}
    {G₁ : ExactField o} (hG₁ : N.IsStill η x G₁) {j : Fin g ⊕ Fin g} {E : Slide}
    (hE : E.IsFlat w d) (hκ : 0 < κ) (hm : 0 < m) (hρ : 0 < ρ)
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΘ : IsCompactlySupportedIsotopy (𝓡 3) Θ) {K : ℝ → ExactField o}
    (hK : ∀ s, (K s).frame = (K 0).frame) (hKE : N.HasNeckMetric j E κ (K 0))
    (hΦK : ∃ G' : ExactField o, G'.frame = G₁.frame ∧ G'.field = G₁.field ∧
      pullback (𝓡 3) (𝓡 3) Φ (K 0).form = G'.form)
    (hΘK : ∀ s, pullback (𝓡 3) (𝓡 3) (Θ s) (K s).form = (K 0).form) {k : ℝ → ℝ × ℝ → ℝ}
    {l : ℝ × ℝ → ℝ} (hk : ∀ s, ContDiff ℝ ∞ (k s)) (hl : ContDiff ℝ ∞ l)
    (hk0 : ∀ s p, k s p ∈ Icc m m⁻¹) (hl0 : ∀ p, l p ∈ Icc m m⁻¹)
    (hΦN : ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ → Φ (N.neck j (z, t)) = N.neck j
      (⟨z.re + E.curve (0, t) - neckCurve d (x j) t, l (z.re, t) * z.im⟩, t))
    (hΘN : ∀ (s : ℝ) (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ → Θ s (N.neck j (z, t)) =
      N.neck j (⟨z.re + E.curve (s, t) - E.curve (0, t), k s (z.re, t) * z.im⟩, t))
    (hkl : ∀ s y t : ℝ, t ∈ Ioo 0 d → |y - neckCurve d (x j) t| < ρ → let c := neckCurve d (x j)
      k s (y + E.curve (0, t) - c t, t) * l (y, t) * E.density s (y + E.curve (s, t) - c t) t *
        √(1 + deriv c t ^ 2) = 1)
    (hoff : ∀ y ∉ N.handle j '' E.part H, (∀ s, Θ s y = y) ∧ ∀ k, (K 0).frame k y = N.frame k y) :
    N.IsSlide j E Θ K := by
  have hm1 : m ≤ 1 := by
    by_contra! h
    exact (((hl0 0).1.trans (hl0 0).2).trans_lt (inv_lt_one_of_one_lt₀ h)).not_gt h
  let c := neckCurve d (x j)
  have hc : ContDiff ℝ ∞ c := contDiff_neckCurve d (x j)
  obtain ⟨G', hG', hG'', hΦG⟩ := hΦK
  refine ⟨hE, hΘ, hK, hΘK, hoff, ?_⟩
  let κ' := m * κ
  let r := min (min κ' ρ) (m * m * min κ' (η / 2))
  have hr : 0 < r := by
    have := hη.1
    positivity
  have hrκ : r ≤ κ' := (min_le_left _ _).trans (min_le_left _ _)
  have hκ' : κ' ≤ κ := mul_le_of_le_one_left hκ.le hm1
  refine ⟨r, hr, fun z t ht hz => hKE z t ht (hz.trans_le (hrκ.trans hκ')), fun s z t ht hz =>
    ⟨⟨k s (z.re, t) * z.im, fun h => by rw [h, mul_zero], hΘN s z t ht
      (hz.le.trans (hrκ.trans hκ'))⟩, fun hz' => ?_⟩⟩
  -- the diffeomorphism that leads the still field to the time `s` of the slide
  refine AlignedField.IsStill.vector_eq N hμ hη hB hN hG₁ ⟨hG', hG''⟩ (κ := κ') (m := m * m)
    (Θ := Φ.trans (Θ s)) (s := s) (e := fun t => E.curve (s, t) - c t)
    (k := fun p => k s (p.1 + E.curve (0, p.2) - c p.2, p.2) * l p)
    ⟨by positivity, mul_le_one₀ hm1 hm.le hm1⟩ hE (fun z t ht hz q u hu => ?_)
    ((hE.contDiff_curve.comp (contDiff_const.prodMk contDiff_id)).sub hc)
    (((hk s).comp (((contDiff_fst.add (hE.contDiff_curve.comp (contDiff_const.prodMk
      contDiff_snd))).sub (hc.comp contDiff_snd)).prodMk contDiff_snd)).mul hl)
    (fun p => mul_le_mul (hk0 _ _).1 (hl0 _).1 hm.le (hm.le.trans (hk0 _ _).1))
    (fun z t ht hz => ?_) ?_ (fun t => (add_sub_cancel _ _).symm) ht
    (hz.trans_le (min_le_right _ _)) ?_
  · refine hKE z t ht (hz.trans_le hκ') q u (hu.trans ?_)
    simp only [ExactField.vector, hK s]
  · have h2 : |l (z.re, t) * z.im| ≤ κ := by
      rw [abs_mul, abs_of_nonneg (hm.le.trans (hl0 _).1)]
      calc
        l (z.re, t) * |z.im| ≤ m⁻¹ * (m * κ) := by
          gcongr
          exact (hl0 _).2
        _ = κ := inv_mul_cancel_left₀ hm.ne' κ
    refine (congrArg (Θ s) (hΦN z t ht (hz.trans hκ'))).trans ((hΘN s _ t ht h2).trans ?_)
    refine congrArg (N.neck j) (Prod.ext (Complex.ext ?_ (mul_assoc _ _ _).symm) rfl)
    change z.re + E.curve (0, t) - c t + E.curve (s, t) - E.curve (0, t) =
      z.re + (E.curve (s, t) - c t)
    ring
  · rw [← hΦG, ← hΘK s]
    exact funext fun x => (pullback_pullback_apply (Φ.mdifferentiable (by simp) x)
      ((Θ s).mdifferentiable (by simp) _) _).symm
  · have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re - (E.curve (s, t) - c t), t), |p.1 - c p.2| < ρ := by
      refine (continuous_fst.sub (hc.continuous.comp continuous_snd)).abs.continuousAt
        |>.eventually_lt continuousAt_const ?_
      change |z.re - (E.curve (s, t) - c t) - c t| < ρ
      rw [sub_sub, sub_add_cancel]
      exact hz'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    filter_upwards [h2, continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)]
      with p h2 h3
    rw [← add_sub_assoc]
    exact hkl s p.1 p.2 h3 h2

end SeibergWitten.HeegaardPlug
