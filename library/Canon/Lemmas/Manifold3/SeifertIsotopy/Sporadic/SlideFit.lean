/-
Charts of a slide fitted to given neighbourhoods on the knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideCorners
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideMove

/-!
# Fitted charts of a slide

The charts of a slide and of a high arc may be taken so short that their ends stay in given
neighbourhoods of the ends of the arcs on the knot. Near enough to the outer ends the charts then
run along the knot by the height, which is monotone there.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSlideFit`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSlideArcs.exists_slideFit`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type}

/-- The charts end within `rJ` of `A` and `B` and within `r` of the interval `[p₁, q₁]` of the
edge `x = e₁`, their inner ends within `[a₂, b₂]`, and within `ρ₀` of `A` and `B` they run along
the knot, which is monotone and low there. -/
structure IsSlideFit (h : M → ℝ) (γ : ℝ → M) (lam δ t₀ ε ε' : ℝ)
    (CA CL CB C' : ℝ × ℝ → ℝ × ℝ) (κA κB : ℝ → ℝ) (A B ρ₀ rJ e₁ p₁ q₁ r a₂ b₂ : ℝ) : Prop where
  ends : IsSlideEnds h γ lam δ t₀ ε CA CL CB κA κB A B (A - ρ₀) (B + ρ₀) a₂ b₂
  first_outer : ∀ σ, |σ| ≤ ε → ∃ u ∈ Icc (A - rJ) (A + rJ), CA (-1, σ) = (-1, lam * u)
  second_outer : ∀ σ, |σ| ≤ ε → ∃ u ∈ Icc (B - rJ) (B + rJ), CB (-1, σ) = (-1, lam * u)
  high_outer : ∀ σ, |σ| ≤ ε' → ∀ y : ℝ, y = -1 ∨ y = 1 →
    (C' (y, σ)).1 = e₁ ∧ (C' (y, σ)).2 ∈ Icc (p₁ - r) (q₁ + r)
  pos : 0 < ρ₀
  le : ρ₀ ≤ rJ
  first_smooth : ContDiff ℝ ∞ κA
  second_smooth : ContDiff ℝ ∞ κB
  first_falls : ∀ σ ∈ Ioo 0 ε, deriv κA σ < 0
  second_rises : ∀ σ ∈ Ioo 0 ε, 0 < deriv κB σ
  down : ∀ u ∈ Icc (A - ρ₀) A, deriv (fun u => h (γ u) - t₀) u < 0
  up : ∀ u ∈ Icc B (B + ρ₀), 0 < deriv (fun u => h (γ u) - t₀) u
  small : ∀ u ∈ Icc (A - ρ₀) A ∪ Icc B (B + ρ₀), h (γ u) - t₀ < ε

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M}
  {α : ℕ} {a : ℝ × ℝ → M} {t₀ t₁ δ pA pB p₀ q₀ ε₁ ε₁' e₁ p₁ q₁ : ℝ} {wA wl wB wh : ℝ → ℝ × ℝ}
  {CA CL CB C' : ℝ × ℝ → ℝ × ℝ}

/-- **A fit exists.** -/
theorem IsSlideArcs.exists_slideFit (B : IsBandMap γ α a) (hf : ContDiff ℝ ∞ (h ∘ γ))
    (hreg : IsRegularLevel (h ∘ a) t₀)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε₁)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    (hC : IsArcChart (fun z => -(h ∘ a) z) (-t₁) C' ε₁') (hC0 : ∀ y, C' (y, 0) = wh y)
    {ρ₅ rJ r : ℝ} (hρ₅ : 0 < ρ₅) (hrJ : 0 < rJ) (hr : 0 < r) :
    ∃ (ε ε' ρ₀ : ℝ) (κA κB : ℝ → ℝ), 0 < ε ∧ ε ≤ ε₁ ∧ 0 < ε' ∧ ε' ≤ ε₁' ∧
      IsSlideFit h γ (α : ℝ)⁻¹ δ t₀ ε ε' CA CL CB C' κA κB (α * pA) (α * pB) ρ₀ rJ e₁ p₁ q₁ r
        (α * p₀ - ρ₅) (α * q₀ + ρ₅) := by
  set lam := (α : ℝ)⁻¹
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hlam : lam ≠ 0 := inv_ne_zero hα
  have hlam0 : 0 < lam := inv_pos.2 (Nat.cast_pos.2 (by have := B.two_le; omega))
  have hline : ∀ u, a (-1, lam * u + 0) = γ u := fun u => by
    rw [add_zero, B.left_edge, mul_inv_cancel_left₀ hα]
  have hback : ∀ x : ℝ, lam * (α * x) + 0 = x := fun x => by
    simp [lam, inv_mul_cancel_left₀ hα]
  obtain ⟨κA, hκA, hκA0, hκAC, -, hκA'⟩ := Cs.cap.exists_endParam hf hlam (Or.inl rfl) hline
    (A := α * p₀) (by rw [Cs.cap_arc, S.cap.left, hback])
  obtain ⟨κB, hκB, hκB0, hκBC, -, hκB'⟩ := Cs.cap.exists_endParam hf hlam (Or.inr rfl) hline
    (A := α * q₀) (by rw [Cs.cap_arc, S.cap.right, hback])
  obtain ⟨κ₁, hκ₁, hκ₁0, hκ₁C, hκ₁h, -⟩ := Cs.first.exists_endParam hf hlam (Or.inl rfl) hline
    (A := α * pA) (by rw [Cs.first_arc, S.first_left, hback])
  obtain ⟨κ₂, hκ₂, hκ₂0, hκ₂C, hκ₂h, -⟩ := Cs.second.exists_endParam hf hlam (Or.inl rfl) hline
    (A := α * pB) (by rw [Cs.second_arc, S.second_left, hback])
  obtain ⟨hA, hB, -, hAd, hBd⟩ := S.gap_slopes B hreg
  obtain ⟨-, hpd, hqd⟩ := S.cap.edge_slopes hreg hlam0 (hback p₀) (hback q₀)
  rw [show (fun u => (h ∘ a) (-1, lam * u + 0)) = h ∘ γ from
    funext fun u => congrArg h (hline u)] at hpd hqd
  -- the corners seen on the right edge
  have hcorner : ∀ {C : ℝ × ℝ → ℝ × ℝ} {κ : ℝ → ℝ} {y y' p : ℝ}, Continuous C → Continuous κ →
      (∀ τ, (C (y, τ)).1 = (C (y, 0)).1) → C (y, 0) = (1, p - δ) → lam * κ 0 = p →
      (∀ τ, |τ| ≤ ε₁ → a (C (y, τ)) = a (CL (y', τ))) →
      (∀ τ, CL (y', τ) = (-1, lam * κ τ + 0)) →
      ∀ τ, |τ| ≤ ε₁ → C (y, τ) = (1, lam * κ τ - δ) := by
    intro C κ y y' p hC hκ hfst h0 hp hfit hL τ hτ
    have e1 : ∀ σ, C (y, σ) = (1, (C (y, σ)).2) := fun σ => Prod.ext (by rw [hfst, h0]) rfl
    have hc : Continuous fun σ => (C (y, σ)).2 := by fun_prop
    have he := eq_seam_of_corner (δ := δ) (f := fun σ => (C (y, σ)).2) (f' := fun σ => lam * κ σ)
      hlam hc.continuousOn (continuous_const.mul hκ).continuousOn (by simp [h0, hp])
      (fun σ hσ => ?_) (abs_le.1 hτ)
    · rw [e1 τ, ← he, add_sub_cancel_right]
    have h1 := hfit σ (abs_le.2 hσ)
    rw [e1, S.seam, hL, hline, B.left_edge] at h1
    obtain ⟨k, hk⟩ := B.knot_injective _ _ h1.symm
    refine ⟨k, ?_⟩
    simp only [lam]
    field_simp
    linarith
  have hcA := hcorner Cs.first.smooth.continuous hκA.continuous
    (fun τ => Cs.first.fst_end 1 τ (Or.inr rfl)) (by rw [Cs.first_arc, S.first_right])
    (by rw [hκA0]; linarith [hback p₀]) Cs.first_corner hκAC
  have hcB := hcorner Cs.second.smooth.continuous hκB.continuous
    (fun τ => Cs.second.fst_end 1 τ (Or.inr rfl)) (by rw [Cs.second_arc, S.second_right])
    (by rw [hκB0]; linarith [hback q₀]) Cs.second_corner hκBC
  -- short charts
  have hnear : ∀ {g : ℝ → ℝ} {x e : ℝ}, Continuous g → g 0 = x → 0 < e →
      ∀ᶠ σ in 𝓝 (0 : ℝ), g σ ∈ Icc (x - e) (x + e) := fun {g x e} hg h0 he =>
    hg.continuousAt.eventually_mem (by rw [h0]; exact Icc_mem_nhds (by linarith) (by linarith))
  have hCc := hC.smooth.continuous
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (((hnear hκA.continuous hκA0 hρ₅).and (hnear hκB.continuous hκB0 hρ₅)).and
      (((hnear hκ₁.continuous hκ₁0 hrJ).and (hnear hκ₂.continuous hκ₂0 hrJ)).and
      ((hnear (x := p₁) (g := fun σ => (C' (-1, σ)).2) (by fun_prop)
          (by simp [hC0, hhigh.left]) hr).and
        (hnear (x := q₁) (g := fun σ => (C' (1, σ)).2) (by fun_prop)
          (by simp [hC0, hhigh.right]) hr))))
  set ε := min (η / 2) ε₁
  set ε' := min (η / 2) ε₁'
  have hε : 0 < ε := lt_min (half_pos hη) Cs.first.pos
  have hε' : 0 < ε' := lt_min (half_pos hη) hC.pos
  have hd : ∀ {σ e : ℝ}, |σ| ≤ min (η / 2) e → dist σ 0 < η := fun {σ e} hσ => by
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [min_le_left (η / 2) e]
  have hle₁ : ∀ {σ : ℝ}, |σ| ≤ ε → |σ| ≤ ε₁ := fun hσ => hσ.trans (min_le_right _ _)
  have hκneg : ∀ σ ∈ Ioo (-ε₁) ε₁, deriv κA σ < 0 := fun σ hσ =>
    (pos_and_pos_or_neg_and_neg_of_mul_pos (hκA' σ hσ)).elim (fun e => absurd e.1 hpd.not_gt)
      fun e => e.2
  have hκpos : ∀ σ ∈ Ioo (-ε₁) ε₁, 0 < deriv κB σ := fun σ hσ =>
    (pos_and_pos_or_neg_and_neg_of_mul_pos (hκB' σ hσ)).elim (fun e => e.2)
      fun e => absurd e.1 hqd.not_gt
  -- near the outer ends
  have houter : ∀ {A : ℝ} {κ : ℝ → ℝ}, ContDiff ℝ ∞ κ → κ 0 = A → h (γ A) = t₀ →
      deriv (h ∘ γ) A ≠ 0 → (∀ τ, |τ| ≤ ε₁ → h (γ (κ τ)) = t₀ + τ) →
      ∀ᶠ u in 𝓝 A, κ (h (γ u) - t₀) = u ∧ h (γ u) - t₀ < ε ∧
        (deriv (h ∘ γ) u < 0 ↔ deriv (h ∘ γ) A < 0) := by
    intro A κ hκ hκ0 hAt hd0 hlev
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), h (γ (κ τ)) = t₀ + τ :=
      eventually_of_mem (Icc_mem_nhds (neg_lt_zero.2 Cs.first.pos) Cs.first.pos) fun τ hτ =>
        hlev τ (abs_le.2 hτ)
    have h2 := eventually_endParam_eq hf hd0 hκ.continuous.continuousAt hκ0 hAt h1
    have hdc := (hf.continuous_deriv (by simp)).continuousAt (x := A)
    have h3 : ∀ᶠ u in 𝓝 A, h (γ u) - t₀ < ε :=
      ((hf.continuous.sub continuous_const).continuousAt).eventually
        (gt_mem_nhds (by simpa [hAt] using hε))
    rcases lt_or_gt_of_ne hd0 with hs | hs
    · filter_upwards [h2, h3, hdc.eventually (gt_mem_nhds hs)] with u e1 e2 e3
      exact ⟨e1, e2, iff_of_true e3 hs⟩
    · filter_upwards [h2, h3, hdc.eventually (lt_mem_nhds hs)] with u e1 e2 e3
      exact ⟨e1, e2, iff_of_false e3.not_gt hs.not_gt⟩
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (houter hκ₁ hκ₁0 hA hAd.ne hκ₁h)
  obtain ⟨η₂, hη₂, hball₂⟩ := Metric.eventually_nhds_iff.1
    ((houter hκ₂ hκ₂0 hB hBd.ne' hκ₂h).and
      ((hf.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hBd)))
  set ρ₀ := min (min (η₁ / 2) (η₂ / 2)) rJ
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min (half_pos hη₁) (half_pos hη₂)) hrJ
  have hρle : ρ₀ ≤ η₁ / 2 ∧ ρ₀ ≤ η₂ / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  have hin₁ : ∀ u ∈ Icc ((α : ℝ) * pA - ρ₀) (α * pA), dist u (α * pA) < η₁ := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, hρle.1]
  have hin₂ : ∀ u ∈ Icc ((α : ℝ) * pB) (α * pB + ρ₀), dist u (α * pB) < η₂ := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, hρle.2]
  have hpq : (α : ℝ) * p₀ ≤ α * q₀ := mul_le_mul_of_nonneg_left S.cap.lt.le (Nat.cast_nonneg α)
  refine ⟨ε, ε', ρ₀, κA, κB, hε, min_le_right _ _, hε', min_le_right _ _,
    ⟨fun u hu => ?_, fun u hu => ?_, fun σ hσ => ⟨hcA σ (hle₁ hσ), by simpa using hκAC σ⟩,
      fun σ hσ => ⟨hcB σ (hle₁ hσ), by simpa using hκBC σ⟩, fun σ hσ => ?_, fun σ hσ => ?_⟩,
    fun σ hσ => ⟨κ₁ σ, (hball (hd hσ)).2.1.1, by simpa using hκ₁C σ⟩,
    fun σ hσ => ⟨κ₂ σ, (hball (hd hσ)).2.1.2, by simpa using hκ₂C σ⟩, fun σ hσ y hy => ?_,
    hρ₀, min_le_right _ _, hκA, hκB, fun σ hσ => hκneg σ ⟨by linarith [hσ.1, Cs.first.pos],
      hσ.2.trans_le (min_le_right _ _)⟩, fun σ hσ => hκpos σ ⟨by linarith [hσ.1, Cs.first.pos],
      hσ.2.trans_le (min_le_right _ _)⟩, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rw [hκ₁C, (hball₁ (hin₁ u hu)).1, add_zero]
  · rw [hκ₂C, (hball₂ (hin₂ u hu)).1.1, add_zero]
  · obtain ⟨⟨h1, h2⟩, -⟩ := hball (hd hσ)
    exact ⟨⟨h1.1, by linarith [h1.2]⟩, ⟨by linarith [h2.1], h2.2⟩⟩
  · have hσ₁ : σ < ε₁ := hσ.2.trans_le (min_le_right _ _)
    have hI : ∀ r ∈ interior (Icc (0 : ℝ) σ), r ∈ Ioo (-ε₁) ε₁ := fun r hr => by
      rw [interior_Icc] at hr
      exact ⟨by linarith [hr.1, Cs.first.pos], by linarith [hr.2]⟩
    have h1 := strictAntiOn_of_deriv_neg (convex_Icc 0 σ) hκA.continuous.continuousOn
      (fun r hr => hκneg r (hI r hr)) (left_mem_Icc.2 hσ.1.le) (right_mem_Icc.2 hσ.1.le) hσ.1
    have h2 := strictMonoOn_of_deriv_pos (convex_Icc 0 σ) hκB.continuous.continuousOn
      (fun r hr => hκpos r (hI r hr)) (left_mem_Icc.2 hσ.1.le) (right_mem_Icc.2 hσ.1.le) hσ.1
    rw [hκA0] at h1
    rw [hκB0] at h2
    linarith
  · obtain ⟨-, -, h1, h2⟩ := hball (hd hσ)
    have := hhigh.lt
    rcases hy with rfl | rfl
    · exact ⟨by rw [hC.fst_end _ _ (Or.inl rfl), hC0, hhigh.left],
        ⟨h1.1, by linarith [h1.2]⟩⟩
    · exact ⟨by rw [hC.fst_end _ _ (Or.inr rfl), hC0, hhigh.right],
        ⟨by linarith [h2.1], h2.2⟩⟩
  · rw [deriv_sub_const]
    exact (hball₁ (hin₁ u hu)).2.2.2 hAd
  · rw [deriv_sub_const]
    exact (hball₂ (hin₂ u hu)).2
  · rintro u (hu | hu)
    exacts [(hball₁ (hin₁ u hu)).2.1, (hball₂ (hin₂ u hu)).1.2.1]

end Manifold3.SeifertIsotopy.Thin

end
