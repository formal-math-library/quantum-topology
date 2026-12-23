/-
The knot parked for a slide.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ParkedBand
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ParkedFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideFit
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideValley
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnedStretch

/-!
# The parked knot of a slide

The pass of the knot beside the cap of a slide is parked in another sheet. For a small parking the
two stretches of the slide stay, the pass and the segments along which they are moved are free, the
width does not grow and a flow agrees with that of the knot above the pass.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSlideParked`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSlideArcs.exists_slideRadii`
* `Manifold3.SeifertIsotopy.Thin.exists_isSlideParked`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The curve `γ₁` agrees with the knot within `rJ` of `[A, B]` and above `t₆`, leaves `[a₂, b₂]`
free, is clear of the segments of the slide and has a flow like that of the knot above `t₆`; the
points of the knot with the feet of `A` and `B` are on it. -/
structure IsSlideParked (h : M → ℝ) (γ γ₁ : ℝ → M) (Θ Θ₁ : ℝ → M → M) (a : ℝ × ℝ → M)
    (lam δ t₆ T c d ε ε' : ℝ) (CA CL CB C' : ℝ × ℝ → ℝ × ℝ)
    (A B rJ e₁ p₁ q₁ r a₂ b₂ : ℝ) : Prop where
  band : range γ₁ ⊆ a '' {z | |z.1| ≤ 1}
  flow : IsKnotFlow h γ₁ Θ₁ c d
  agree_flow : ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d → t₆ ≤ h x → t₆ ≤ h x + s →
    Θ₁ s x = Θ s x
  same : ∀ x, t₆ ≤ h x → (x ∈ range γ₁ ↔ x ∈ range γ)
  stay : ∀ s, t₆ ≤ h (γ s) ∨ t₆ ≤ h (γ₁ s) → γ₁ s = γ s
  knot : ∀ s, h (γ₁ s) ∈ Icc c d → deriv (h ∘ γ₁) s ≠ 0
  regular : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ₁ s) ≠ 0
  extrema : HasFiniteExtrema (h ∘ γ₁)
  width : pairWidth (h ∘ γ₁) ≤ pairWidth (h ∘ γ)
  agree : ∀ u ∈ Icc (A - rJ) (B + rJ), γ₁ u = γ u
  apart : ∀ v ∈ Icc a₂ b₂, ∀ u ∈ Icc (A - rJ) (B + rJ), ∀ k : ℤ, v ≠ u + k
  short : b₂ < a₂ + 1
  low : ∀ v ∈ Icc a₂ b₂, h (γ v) < t₆
  free : ∀ v ∈ Icc a₂ b₂, γ v ∉ range γ₁
  high : ∀ θ ∈ Icc (p₁ - r) (q₁ + r), t₆ ≤ h (a (e₁, θ))
  clear_first : ∀ u ∈ Icc (A - rJ) (B + rJ), ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε →
    IsClearSegment γ₁ a (-1, lam * u) (CA (y, σ))
  clear_second : ∀ u ∈ Icc (A - rJ) (B + rJ), ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε →
    IsClearSegment γ₁ a (-1, lam * u) (CB (y, σ))
  clear_across : ∀ u ∈ Icc (A - rJ) (B + rJ), ∀ v ∈ Icc a₂ b₂,
    IsClearSegment γ₁ a (-1, lam * u) (1, lam * v - δ)
  clear_cap : ∀ v ∈ Icc a₂ b₂, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε →
    IsClearSegment γ₁ a (-1, lam * v) (CL (y, σ))
  clear_high : ∀ θ ∈ Icc (p₁ - r) (q₁ + r), ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε' →
    IsClearSegment γ₁ a (e₁, θ) (C' (y, σ))
  join : ∀ x ∈ range γ, h x ∈ Icc c d → (levelProj h Θ T x = levelProj h Θ T (γ A) ∨
    levelProj h Θ T x = levelProj h Θ T (γ B)) → x ∈ range γ₁

variable {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {t₀ t₁ t₅ t₆ δ pA pB p₀ q₀ e₁ p₁ q₁ : ℝ}
  {wA wl wB wh : ℝ → ℝ × ℝ}

/-- **Radii for a slide.** The pass beside the cap, widened, is low and apart from the widened
segment; it rises to the cap from both sides; the widened high segment is high. -/
theorem IsSlideArcs.exists_slideRadii (B : IsBandMap γ α a) (hf : ContDiff ℝ ∞ (h ∘ γ))
    (hreg : IsRegularLevel (h ∘ a) t₀)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh) (hha : Continuous (h ∘ a))
    (h05 : t₀ < t₅) (h61 : t₆ < t₁) :
    ∃ ρ₅ rJ r : ℝ, 0 < ρ₅ ∧ 0 < rJ ∧ 0 < r ∧ α * q₀ + 5 * ρ₅ < α * p₀ + 1 ∧
      (∀ v ∈ Icc (α * p₀ - 2 * ρ₅) (α * q₀ + 2 * ρ₅), h (γ v) < t₅ ∧
        ∀ u ∈ Icc (α * pA - rJ) (α * pB + rJ), ∀ k : ℤ, v ≠ u + k) ∧
      (∀ v ∈ Icc (α * p₀ - 2 * ρ₅) (α * p₀) ∪ Icc (α * q₀) (α * q₀ + 2 * ρ₅), t₀ ≤ h (γ v)) ∧
      ∀ θ ∈ Icc (p₁ - r) (q₁ + r), t₆ ≤ h (a (e₁, θ)) := by
  set lam := (α : ℝ)⁻¹
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hαp : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hlam0 : 0 < lam := inv_pos.2 hαp
  have hper : Periodic (h ∘ γ) 1 := B.knot_period.comp h
  have hline : ∀ u, a (-1, lam * u + 0) = γ u := fun u => by
    rw [add_zero, B.left_edge, mul_inv_cancel_left₀ hα]
  have hback : ∀ x : ℝ, lam * (α * x) + 0 = x := fun x => by
    simp [lam, inv_mul_cancel_left₀ hα]
  obtain ⟨hA, -, hAB, hAd, hBd⟩ := S.gap_slopes B hreg
  obtain ⟨hpq, hpd, hqd⟩ := S.cap.edge_slopes hreg hlam0 (hback p₀) (hback q₀)
  rw [show (fun u => (h ∘ a) (-1, lam * u + 0)) = h ∘ γ from
    funext fun u => congrArg h (hline u)] at hpd hqd
  have hp : h (γ (α * p₀)) = t₀ := by
    rw [← hline, hback]
    exact S.cap.apply_ends.1
  have hq : h (γ (α * q₀)) = t₀ := by
    rw [← hline, hback]
    exact S.cap.apply_ends.2
  have hcap : ∀ v ∈ Ioo ((α : ℝ) * p₀) (α * q₀), h (γ v) < t₀ := fun v hv => by
    rw [← hline]
    exact S.cap.below _ ⟨by linarith [mul_lt_mul_of_pos_left hv.1 hlam0, hback p₀],
      by linarith [mul_lt_mul_of_pos_left hv.2 hlam0, hback q₀]⟩
  have hlow : ∀ v ∈ Icc ((α : ℝ) * p₀) (α * q₀), h (γ v) < t₅ := fun v hv => by
    rcases hv.1.eq_or_lt with rfl | h1
    · rwa [hp]
    rcases hv.2.eq_or_lt with rfl | h2
    · rwa [hq]
    · exact (hcap v ⟨h1, h2⟩).trans h05
  obtain ⟨η, hη, hap⟩ := exists_margin_apart hpq.le
    (mul_le_mul_of_nonneg_left S.gap_lt.le hαp.le)
    (valleys_apart hper hp hA hcap hAB hpd hqd hAd hBd fun k hk => S.apart k (by
      have h1 := congrArg (fun x => lam * x) hk
      simp only [mul_add, lam, inv_mul_cancel_left₀ hα] at h1
      exact h1))
  obtain ⟨η₁, hη₁, -, hsub₁⟩ := exists_Ioo_subset_of_isOpen hpq.le one_pos
    (isOpen_Iio.preimage hf.continuous) hlow
  obtain ⟨η₂, hη₂, hball⟩ := Metric.eventually_nhds_iff.1
    ((hf.continuous_deriv (by simp)).continuousAt.eventually (gt_mem_nhds hpd))
  obtain ⟨η₃, hη₃, hball'⟩ := Metric.eventually_nhds_iff.1
    ((hf.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hqd))
  have hshort : 0 < α * p₀ + 1 - α * q₀ := by
    have := mul_lt_mul_of_pos_left S.cap_short hαp
    rw [mul_add, mul_inv_cancel₀ hα] at this
    linarith
  obtain ⟨ρ₅, hρ₅, hρη, hρ₁, hρ₂, hρ₃, hρs⟩ : ∃ ρ₅ : ℝ, 0 < ρ₅ ∧ 2 * ρ₅ ≤ η ∧ 2 * ρ₅ < η₁ ∧
      2 * ρ₅ < η₂ ∧ 2 * ρ₅ < η₃ ∧ 5 * ρ₅ < α * p₀ + 1 - α * q₀ := by
    set m := min η (min η₁ (min η₂ (min η₃ (α * p₀ + 1 - α * q₀))))
    have hm : 0 < m := lt_min hη (lt_min hη₁ (lt_min hη₂ (lt_min hη₃ hshort)))
    have h1 : m ≤ η := min_le_left _ _
    have h2 : m ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : m ≤ η₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : m ≤ η₃ := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h5 : m ≤ α * p₀ + 1 - α * q₀ := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨m / 6, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hhθ : Continuous fun θ => (h ∘ a) (e₁, θ) := hha.comp (by fun_prop)
  obtain ⟨r₀, hr₀, -, hrsub⟩ := exists_Ioo_subset_of_isOpen hhigh.lt.le one_pos
    ((isOpen_Ioi (a := t₆)).preimage hhθ) fun θ hθ => by
      rcases hθ.1.eq_or_lt with rfl | h1
      · have := hhigh.apply_ends.1
        simp only [neg_inj] at this
        exact h61.trans_eq this.symm
      rcases hθ.2.eq_or_lt with rfl | h2
      · have := hhigh.apply_ends.2
        simp only [neg_inj] at this
        exact h61.trans_eq this.symm
      · exact h61.trans (neg_lt_neg_iff.1 (hhigh.below θ ⟨h1, h2⟩))
  refine ⟨ρ₅, η, r₀ / 2, hρ₅, hη, half_pos hr₀, by linarith,
    fun v hv => ⟨hsub₁ ⟨by linarith [hv.1], by linarith [hv.2]⟩, fun u hu k =>
      hap v ⟨by linarith [hv.1], by linarith [hv.2]⟩ u hu k⟩, ?_,
    fun θ hθ => (hrsub ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ : t₆ < (h ∘ a) (e₁, θ)).le⟩
  rintro v (hv | hv)
  · refine hp.ge.trans ((strictAntiOn_of_deriv_neg (convex_Icc (α * p₀ - 2 * ρ₅) (α * p₀))
      hf.continuous.continuousOn fun x hx => hball ?_).antitoneOn hv
      (right_mem_Icc.2 (by linarith)) hv.2)
    rw [interior_Icc] at hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · refine hq.ge.trans ((strictMonoOn_of_deriv_pos (convex_Icc (α * q₀) (α * q₀ + 2 * ρ₅))
      hf.continuous.continuousOn fun x hx => hball' ?_).monotoneOn
      (left_mem_Icc.2 (by linarith)) hv hv.1)
    rw [interior_Icc] at hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {Θ : ℝ → M → M} {T c d ε ε' ρ₀ rJ r ρ₅ : ℝ} {CA CL CB C' : ℝ × ℝ → ℝ × ℝ} {κA κB : ℝ → ℝ}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A compact set of segments. -/
theorem isCompact_segments {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {L z : P → ℝ × ℝ} (hL : Continuous L) (hz : Continuous z) :
    IsCompact ((fun x : ℝ × P => L x.2 + x.1 • (z x.2 - L x.2)) '' (Icc (0 : ℝ) 1 ×ˢ K)) :=
  (isCompact_Icc.prod hK).image (by fun_prop)

/-- **A parked knot for a slide exists.** -/
theorem exists_isSlideParked (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hmfd : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0)
    (hmorse : ∀ s, deriv (h ∘ γ) s = 0 → deriv (deriv (h ∘ γ)) s ≠ 0)
    (hslab : ∀ x, h x ∈ Icc c d → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hknot : ∀ s, h (γ s) ∈ Icc c d → deriv (h ∘ γ) s ≠ 0) (hΘ : IsKnotFlow h γ Θ c d)
    (hT : T ∈ Icc c d) (hreg : IsRegularLevel (h ∘ a) t₀)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε)
    (hC : IsArcChart (fun z => -(h ∘ a) z) (-t₁) C' ε')
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    (F : IsSlideFit h γ (α : ℝ)⁻¹ δ t₀ ε ε' CA CL CB C' κA κB (α * pA) (α * pB) ρ₀ rJ e₁ p₁ q₁ r
      (α * p₀ - ρ₅) (α * q₀ + ρ₅))
    (hc : c ≤ t₀) (hd : t₀ ≤ d) (hρ₅ : 0 < ρ₅) (hrJ : 0 < rJ)
    (hwin : α * q₀ + 5 * ρ₅ < α * p₀ + 1)
    (h56 : t₅ < t₆) (h5d : t₅ ≤ d)
    (hlow : ∀ v ∈ Icc (α * p₀ - 2 * ρ₅) (α * q₀ + 2 * ρ₅), h (γ v) < t₅ ∧
      ∀ u ∈ Icc (α * pA - rJ) (α * pB + rJ), ∀ k : ℤ, v ≠ u + k)
    (hside : ∀ v ∈ Icc (α * p₀ - 2 * ρ₅) (α * p₀) ∪ Icc (α * q₀) (α * q₀ + 2 * ρ₅), t₀ ≤ h (γ v))
    (hup : ∀ θ ∈ Icc (p₁ - r) (q₁ + r), t₆ ≤ h (a (e₁, θ))) :
    ∃ (f₀ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (Θ₁ : ℝ → M → M),
      Homeomorph.IsotopicThrough ⊤ f₀.toHomeomorph 1 ∧
      IsSlideParked h γ (f₀ ∘ γ) Θ Θ₁ a (α : ℝ)⁻¹ δ t₆ T c d ε ε' CA CL CB C'
        (α * pA) (α * pB) rJ e₁ p₁ q₁ r (α * p₀ - ρ₅) (α * q₀ + ρ₅) := by
  set lam := (α : ℝ)⁻¹ with hlamd
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hαp : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hlam0 : 0 < lam := inv_pos.2 hαp
  have hpq : (α : ℝ) * p₀ ≤ α * q₀ := mul_le_mul_of_nonneg_left S.cap.lt.le hαp.le
  have hAB : (α : ℝ) * pA ≤ α * pB := mul_le_mul_of_nonneg_left S.gap_lt.le hαp.le
  set P₀ := α * p₀ - 2 * ρ₅
  set P₁ := α * q₀ + 2 * ρ₅
  set a₂ := α * p₀ - ρ₅
  set b₂ := α * q₀ + ρ₅
  obtain ⟨χ, P, hχ⟩ := exists_isParking B (u₀ := α * p₀ - 3 * ρ₅) (p := P₀) (p' := a₂) (q' := b₂)
    (q := P₁) (by simp only [P₀]; linarith) (by simp only [P₀, a₂]; linarith)
    (by simp only [a₂, b₂]; linarith) (by simp only [b₂, P₁]; linarith)
    (by simp only [P₁]; linarith)
  have hline : ∀ u, a (-1, lam * u) = γ u := fun u => by
    rw [B.left_edge, mul_inv_cancel_left₀ hα]
  -- the edge points of the segments
  have hperz : ∀ (x : ℝ) (k : ℤ), γ (x + k) = γ x := fun x k => by
    simpa using B.knot_period.int_mul k x
  have hedge : ∀ θ x : ℝ, a (-1, θ) = γ x → (∀ w ∈ Icc P₀ P₁, ∀ k : ℤ, w ≠ x + k) →
      ∀ w ∈ Icc P₀ P₁, ∀ k : ℤ, θ ≠ lam * w + lam + k := by
    intro θ x hx hap w hw k hθ
    have h1 : a (-1, θ) = γ w := by
      rw [B.left_edge, hθ, hlamd]
      have : (α : ℝ) * ((α : ℝ)⁻¹ * w + (α : ℝ)⁻¹ + k) = w + ((1 + α * k : ℤ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [this, hperz]
    obtain ⟨j, hj⟩ := B.knot_injective _ _ (hx.symm.trans h1)
    exact hap w hw j hj
  have hleft : ∀ {L z : ℝ × ℝ} {s : ℝ}, L.1 = -1 → (L + s • (z - L)).1 = -1 →
      s = 0 ∨ z.1 = -1 := fun {L z s} hL he => by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hL] at he
    exact (mul_eq_zero.1 (show s * (z.1 - -1) = 0 by linarith)).imp id fun h' => by linarith
  have hconv : ∀ {p q x y s : ℝ}, x ∈ Icc p q → y ∈ Icc p q → s ∈ Icc (0 : ℝ) 1 →
      x + s * (y - x) ∈ Icc p q := fun {p q x y s} hx hy hs => by
    have := (convex_Icc p q).add_smul_sub_mem hx hy hs
    simpa using this
  have hJ : ∀ {x : ℝ}, x ∈ Icc ((α : ℝ) * pA - rJ) (α * pB + rJ) →
      ∀ w ∈ Icc P₀ P₁, ∀ k : ℤ, w ≠ x + k := fun {x} hx w hw k => (hlow w hw).2 x hx k
  have hfst : ∀ {C : ℝ × ℝ → ℝ × ℝ} {δ' : ℝ} {g : ℝ × ℝ → ℝ} {t : ℝ}, IsArcChart g t C δ' →
      ∀ {y σ : ℝ}, y ∈ Icc (-1 : ℝ) 1 → (C (y, σ)).1 = -1 →
        y = -1 ∨ y = 1 := fun {C δ' g t} hC {y σ} hy he => by
    rcases hy.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    rcases hy.2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    · have := hC.inside y ⟨h1, h2⟩ σ
      rw [he] at this
      norm_num at this
  set KC := Icc (-1 : ℝ) 1 ×ˢ Icc (-ε) ε
  set J := Icc ((α : ℝ) * pA - rJ) (α * pB + rJ)
  set I₂ := Icc a₂ b₂
  have hcA := Cs.first.smooth.continuous
  have hcL := Cs.cap.smooth.continuous
  have hcB := Cs.second.smooth.continuous
  have hcH := hC.smooth.continuous
  -- the five sets of segments
  have eA := P.eventually_apart (isCompact_segments (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc) : IsCompact (J ×ˢ KC)) (L := fun x => (-1, lam * x.1))
      (z := fun x => CA x.2) (by fun_prop) (by fun_prop)) (by
    rintro θ ⟨⟨s, u, y, σ⟩, ⟨hs, hu, hy, hσ⟩, he⟩ w hw k
    have e1 : (((-1 : ℝ), lam * u) + s • (CA (y, σ) - (-1, lam * u))).1 = -1 := congrArg Prod.fst he
    have e2 : lam * u + s * ((CA (y, σ)).2 - lam * u) = θ := congrArg Prod.snd he
    rcases hleft rfl e1 with h0 | h0
    · exact hedge θ u (by rw [← e2, h0, zero_mul, add_zero, hline]) (hJ hu) w hw k
    rcases hfst Cs.first hy h0 with rfl | rfl
    · obtain ⟨v, hv, hCv⟩ := F.first_outer σ (abs_le.2 hσ)
      rw [hCv] at e2
      exact hedge θ (u + s * (v - u)) (by rw [← hline, ← e2]; ring_nf)
        (hJ (hconv hu ⟨hv.1, by linarith [hv.2]⟩ hs)) w hw k
    · rw [(F.ends.first_finish σ (abs_le.2 hσ)).1] at h0
      norm_num at h0)
  have eB := P.eventually_apart (isCompact_segments (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc) : IsCompact (J ×ˢ KC)) (L := fun x => (-1, lam * x.1))
      (z := fun x => CB x.2) (by fun_prop) (by fun_prop)) (by
    rintro θ ⟨⟨s, u, y, σ⟩, ⟨hs, hu, hy, hσ⟩, he⟩ w hw k
    have e1 : (((-1 : ℝ), lam * u) + s • (CB (y, σ) - (-1, lam * u))).1 = -1 := congrArg Prod.fst he
    have e2 : lam * u + s * ((CB (y, σ)).2 - lam * u) = θ := congrArg Prod.snd he
    rcases hleft rfl e1 with h0 | h0
    · exact hedge θ u (by rw [← e2, h0, zero_mul, add_zero, hline]) (hJ hu) w hw k
    rcases hfst Cs.second hy h0 with rfl | rfl
    · obtain ⟨v, hv, hCv⟩ := F.second_outer σ (abs_le.2 hσ)
      rw [hCv] at e2
      exact hedge θ (u + s * (v - u)) (by rw [← hline, ← e2]; ring_nf)
        (hJ (hconv hu ⟨by linarith [hv.1], hv.2⟩ hs)) w hw k
    · rw [(F.ends.second_finish σ (abs_le.2 hσ)).1] at h0
      norm_num at h0)
  have eM := P.eventually_apart (isCompact_segments (isCompact_Icc.prod isCompact_Icc :
      IsCompact (J ×ˢ I₂)) (L := fun x => (-1, lam * x.1))
      (z := fun x => (1, lam * x.2 - δ)) (by fun_prop) (by fun_prop)) (by
    rintro θ ⟨⟨s, u, v⟩, ⟨hs, hu, -⟩, he⟩ w hw k
    have e1 : (((-1 : ℝ), lam * u) + s • ((1, lam * v - δ) - (-1, lam * u))).1 = -1 :=
      congrArg Prod.fst he
    have e2 : lam * u + s * (lam * v - δ - lam * u) = θ := congrArg Prod.snd he
    rcases hleft rfl e1 with h0 | h0
    · exact hedge θ u (by rw [← e2, h0, zero_mul, add_zero, hline]) (hJ hu) w hw k
    · norm_num at h0)
  have hsheet : ∀ x ∈ Icc a₂ b₂, ∀ w ∈ Icc P₀ P₁, ∀ k : ℤ, lam * x ≠ lam * w + lam + k := by
    intro x hx w hw k he
    have h1 : x - w = ((1 + α * k : ℤ) : ℝ) := by
      simp only [hlamd] at he
      field_simp at he
      push_cast
      linarith
    have h2 : |((1 + α * k : ℤ) : ℝ)| < 1 := by
      rw [← h1, abs_lt]
      simp only [P₀, P₁, a₂, b₂] at hx hw
      constructor <;> linarith [hx.1, hx.2, hw.1, hw.2]
    have h3 : (1 + α * k : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    have h4 : (α : ℤ) ∣ 1 := ⟨-k, by linarith⟩
    have := Int.le_of_dvd one_pos h4
    have := B.two_le
    omega
  have eL := P.eventually_apart (isCompact_segments (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc) : IsCompact (I₂ ×ˢ KC)) (L := fun x => (-1, lam * x.1))
      (z := fun x => CL x.2) (by fun_prop) (by fun_prop)) (by
    rintro θ ⟨⟨s, u, y, σ⟩, ⟨hs, hu, hy, hσ⟩, he⟩ w hw k
    have e1 : (((-1 : ℝ), lam * u) + s • (CL (y, σ) - (-1, lam * u))).1 = -1 := congrArg Prod.fst he
    have e2 : lam * u + s * ((CL (y, σ)).2 - lam * u) = θ := congrArg Prod.snd he
    rcases hleft rfl e1 with h0 | h0
    · rw [← e2, h0, zero_mul, add_zero]
      exact hsheet u hu w hw k
    obtain ⟨v, hv, hCv⟩ : ∃ v ∈ Icc a₂ b₂, CL (y, σ) = (-1, lam * v) := by
      rcases hfst Cs.cap hy h0 with rfl | rfl
      · exact ⟨_, (F.ends.mem σ (abs_le.2 hσ)).1, (F.ends.first_finish σ (abs_le.2 hσ)).2⟩
      · exact ⟨_, (F.ends.mem σ (abs_le.2 hσ)).2, (F.ends.second_finish σ (abs_le.2 hσ)).2⟩
    rw [hCv] at e2
    rw [← e2, show lam * u + s * (lam * v - lam * u) = lam * (u + s * (v - u)) by ring]
    exact hsheet _ (hconv hu hv hs) w hw k)
  have eH := P.eventually_apart (isCompact_segments (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc) : IsCompact (Icc (p₁ - r) (q₁ + r) ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-ε') ε')))
      (L := fun x => (e₁, x.1)) (z := fun x => C' x.2) (by fun_prop) (by fun_prop)) (by
    rintro θ ⟨⟨s, u, y, σ⟩, ⟨hs, hu, hy, hσ⟩, he⟩ w hw k
    have e1 : ((e₁, u) + s • (C' (y, σ) - (e₁, u))).1 = -1 := congrArg Prod.fst he
    have e2 : u + s * ((C' (y, σ)).2 - u) = θ := congrArg Prod.snd he
    have hmem : e₁ = -1 ∧ θ ∈ Icc (p₁ - r) (q₁ + r) := by
      rcases hy.1.eq_or_lt with h1 | h1
      · obtain ⟨hf1, hs1⟩ := F.high_outer σ (abs_le.2 hσ) y (Or.inl h1.symm)
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, hf1, sub_self, smul_eq_mul,
          mul_zero, add_zero] at e1
        exact ⟨e1, e2 ▸ hconv hu hs1 hs⟩
      rcases hy.2.eq_or_lt with h2 | h2
      · obtain ⟨hf1, hs1⟩ := F.high_outer σ (abs_le.2 hσ) y (Or.inr h2)
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, hf1, sub_self, smul_eq_mul,
          mul_zero, add_zero] at e1
        exact ⟨e1, e2 ▸ hconv hu hs1 hs⟩
      · have h3 := abs_lt.1 (hC.inside y ⟨h1, h2⟩ σ)
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at e1
        rcases (abs_eq zero_le_one).1 (show |e₁| = 1 by
          rcases hhigh.edge_eq with rfl | rfl <;> simp) with h4 | h4
        · rw [h4] at e1
          nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 h3.1.le)]
        · rw [h4] at e1
          have : s = 0 := (mul_eq_zero.1 (show s * ((C' (y, σ)).1 + 1) = 0 by linarith)).elim id
            fun h' => absurd h' (by linarith [h3.1])
          rw [this, zero_mul, add_zero] at e2
          exact ⟨h4, e2 ▸ hu⟩
    refine hedge θ (α * θ) (B.left_edge θ) (fun w' hw' k' hw'' => ?_) w hw k
    have h1 := hup θ hmem.2
    rw [hmem.1, B.left_edge, ← hperz _ k', ← hw''] at h1
    exact (lt_trans (hlow w' hw').1 h56).not_ge h1)
  obtain ⟨c₁, d₁, hc₁, hd₁, hreg₁, hknot₁⟩ :=
    exists_larger_slab hh B.knot_smooth B.knot_period hΘ.lt.le hslab hknot
  obtain ⟨s, ⟨⟨hhts, ⟨hsA, hsB, hsM, hsL, hsH⟩⟩, hs⟩⟩ :=
    ((((P.eventually_heights B hh hmorse hmfd hknot₁ (t := t₅) fun v hv => (hlow v hv).1).and
      (eA.and (eB.and (eM.and (eL.and eH))))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨hmfd₁, hext, hwidth, hknot₁', hlow₁⟩ := hhts
  obtain ⟨f₀, hf₀, hf₀γ⟩ := P.exists_isotopic o B hs
  set γ₁ := parkedKnot a χ lam lam (α * p₀ - 3 * ρ₅) s with hγ₁
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁ := hf₀γ ▸ f₀.contMDiff.comp B.knot_smooth
  have hsame : ∀ x, t₅ ≤ h x → (x ∈ range γ₁ ↔ x ∈ range γ) := fun x hx =>
    P.mem_range_iff_above B.knot_period (fun v hv => (hlow v hv).1) hlow₁ hx
  obtain ⟨Θ₁, hΘ₁, hagree⟩ := hΘ.exists_isKnotFlow_eq_above hh hsm
    (hf₀γ ▸ B.knot_period.comp f₀)
    (fun v w he => by
      rw [← hf₀γ] at he
      exact B.knot_injective v w (f₀.injective he))
    (fun v => hf₀γ ▸ curveVelocity_diffeomorph_comp_ne_zero B.knot_smooth (B.knot_immersed v) f₀)
    hc₁ hd₁ hreg₁ hknot₁' h56 fun x hx _ => hsame x hx.le
  have hwindow : ∀ v, inWindow (α * p₀ - 3 * ρ₅) v ∉ Ioo P₀ P₁ → γ₁ v = γ v := fun v hv =>
    P.parkedKnot_eq B.knot_period (Or.inl hv)
  have hin : ∀ v u : ℝ, u = inWindow (α * p₀ - 3 * ρ₅) v → ∃ k : ℤ, u = v + k := fun v u hu =>
    ⟨-⌊v - (α * p₀ - 3 * ρ₅)⌋, by rw [hu, inWindow]; push_cast; ring⟩
  have hγagree : ∀ u ∈ J, γ₁ u = γ u := fun u hu => hwindow u fun hw => by
    obtain ⟨k, hk⟩ := hin u _ rfl
    exact hJ hu _ (Ioo_subset_Icc_self hw) k hk
  have hclear : ∀ {X : Type} [TopologicalSpace X] {K : Set X} {L z : X → ℝ × ℝ},
      (∀ u ∈ Icc P₀ P₁, ∀ k : ℤ, parkedCurve χ lam lam s u + (0, (k : ℝ)) ∉
        (fun x : ℝ × X => L x.2 + x.1 • (z x.2 - L x.2)) '' (Icc (0 : ℝ) 1 ×ˢ K)) →
      ∀ x ∈ K, IsClearSegment γ₁ a (L x) (z x) := fun {X} _ {K L z} hsep x hx p hp hp1 => by
    rw [segment_eq_image'] at hp
    obtain ⟨r', hr', rfl⟩ := hp
    exact P.band_notMem B hs hp1.le (fun he => absurd he hp1.ne) fun _ u hu k he =>
      hsep u hu k ⟨(r', x), ⟨hr', hx⟩, he.symm⟩
  rw [← hf₀γ] at hγ₁
  refine ⟨f₀, Θ₁, hf₀, ?_⟩
  rw [hf₀γ]
  refine ⟨?_, hΘ₁, hagree, fun x hx => hsame x (h56.le.trans hx),
    fun v hv => hwindow v fun hw => ?_,
    fun v hv => hknot₁' v (Icc_subset_Icc hc₁.le hd₁.le hv), hmfd₁, hext, hwidth, hγagree,
    fun v hv u hu k => hJ hu v ⟨by simp only [P₀]; linarith [hv.1],
      by simp only [P₁]; linarith [hv.2]⟩ k, by linarith,
    fun v hv => (hlow v ⟨by simp only [P₀]; linarith [hv.1],
      by simp only [P₁]; linarith [hv.2]⟩).1.trans h56,
    fun v hv => ?_, hup, fun u hu y hy σ hσ =>
      hclear (L := fun x => (-1, lam * x.1)) (z := fun x => CA x.2)
        hsA (u, y, σ) (mk_mem_prod hu (mk_mem_prod hy (abs_le.1 hσ))),
    fun u hu y hy σ hσ =>
      hclear (L := fun x => (-1, lam * x.1)) (z := fun x => CB x.2)
        hsB (u, y, σ) (mk_mem_prod hu (mk_mem_prod hy (abs_le.1 hσ))),
    fun u hu v hv => hclear (L := fun x => (-1, lam * x.1))
        (z := fun x => (1, lam * x.2 - δ)) hsM (u, v) (mk_mem_prod hu hv),
    fun v hv y hy σ hσ =>
      hclear (L := fun x => (-1, lam * x.1)) (z := fun x => CL x.2)
        hsL (v, y, σ) (mk_mem_prod hv (mk_mem_prod hy (abs_le.1 hσ))),
    fun θ hθ y hy σ hσ =>
      hclear (L := fun x => (e₁, x.1)) (z := fun x => C' x.2)
        hsH (θ, y, σ) (mk_mem_prod hθ (mk_mem_prod hy (abs_le.1 hσ))), fun x hx hxI hfoot => ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨_, ?_, rfl⟩
    obtain ⟨h1, h2⟩ := P.mem (inWindow (α * p₀ - 3 * ρ₅) v)
    simp only [parkedCurve, mem_ofPred, abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  · have h1 := Ioo_subset_Icc_self hw
    rcases hv with hv | hv
    · rw [← apply_inWindow B.knot_period (α * p₀ - 3 * ρ₅) v] at hv
      linarith [(hlow _ h1).1]
    · have h2 := hlow₁ _ h1
      rw [show γ₁ v = parkedKnot a χ lam lam (α * p₀ - 3 * ρ₅) s
        (inWindow (α * p₀ - 3 * ρ₅) v) by
        simp only [parkedKnot, inWindow_of_mem (inWindow_mem _ v)]; rfl] at hv
      linarith
  · rw [show γ v = a (-1, lam * v) from (hline v).symm]
    refine P.band_notMem B hs (by simp) (fun _ w hw => ?_) fun he => by norm_num at he
    rw [hline] at hw
    obtain ⟨k, hk⟩ := B.knot_injective _ _ hw
    rw [hk, inWindow_add_int, inWindow_of_mem
      ⟨by linarith [hv.1], by linarith [hv.2]⟩, hχ v hv]
    exact one_ne_zero
  · obtain ⟨u, rfl⟩ := hx
    by_cases hw : inWindow (α * p₀ - 3 * ρ₅) u ∈ Ioo P₀ P₁
    swap
    · exact ⟨u, hwindow u hw⟩
    exfalso
    set w := inWindow (α * p₀ - 3 * ρ₅) u
    rw [← apply_inWindow B.knot_period (α * p₀ - 3 * ρ₅) u] at hxI hfoot
    have hf : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp B.knot_smooth).contDiff
    have hfin : (range γ ∩ h ⁻¹' {T}).Finite := finite_range_inter_level hh B.knot_smooth
      B.knot_period fun v hv => hknot v (hv.symm ▸ hT)
    have hback : ∀ x : ℝ, γ ((α : ℝ) * x) = a (-1, x) := fun x => (B.left_edge x).symm
    have hp : h (γ ((α : ℝ) * p₀)) = t₀ := hback p₀ ▸ S.cap.apply_ends.1
    have hq : h (γ ((α : ℝ) * q₀)) = t₀ := hback q₀ ▸ S.cap.apply_ends.2
    have hcap : ∀ v ∈ Ioo ((α : ℝ) * p₀) (α * q₀), h (γ v) < t₀ := fun v hv => by
      rw [← hline]
      refine S.cap.below _ ⟨?_, ?_⟩
      · rw [hlamd, lt_inv_mul_iff₀ hαp]
        exact hv.1
      · rw [hlamd, inv_mul_lt_iff₀ hαp]
        exact hv.2
    have hpass : ∀ {p q : ℝ}, (∀ v ∈ Icc p q, h (γ v) ∈ Icc c d) → p ≤ q →
        levelProj h Θ T (γ p) = levelProj h Θ T (γ q) := fun hI hle =>
      hΘ.levelProj_eq_of_mem hh.continuous B.knot_smooth.continuous hfin hT hI
        (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
    have hw' := Ioo_subset_Icc_self hw
    have hout : ∀ {p q : ℝ}, Icc p q ⊆
        Icc P₀ (α * p₀) ∪ Icc (α * q₀) P₁ → Icc p q ⊆ Icc P₀ P₁ →
        ∀ v ∈ Icc p q, h (γ v) ∈ Icc c d := fun hs' hs'' v hv =>
      ⟨hc.trans (hside v (hs' hv)), ((hlow v (hs'' hv)).1.le).trans h5d⟩
    have hcases : levelProj h Θ T (γ w) = levelProj h Θ T (γ (α * p₀)) ∨
        levelProj h Θ T (γ w) = levelProj h Θ T (γ (α * q₀)) := by
      rcases le_or_gt w (α * p₀) with h1 | h1
      · exact Or.inl (hpass (hout (fun v hv => Or.inl ⟨hw'.1.trans hv.1, hv.2⟩)
          (fun v hv => ⟨hw'.1.trans hv.1,
            hv.2.trans (hpq.trans (by simp only [P₁]; linarith))⟩)) h1)
      rcases le_or_gt (α * q₀) w with h2 | h2
      · exact Or.inr (hpass (hout (fun v hv => Or.inr ⟨hv.1, hv.2.trans hw'.2⟩)
          (fun v hv => ⟨le_trans (by simp only [P₀]; linarith) hv.1, hv.2.trans hw'.2⟩)) h2).symm
      rcases valley_in_slab hf.continuous hp hq hcap hd hknot ⟨h1.le, h2.le⟩ hxI.1 with h3 | h3
      · exact Or.inl (hpass h3 h1.le).symm
      · exact Or.inr (hpass h3 h2.le)
    obtain ⟨hA, hB', -⟩ := S.gap_slopes B hreg
    have key : ∀ {x y : ℝ}, x ∈ J → y ∈ Icc P₀ P₁ → h (γ x) = t₀ → h (γ y) = t₀ →
        levelProj h Θ T (γ w) = levelProj h Θ T (γ x) →
        levelProj h Θ T (γ w) = levelProj h Θ T (γ y) → False := fun hx hy hxt hyt e1 e2 => by
      obtain ⟨k, hk⟩ := B.knot_injective _ _
        (hΘ.eq_of_levelProj_eq (hxt.trans hyt.symm) (e1.symm.trans e2))
      exact hJ hx _ hy k hk
    have hAJ : (α : ℝ) * pA ∈ J := ⟨by linarith, by linarith⟩
    have hBJ : (α : ℝ) * pB ∈ J := ⟨by linarith, by linarith⟩
    have hpP : (α : ℝ) * p₀ ∈ Icc P₀ P₁ := ⟨by simp only [P₀]; linarith, by
      simp only [P₁]; linarith⟩
    have hqP : (α : ℝ) * q₀ ∈ Icc P₀ P₁ := ⟨by simp only [P₀]; linarith, by
      simp only [P₁]; linarith⟩
    rcases hfoot with e | e <;> rcases hcases with e' | e'
    exacts [key hAJ hpP hA hp e e', key hAJ hqP hA hq e e', key hBJ hpP hB' hp e e',
      key hBJ hqP hB' hq e e']

end Manifold3.SeifertIsotopy.Thin

end
