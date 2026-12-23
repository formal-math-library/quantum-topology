/-
The low and the high stretch after a slide.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgePair
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FlattenFamily
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideFoot
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlidePark

/-!
# The stretches of a slide

A parked knot is moved along the chain of a slide and along a high arc. The two moved stretches
are then flattened to the middle layers, and the foot of the low one is moved through a given
family of foot curves. They become a low and a high stretch, and the rest of the knot stays.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSlideParked.exists_stretches`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {γ γ₁ : ℝ → M} {Θ Θ₁ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M}
  {δ t₀ t₁ t₆ T c d ε ε' : ℝ} {pA pB p₀ q₀ ρ₀ rJ e₁ p₁ q₁ r a₂ b₂ : ℝ}
  {wA wl wB wh : ℝ → ℝ × ℝ} {CA CL CB C' : ℝ × ℝ → ℝ × ℝ} {κA κB : ℝ → ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The ends of a segment are within the radius of a fit of it. -/
theorem IsSlideFit.window {lam A B : ℝ}
    (F : IsSlideFit h γ lam δ t₀ ε ε' CA CL CB C' κA κB A B ρ₀ rJ e₁ p₁ q₁ r a₂ b₂)
    (hAB : A ≤ B) : A ∈ Icc (A - rJ) (B + rJ) ∧ B ∈ Icc (A - rJ) (B + rJ) := by
  have := F.pos.trans_le F.le
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

section Chain

variable (B : IsBandMap γ α a) (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε)
  (F : IsSlideFit h γ (α : ℝ)⁻¹ δ t₀ ε ε' CA CL CB C' κA κB (α * pA) (α * pB) ρ₀ rJ e₁ p₁ q₁ r
    a₂ b₂)
  (P : IsSlideParked h γ γ₁ Θ Θ₁ a (α : ℝ)⁻¹ δ t₆ T c d ε ε' CA CL CB C' (α * pA) (α * pB) rJ
    e₁ p₁ q₁ r a₂ b₂) (hAB : pA ≤ pB)
include B Cs F P hAB

/-- The ends of the chain are on the parked knot. -/
theorem IsSlideParked.slideChain_ends {σ : ℝ} (hσ : |σ| ≤ ε) :
    slideChain a CA CL CB (-1, σ) ∈ range γ₁ ∧ slideChain a CA CL CB (1, σ) ∈ range γ₁ := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hAB' : (α : ℝ) * pA ≤ α * pB := mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg α)
  obtain ⟨u, hu, he⟩ := F.first_outer σ hσ
  obtain ⟨v, hv, he'⟩ := F.second_outer σ hσ
  rw [Cs.slideChain_neg_one hσ, Cs.slideChain_one hσ, he, he', B.left_edge, B.left_edge,
    mul_inv_cancel_left₀ hα, mul_inv_cancel_left₀ hα]
  exact ⟨⟨u, P.agree u ⟨hu.1, by linarith [hu.2]⟩⟩, ⟨v, P.agree v ⟨by linarith [hv.1], hv.2⟩⟩⟩

/-- Between its ends the chain is off the parked knot. -/
theorem IsSlideParked.slideChain_notMem {σ z : ℝ} (hσ : |σ| ≤ ε) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    slideChain a CA CL CB (z, σ) ∉ range γ₁ := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  obtain ⟨hA, -⟩ := F.window (mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg α))
  have hκ := F.ends.mem σ hσ
  rcases lt_or_ge z (-1 / 2) with h1 | h1
  · rw [Cs.slideChain_first hσ (by linarith)]
    exact P.clear_first _ hA _ (chainStep_mem hz.1.le) σ hσ _ (right_mem_segment ℝ _ _)
      (Cs.first.inside _ (chainStep_mem_Ioo ⟨hz.1, h1⟩) σ)
  rcases le_or_gt z (-1 / 4) with h2 | h2
  · rw [Cs.slideChain_rest_first hσ ⟨h1, h2⟩, (F.ends.first_finish σ hσ).2, B.left_edge,
      mul_inv_cancel_left₀ hα]
    exact P.free _ hκ.1
  rcases lt_or_ge z (1 / 4) with h3 | h3
  · rw [Cs.slideChain_cap hσ ⟨h1, by linarith⟩]
    exact P.clear_cap _ hκ.1 _ (edgeStep_mem _ _ _) σ hσ _ (right_mem_segment ℝ _ _)
      (Cs.cap.inside _ (capStep_mem_Ioo ⟨h2, h3⟩) σ)
  rcases le_or_gt z (1 / 2) with h4 | h4
  · rw [Cs.slideChain_rest_second hσ ⟨h3, h4⟩, (F.ends.second_finish σ hσ).2, B.left_edge,
      mul_inv_cancel_left₀ hα]
    exact P.free _ hκ.2
  · rw [Cs.slideChain_second hσ h3]
    exact P.clear_second _ hA _ (chainStep_mem (by linarith [hz.2])) σ hσ _
      (right_mem_segment ℝ _ _)
      (Cs.second.inside _ (chainStep_mem_Ioo ⟨by linarith [hz.2], by linarith⟩) σ)

end Chain

/-- A bridge curve on a shorter widening of its interval. -/
theorem IsBridgeCurve.of_le {g : ℝ × ℝ → ℝ} {t e lam μ η η₁ p q : ℝ} {w : ℝ → ℝ × ℝ}
    {C : ℝ × ℝ → ℝ × ℝ} {y τ : ℝ → ℝ} (K : IsBridgeCurve g t e lam μ w C δ y τ p q η)
    (hη₁ : 0 < η₁) (hle : η₁ ≤ η) : IsBridgeCurve g t e lam μ w C δ y τ p q η₁ where
  chart := K.chart
  arc := K.arc
  y_smooth := K.y_smooth
  τ_smooth := K.τ_smooth
  lt := K.lt
  pos := hη₁
  y_left := K.y_left
  y_right := K.y_right
  y_mono := K.y_mono
  y_deriv := K.y_deriv
  bound u hu := K.bound u (Ioo_subset_Ioo (by linarith) (by linarith) hu)
  edge u hu := K.edge u (Ioo_subset_Ioo (by linarith) (by linarith) hu)
  ends := K.ends

/-- Near an interval on which a function has values in an open interval it still has them. -/
theorem exists_Ioo_mapsTo {τ : ℝ → ℝ} (hτ : Continuous τ) {p q η e : ℝ} (hpq : p ≤ q) (hη : 0 < η)
    (he : ∀ u ∈ Icc p q, τ u ∈ Ioo 0 e) :
    ∃ η₁, 0 < η₁ ∧ η₁ ≤ η ∧ ∀ u ∈ Ioo (p - η₁) (q + η₁), τ u ∈ Ioo 0 e := by
  obtain ⟨η₁, h1, h2, h3⟩ := exists_Ioo_subset_of_isOpen hpq hη (isOpen_Ioo.preimage hτ) he
  exact ⟨η₁, h1, h2, fun u hu => h3 hu⟩

/-- The two stretches of a slide: positions and heights of the low one, and of the high one with
the bridge curve. -/
structure IsStretchPair (h : M → ℝ) (γ : ℝ → M) (a : ℝ × ℝ → M) (lam ν t₀ t₁ : ℝ)
    (wh : ℝ → ℝ × ℝ) (C' : ℝ × ℝ → ℝ × ℝ) (κA κB : ℝ → ℝ) (A B A' B' ρ ρ₁ ε ε' e₁ e₂ : ℝ)
    (y τ v : ℝ → ℝ) (p q η m u₁ u₂ u₃ u₄ : ℝ) (y' τ' : ℝ → ℝ) (p' q' η' m' : ℝ) : Prop where
  profile : IsSlideProfile (fun u => h (γ u) - t₀) κA κB A B ρ₁ ε y τ v p q η m u₁ u₂ u₃ u₄
  curve : IsBridgeCurve (fun z => -(h ∘ a) z) (-t₁) e₁ lam ν wh C' ε' y' τ' p' q' η'
  start_mem : p' ∈ Ioo (A' - ρ₁) A'
  finish_mem : q' ∈ Ioo B' (B' + ρ₁)
  η_le : η' ≤ ρ₁
  min_mem : m' ∈ Ioo p' q'
  bound : ∀ u ∈ Icc p' q', τ' u ≤ ρ₁
  falls : ∀ u ∈ Ico p' m', deriv τ' u < 0
  rises : ∀ u ∈ Ioc m' q', 0 < deriv τ' u
  pos : 0 < ρ₁
  le : 2 * ρ₁ ≤ ρ
  low : ∀ u ∈ Ioo (p - η) (q + η), τ u ∈ Ioo 0 e₂
  high : ∀ u ∈ Ioo (p' - η') (q' + η'), τ' u ∈ Ioo 0 e₂

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] in
/-- **Heights of the stretches exist**, as small and as near the segments as wanted. -/
theorem IsSlideFit.exists_stretchPair (hf : ContDiff ℝ ∞ (h ∘ γ))
    (hreg₁ : IsRegularLevel (h ∘ a) t₁) {lam A B' : ℝ}
    (F : IsSlideFit h γ lam δ t₀ ε ε' CA CL CB C' κA κB A B' ρ₀ rJ e₁ p₁ q₁ r a₂ b₂)
    (hlam : 0 < lam) (hAB : A < B') (hA : h (γ A) = t₀) (hB : h (γ B') = t₀)
    (hC : IsArcChart (fun z => -(h ∘ a) z) (-t₁) C' ε') (hC0 : ∀ y, C' (y, 0) = wh y)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh) {ν A₃ B₃ ρ e₂ : ℝ}
    (hA₃ : lam * A₃ + ν = p₁) (hB₃ : lam * B₃ + ν = q₁) (hρ : 0 < ρ) (he₂ : 0 < e₂)
    (hr : 0 < r) :
    ∃ (ρ₁ : ℝ) (y τ v : ℝ → ℝ) (p q η m u₁ u₂ u₃ u₄ : ℝ) (y' τ' : ℝ → ℝ) (p' q' η' m' : ℝ),
      2 * ρ₁ ≤ ρ₀ ∧ 2 * ρ₁ ≤ r ∧
      IsStretchPair h γ a lam ν t₀ t₁ wh C' κA κB A B' A₃ B₃ ρ ρ₁ ε ε' e₁ e₂
        y τ v p q η m u₁ u₂ u₃ u₄ y' τ' p' q' η' m' := by
  set f := fun u => h (γ u) - t₀ with hfd
  have hfs : ContDiff ℝ ∞ f := hf.sub contDiff_const
  have hfA : f A = 0 := by simp [f, hA]
  have hfB : f B' = 0 := by simp [f, hB]
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1
    ((((hfs.continuous.comp (continuous_const.sub continuous_id)).continuousAt (x := (0 : ℝ))
      ).eventually (gt_mem_nhds (show f (A - id (0 : ℝ)) < e₂ by simpa [hfA] using he₂))).and
    (((hfs.continuous.comp (continuous_const.add continuous_id)).continuousAt (x := (0 : ℝ))
      ).eventually (gt_mem_nhds (show f (B' + id (0 : ℝ)) < e₂ by simpa [hfB] using he₂))))
  obtain ⟨ρ₁, hρ₁, h1, h2, h3, h4, h5⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ 2 * ρ₁ ≤ ρ ∧ 2 * ρ₁ ≤ ρ₀ ∧
      2 * ρ₁ ≤ r ∧ ρ₁ < e₂ ∧ 2 * ρ₁ < η₀ := by
    set m := min ρ (min ρ₀ (min r (min e₂ η₀)))
    have hm : 0 < m := lt_min hρ (lt_min F.pos (lt_min hr (lt_min he₂ hη₀)))
    have i1 : m ≤ ρ := min_le_left _ _
    have i2 : m ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
    have i3 : m ≤ r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have i4 : m ≤ e₂ := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have i5 : m ≤ η₀ := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨m / 3, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hmono : ∀ s ∈ Ioo 0 ε, ∀ r ∈ Ioo 0 ε, κA s < κB r := by
    intro s hs r hr
    have hd : StrictAntiOn κA (Ioo 0 ε) := strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      F.first_smooth.continuous.continuousOn fun x hx => F.first_falls x (interior_subset hx)
    have hu : StrictMonoOn κB (Ioo 0 ε) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      F.second_smooth.continuous.continuousOn fun x hx => F.second_rises x (interior_subset hx)
    rcases le_total s r with h' | h'
    · exact (F.ends.lt s hs).trans_le (hu.monotoneOn hs hr h')
    · exact (hd.antitoneOn hr hs h').trans_lt (F.ends.lt r hr)
  obtain ⟨y, τ, v, p, q, η, m, u₁, u₂, u₃, u₄, P⟩ := exists_slideProfile hfs F.first_smooth
    F.second_smooth F.pos hAB hfA hfB F.down F.up F.small F.first_falls F.second_rises hmono
    hρ₁ (by linarith)
  obtain ⟨y', τ', p', q', η₁, m', -, K, hp', hp'A, hBq', hq', hη₁, hm', -, hb', hdown, hup, -⟩ :=
    (show IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ (lam * A₃ + ν) (lam * B₃ + ν) wh by
      rw [hA₃, hB₃]; exact hhigh).exists_bridgeCurve_of_chart hC hC0 hreg₁.neg hlam hρ₁ one_pos
  obtain ⟨η', hη', hη'le, hη'τ⟩ := exists_Ioo_mapsTo K.τ_smooth.continuous K.lt.le K.pos
    (e := e₂) fun u hu => ⟨(hb' u hu).1, (hb' u hu).2.trans_lt h4⟩
  refine ⟨ρ₁, y, τ, v, p, q, η, m, u₁, u₂, u₃, u₄, y', τ', p', q', η', m', h2, h3,
    P, K.of_le hη' hη'le, ⟨hp', hp'A⟩, ⟨hBq', hq'⟩, hη'le.trans hη₁, hm',
    fun u hu => (hb' u hu).2, hdown, hup, hρ₁, h1, fun u hu => ⟨(P.small u hu).1, ?_⟩, hη'τ⟩
  have hpA := P.start_mem
  have hBq := P.finish_mem
  have hη := P.η_le
  have hdist : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ρ₁ → dist x 0 < η₀ := fun x hx hx' => by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  by_cases hI : u ∈ Ioo p q
  · exact (P.bound u (Ioo_subset_Icc_self hI)).trans_lt h4
  rw [P.outer u hI]
  rcases le_or_gt u p with hu' | hu'
  · simpa [f] using (hball (hdist (A - u) (by linarith [hpA.2])
      (by linarith [hu.1, hpA.1]))).1
  · have hu'' : q ≤ u := not_lt.1 fun h' => hI ⟨hu', h'⟩
    simpa [f] using (hball (hdist (u - B') (by linarith [hBq.1])
      (by linarith [hu.2, hBq.2]))).2

/-- **A slide gives a low and a high stretch.** -/
theorem IsSlideParked.exists_stretches (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hεT : t₀ + ε < T) (hε'T : T < t₁ - ε') (hreg₀ : IsRegularLevel (h ∘ a) t₀)
    (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    (hC : IsArcChart (fun z => -(h ∘ a) z) (-t₁) C' ε') (hC0 : ∀ y, C' (y, 0) = wh y) (hr : 0 < r)
    (F : IsSlideFit h γ (α : ℝ)⁻¹ δ t₀ ε ε' CA CL CB C' κA κB (α * pA) (α * pB) ρ₀ rJ e₁ p₁ q₁ r
      a₂ b₂)
    {f₀ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (P : IsSlideParked h γ (f₀ ∘ γ) Θ Θ₁ a (α : ℝ)⁻¹ δ t₆ T c d ε ε' CA CL CB C' (α * pA)
      (α * pB) rJ e₁ p₁ q₁ r a₂ b₂)
    {W : ℝ → ℝ → M} (hW0 : ∀ z, W 0 z = Θ₁ (T - t₀) (slideChain a CA CL CB (z, 0)))
    (hW : IsFootFamily h (f₀ ∘ γ) T univ (fun r z _ => W r z) 0)
    {ν A' B' : ℝ} (hν : ∀ s : ℝ, a (e₁, (α : ℝ)⁻¹ * s + ν) = γ s)
    (hA' : (α : ℝ)⁻¹ * A' + ν = p₁) (hB' : (α : ℝ)⁻¹ * B' + ν = q₁) (k : ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    (hbefore : (α : ℝ) * pB + 5 * ρ ≤ A' + k) (hafter : B' + k + 5 * ρ ≤ α * pA + 1)
    (hρt : t₀ + 2 * ρ < t₁) :
    ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y τ y' τ' : ℝ → ℝ) (p q η m p' q' η' m' : ℝ),
      Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      IsLowStretch h (f₀ ∘ γ) Θ₁ f t₀ t₁ T (W 1) (α * pA) (α * pB) ρ y τ p q η m ∧
      IsHighStretch h (f₀ ∘ γ) Θ₁ f t₀ t₁ T (fun s => levelProj h Θ₁ T (a (wh s))) (A' + k)
        (B' + k) ρ y' τ' p' q' η' m' ∧
      ∀ s ∈ Ico ((α : ℝ) * pA - 2 * ρ) (α * pA - 2 * ρ + 1), s ∉ Ioo p q → s ∉ Ioo p' q' →
        f (f₀ (γ s)) = f₀ (γ s) := by
  set lam := (α : ℝ)⁻¹
  set γ₁ := f₀ ∘ γ with hγ₁
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hαp : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hlam : 0 < lam := inv_pos.2 hαp
  have hlam1 : lam ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (by have := B.two_le; omega))
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁ := f₀.contMDiff.comp B.knot_smooth
  have hper : Periodic γ₁ 1 := B.knot_period.comp f₀
  have hinj : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k :=
    fun s r he => B.knot_injective s r (f₀.injective he)
  have himm : ∀ s, curveVelocity γ₁ s ≠ 0 :=
    fun s => curveVelocity_diffeomorph_comp_ne_zero B.knot_smooth (B.knot_immersed s) f₀
  have hline : ∀ u, a (-1, lam * u) = γ u := fun u => by
    rw [B.left_edge, mul_inv_cancel_left₀ hα]
  have hε := Cs.first.pos
  have hε' := hC.pos
  set μ := ν - lam * k with hμ
  set A₃ := A' + k
  set B₃ := B' + k
  have hedge : ∀ u : ℝ, a (e₁, lam * u + μ) = γ u := fun u => by
    rw [show lam * u + μ = lam * (u - k) + ν by rw [hμ]; ring, hν]
    simpa using B.knot_period.sub_int_mul_eq k (x := u)
  have hA₃ : lam * A₃ + μ = p₁ := by simp only [A₃, hμ]; linarith
  have hB₃ : lam * B₃ + μ = q₁ := by simp only [B₃, hμ]; linarith
  have hAB₃ : A₃ < B₃ := lt_of_mul_lt_mul_left (by linarith [hhigh.lt]) hlam.le
  obtain ⟨hA, hB, -, -, -⟩ := S.gap_slopes B hreg₀
  have hAB : (α : ℝ) * pA < α * pB := mul_lt_mul_of_pos_left S.gap_lt hαp
  -- heights at which the ends are apart
  obtain ⟨e₂, he₂, hsep⟩ : ∃ e₂ > 0, ∀ σ : ℝ, |σ| < e₂ → (|σ| ≤ ε ∧ |σ| ≤ ε') ∧
      a (CL (-1, σ)) ≠ a (CL (1, σ)) ∧ a (CA (-1, σ)) ≠ a (CB (-1, σ)) ∧
        a (C' (-1, σ)) ≠ a (C' (1, σ)) := by
    have hne : ∀ {C D : ℝ × ℝ → ℝ × ℝ} {x z : ℝ}, Continuous C → Continuous D →
        a (C (x, 0)) ≠ a (D (z, 0)) → ∀ᶠ σ in 𝓝 (0 : ℝ), a (C (x, σ)) ≠ a (D (z, σ)) :=
      fun {C D x z} hC hD hn => (isOpen_ne_fun
        (B.smooth.continuous.comp (hC.comp (Continuous.prodMk_right x)))
        (B.smooth.continuous.comp (hD.comp (Continuous.prodMk_right z)))).mem_nhds hn
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
      ((hne (C := CL) (D := CL) (x := -1) (z := 1) Cs.cap.smooth.continuous
          Cs.cap.smooth.continuous (by
          rw [Cs.cap_arc, Cs.cap_arc, S.cap.left, S.cap.right]
          exact B.left_edge_ne S.cap.lt S.cap_short)).and
        ((hne (C := CA) (D := CB) (x := -1) (z := -1) Cs.first.smooth.continuous
          Cs.second.smooth.continuous (by
          rw [Cs.first_arc, Cs.second_arc, S.first_left, S.second_left]
          exact B.left_edge_ne S.gap_lt S.gap_short)).and
        (hne (C := C') (D := C') (x := -1) (z := 1) hC.smooth.continuous hC.smooth.continuous (by
          rw [hC0, hC0, hhigh.left, hhigh.right, ← hA₃, ← hB₃, hedge, hedge]
          intro he
          obtain ⟨j, hj⟩ := B.knot_injective _ _ he
          exact hAB₃.ne (eq_of_eq_add_int hj (by linarith) (by linarith))))))
    refine ⟨min η (min ε ε'), lt_min hη (lt_min hε hε'), fun σ hσ =>
      ⟨⟨?_, ?_⟩, hball ?_⟩⟩
    · exact hσ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact hσ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    · rw [dist_zero_right, Real.norm_eq_abs]
      exact hσ.trans_le (min_le_left _ _)
  obtain ⟨ρ₁, y, τ, v, p, q, η, m, u₁, u₂, u₃, u₄, y', τ', p', q', η', m', hρ₁₀, hρ₁r, H⟩ :=
    F.exists_stretchPair ((hh.comp B.knot_smooth).contDiff) hreg₁ hlam hAB hA hB hC hC0 hhigh
      hA₃ hB₃ hρ he₂ hr
  have hρ₁ := H.pos
  have hρ₁ρ := H.le
  have hrJ := F.le
  obtain ⟨hA₁, hA₁'⟩ := H.profile.start_mem
  obtain ⟨hB₁', hB₁⟩ := H.profile.finish_mem
  have hηρ := H.profile.η_le
  obtain ⟨hA₂, hA₂'⟩ := H.start_mem
  obtain ⟨hB₂', hB₂⟩ := H.finish_mem
  have hη'ρ := H.η_le
  set u₀ := (α : ℝ) * pA - 2 * ρ with hu₀
  set O := Ioo (p - η) (q + η) with hOd
  set O' := Ioo (p' - η') (q' + η') with hO'd
  have hin : ∀ {u : ℝ}, u ∈ Icc (A₃ - 2 * ρ₁) (B₃ + 2 * ρ₁) →
      lam * u + μ ∈ Icc (p₁ - r) (q₁ + r) := fun {u} hu => by
    have h1 := mul_le_mul_of_nonneg_left hu.1 hlam.le
    have h2 := mul_le_mul_of_nonneg_left hu.2 hlam.le
    have h3 := mul_le_mul_of_nonneg_right hlam1 (show 0 ≤ 2 * ρ₁ by linarith)
    rw [mul_sub] at h1
    rw [mul_add] at h2
    constructor <;> linarith
  have hhighγ : ∀ {u : ℝ}, u ∈ Icc (A₃ - 2 * ρ₁) (B₃ + 2 * ρ₁) → t₆ ≤ h (γ u) := fun {u} hu =>
    hedge u ▸ P.high _ (hin hu)
  have E : IsSlideEnds h γ lam δ t₀ ε CA CL CB κA κB (α * pA) (α * pB) (α * pA - 2 * ρ₁)
      (α * pB + 2 * ρ₁) a₂ b₂ :=
    ⟨fun u hu => F.ends.first_start u ⟨by linarith [hu.1], hu.2⟩,
      fun u hu => F.ends.second_start u ⟨hu.1, by linarith [hu.2]⟩, F.ends.first_finish,
      F.ends.second_finish, F.ends.mem, F.ends.lt⟩
  have hJ : Icc ((α : ℝ) * pA - 2 * ρ₁) (α * pB + 2 * ρ₁) ⊆
      Icc (α * pA - rJ) (α * pB + rJ) := Icc_subset_Icc (by linarith) (by linarith)
  have R : IsSlideRoom γ γ₁ a lam δ ε ε' e₁ μ CA CL CB C' u₀ (α * pA - 2 * ρ₁)
      (α * pB + 2 * ρ₁) a₂ b₂ (A₃ - 2 * ρ₁) (B₃ + 2 * ρ₁) :=
    { lower := by linarith
      order := by linarith
      upper := by linarith
      short := P.short
      apart := fun v hv u hu j hj => by
        rcases hu with hu | hu
        · exact P.apart v hv u (hJ hu) j hj
        · have h1 := P.low v hv
          rw [hj, show γ (u + j) = γ u by simpa using B.knot_period.int_mul j u] at h1
          exact h1.not_ge (hhighγ hu)
      edge := hedge
      agree := fun u hu => hu.elim (fun hu => P.agree u (hJ hu))
        fun hu => P.stay u (Or.inl (hhighγ hu))
      free := P.free
      clear_first := fun u hu => P.clear_first u (hJ hu)
      clear_second := fun u hu => P.clear_second u (hJ hu)
      clear_across := fun u hu => P.clear_across u (hJ hu)
      clear_cap := P.clear_cap
      clear_high := fun u hu => P.clear_high _ (hin hu) }
  obtain ⟨f₁, hf₁, hf₁O, hf₁O', hf₁out⟩ := exists_isotopic_slideMove B S.seam Cs E R H.profile
    H.curve ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ H.bound (by linarith) o hsm hper
    hinj himm
  have hOsub : O ⊆ Ioo u₀ (u₀ + 1) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hO'sub : O' ⊆ Ioo u₀ (u₀ + 1) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hdisj : ∀ {u : ℝ}, u ∈ O → u ∉ O' := fun {u} hu hu' => by linarith [hu.2, hu'.1]
  have hOJ : ∀ {u : ℝ}, u ∈ O → u ∈ Icc ((α : ℝ) * pA - 2 * ρ₁) (α * pB + 2 * ρ₁) :=
    fun {u} hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hO'J : ∀ {u : ℝ}, u ∈ O' → u ∈ Icc (A₃ - 2 * ρ₁) (B₃ + 2 * ρ₁) :=
    fun {u} hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hab : ∀ {σ : ℝ}, σ ∈ Ioo 0 e₂ → |σ| < e₂ ∧ σ ≤ ε ∧ σ ≤ ε' := fun {σ} hσ => by
    have h1 : |σ| < e₂ := by rw [abs_of_pos hσ.1]; exact hσ.2
    exact ⟨h1, (le_abs_self σ).trans (hsep σ h1).1.1, (le_abs_self σ).trans (hsep σ h1).1.2⟩
  have hkeep : ∀ u ∈ O, u ∉ Ioo p q → f₁ (γ₁ u) = γ₁ u := fun u hu hI => by
    rw [hf₁O u hu, R.agree u (Or.inl (hOJ hu)), ← hline u]
    have hs := H.profile.abs_height_le hu
    rcases le_or_gt u p with h' | h'
    · rw [H.profile.y_left u h', Cs.slideChain_neg_one hs, H.profile.outer u hI,
        E.first_start u ⟨(hOJ hu).1, by linarith⟩]
    · have h'' : q ≤ u := not_lt.1 fun h2 => hI ⟨h', h2⟩
      rw [H.profile.y_right u h'', Cs.slideChain_one hs, H.profile.outer u hI,
        E.second_start u ⟨by linarith, (hOJ hu).2⟩]
  have hkeep' : ∀ u ∈ O', u ∉ Ioo p' q' → f₁ (γ₁ u) = γ₁ u := fun u hu hI => by
    rw [hf₁O' u hu, H.curve.edge u hu hI, hedge, R.agree u (Or.inr (hO'J hu))]
  have hheight' : ∀ u ∈ O', h (f₁ (γ₁ u)) = t₁ - τ' u := fun u hu => by
    have h1 := H.curve.height hu
    rw [hf₁O' u hu]
    simp only [comp_apply] at h1
    linarith
  have hfinT : (range γ₁ ∩ h ⁻¹' {T}).Finite := finite_range_inter_level hh hsm hper fun u hu =>
    P.knot u (hu.symm ▸ ⟨by linarith, by linarith⟩)
  have hδ : 0 < T - t₀ := by linarith
  set φ : ℝ → ℝ := fun u => t₀ + τ u - T with hφd
  have hφs : ContDiff ℝ ∞ φ := (contDiff_const.add H.profile.τ_smooth).sub contDiff_const
  have hm : m ∈ Ioo p q := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.profile.order
    exact ⟨by linarith, by linarith⟩
  have hφne : ∀ u ∈ Icc p q, u ≠ m → deriv φ u ≠ 0 := fun u hu hum => by
    simp only [hφd, deriv_sub_const, deriv_const_add]
    rcases lt_or_gt_of_ne hum with h' | h'
    exacts [(H.profile.falls u ⟨hu.1, h'⟩).ne, (H.profile.rises u ⟨h', hu.2⟩).ne']
  have hφb : ∀ u ∈ O, |φ u| ≤ T - t₀ := fun u hu => by
    obtain ⟨h1, h2⟩ := hab (H.low u hu)
    simp only [hφd, abs_le]
    constructor <;> linarith [(H.low u hu).1]
  have hcT : c ≤ T - (T - t₀) := by linarith
  have hdT : T + (T - t₀) ≤ d := by linarith
  -- flattening the low stretch
  have hy0 : y m = 0 := H.profile.y_values.2.2.1
  have hG : IsFootFamily h γ₁ T {x | x + T - t₀ ∈ Ioo 0 e₂}
      (flattenFoot h Θ₁ T t₀ (slideChain a CA CL CB)) (y m) := by
    have hse : ∀ {σ : ℝ}, σ ∈ Ioo (-e₂) e₂ → |σ| ≤ ε := fun hσ => (hsep _ (abs_lt.2 hσ)).1.1
    rw [hy0]
    exact isFootFamily_flatten hh P.flow ⟨by linarith, by linarith⟩ (ε := e₂)
      ((Cs.contMDiffOn_slideChain B).mono (prod_mono le_rfl fun σ hσ =>
        abs_lt.1 ((abs_lt.2 hσ).trans_le (le_of_not_gt fun h' => by
          have h1 := hsep ((ε + e₂) / 2) (by rw [abs_of_pos (by linarith)]; linarith)
          linarith [le_abs_self ((ε + e₂) / 2), h1.1.1]))))
      (fun z hz σ hσ => Cs.height_slideChain (hse hσ) hz)
      (fun σ hσ _ => P.slideChain_ends B Cs F S.gap_lt.le (hse hσ))
      (fun z hz σ hσ _ => P.slideChain_notMem B Cs F S.gap_lt.le (hse hσ) hz)
      (fun z hz z' hz' σ hσ he => Cs.slideChain_sides B (hse hσ) (hsep σ (abs_lt.2 hσ)).2.1
        (hsep σ (abs_lt.2 hσ)).2.2.1 (P.slideChain_ends B Cs F S.gap_lt.le (hse hσ)).1
        (P.slideChain_ends B Cs F S.gap_lt.le (hse hσ)).2
        (fun z hz => P.slideChain_notMem B Cs F S.gap_lt.le (hse hσ) hz) hz hz' he)
      (by norm_num) (fun σ hσ => Cs.curveVelocity_slideChain_ne_zero B (hse hσ) (by norm_num)
        (by norm_num) (by norm_num)) isOpen_Ioo
      fun σ hσ s hs => by
        have h1 := mul_le_of_le_one_left hσ.1.le hs.2
        have h2 := mul_nonneg hs.1 hσ.1.le
        have h3 := (hab hσ).2.1
        exact ⟨⟨by linarith, by linarith [hσ.2]⟩, by linarith, by linarith⟩
  obtain ⟨g₁, hg₁, hg₁O, hg₁end, hg₁out⟩ := exists_isotopic_footFamily hsm hper hinj himm hh P.flow
    hδ hcT hdT hfinT f₁ H.profile.y_smooth hφs (u₀ := u₀) H.profile.pos hm hOsub H.profile.y_left
    H.profile.y_right H.profile.y_mono (H.profile.y_deriv m hm) hφne hG
    (fun u hu => ⟨by simpa [hφd] using H.low u hu, hφb u hu, by
      rw [hf₁O u hu, flattenFoot_zero P.flow
        (Cs.height_slideChain (H.profile.abs_height_le hu) (H.profile.y_mem u))]⟩)
    hkeep fun s hs hsO => by
      by_cases hs' : s ∈ O'
      · refine Or.inr fun u hu he => ?_
        rw [hheight' s hs'] at he
        simp only [hφd] at he
        have h1 := (hab (H.low u (H.profile.Icc_subset hu))).2.1
        have h2 := (hab (H.high s hs')).2.2
        linarith
      · exact Or.inl (hf₁out s hs hsO hs')
  -- the foot of the low stretch
  set f₂ := f₁.trans g₁
  have hf₂ : Homeomorph.IsotopicThrough ⊤ f₂.toHomeomorph 1 := by
    have := hg₁.mul hf₁
    rwa [mul_one] at this
  obtain ⟨g₂, hg₂, hg₂O, hg₂end, hg₂out⟩ := exists_isotopic_footFamily hsm hper hinj himm hh P.flow
    hδ hcT hdT hfinT f₂ H.profile.y_smooth hφs (u₀ := u₀) H.profile.pos hm hOsub H.profile.y_left
    H.profile.y_right H.profile.y_mono (H.profile.y_deriv m hm) hφne (J := univ)
    (F := fun s z _ => W s z) (hy0.symm ▸ hW)
    (fun u hu => ⟨mem_univ _, hφb u hu, by
      show g₁ (f₁ (γ₁ u)) = _
      rw [hg₁O u hu, flattenFoot_one, hW0, levelProj, Cs.height_slideChain (τ := 0)
        (by simpa using hε.le) (H.profile.y_mem u), add_zero]⟩)
    (fun u hu hI => hg₁end u hu hI) fun s hs hsO => by
      show g₁ (f₁ (γ₁ s)) = _ ∨ ∀ u ∈ Icc p q, h (g₁ (f₁ (γ₁ s))) ≠ _
      rw [hg₁out s hs hsO]
      by_cases hs' : s ∈ O'
      · refine Or.inr fun u hu he => ?_
        rw [hheight' s hs'] at he
        simp only [hφd] at he
        have h1 := (hab (H.low u (H.profile.Icc_subset hu))).2.1
        have h2 := (hab (H.high s hs')).2.2
        linarith
      · exact Or.inl (hf₁out s hs hsO hs')
  -- flattening the high stretch
  set f₃ := f₂.trans g₂
  have hf₃ : Homeomorph.IsotopicThrough ⊤ f₃.toHomeomorph 1 := by
    have := hg₂.mul hf₂
    rwa [mul_one] at this
  have hf₃O' : ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f₃ (γ₁ u) = f₁ (γ₁ u) := fun u hu hu' => by
    show g₂ (g₁ (f₁ (γ₁ u))) = _
    exact (hg₂out u hu hu').trans (hg₁out u hu hu')
  have hlow : ∀ u ∈ O, h (f₃ (γ₁ u)) = t₀ + τ u ∧ f₃ (γ₁ u) = Θ₁ (φ u) (W 1 (y u)) := fun u hu => by
    have h1 := hg₂O u hu
    refine ⟨?_, h1⟩
    show h (g₂ (f₂ (γ₁ u))) = _
    have hl := hW.level 1 (by norm_num) (y u) (H.profile.y_mem u) 0 trivial
    have h2 := abs_le.1 (hφb u hu)
    rw [h1, P.flow.height _ _ ⟨by rw [hl]; linarith, by rw [hl]; linarith⟩
      ⟨by rw [hl]; linarith, by rw [hl]; linarith⟩, hl]
    simp only [hφd]
    ring
  set ψ : ℝ → ℝ := fun u => t₁ + -τ' u - T with hψd
  have hψs : ContDiff ℝ ∞ ψ := (contDiff_const.add H.curve.τ_smooth.neg).sub contDiff_const
  have hy'm : y' m' ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(H.curve.y_left p' le_rfl).ge.trans_lt (H.curve.y_mono (left_mem_Icc.2 H.curve.lt.le)
      (Ioo_subset_Icc_self H.min_mem) H.min_mem.1),
      (H.curve.y_mono (Ioo_subset_Icc_self H.min_mem) (right_mem_Icc.2 H.curve.lt.le)
        H.min_mem.2).trans_le (H.curve.y_right q' le_rfl).le⟩
  have hψb : ∀ u ∈ O', |ψ u| ≤ T - t₀ := fun u hu => by
    obtain ⟨-, -, h2⟩ := hab (H.high u hu)
    simp only [hψd, abs_le]
    constructor <;> linarith [(H.high u hu).1]
  set G' : ℝ × ℝ → M := fun z => a (C' (z.1, -z.2)) with hG'd
  have hG' : IsFootFamily h γ₁ T {x | x + T - t₁ ∈ Ioo (-e₂) 0} (flattenFoot h Θ₁ T t₁ G')
      (y' m') := by
    have hse : ∀ {σ : ℝ}, σ ∈ Ioo (-e₂) e₂ → |(-σ)| < e₂ ∧ |(-σ)| ≤ ε' := fun hσ => by
      have h1 : |(-_)| < e₂ := (abs_neg _).trans_lt (abs_lt.2 hσ)
      exact ⟨h1, (hsep _ h1).1.2⟩
    have he : |e₁| = 1 := by rcases hhigh.edge_eq with rfl | rfl <;> simp
    have hfst : ∀ {x σ : ℝ}, x = -1 ∨ x = 1 → |σ| ≤ ε' →
        a (C' (x, σ)) ∈ range γ ∧ a (C' (x, σ)) ∈ range γ₁ := fun {x σ} hx hσ => by
      obtain ⟨h1, h2⟩ := F.high_outer σ hσ x hx
      have hγm : a (C' (x, σ)) ∈ range γ := B.mem_range_of_abs_eq_one (by rw [h1, he])
      refine ⟨hγm, (P.same _ ?_).2 hγm⟩
      rw [← Prod.mk.eta (p := C' (x, σ)), h1]
      exact P.high _ h2
    have hoff : ∀ {z σ : ℝ}, z ∈ Ioo (-1 : ℝ) 1 → |σ| ≤ ε' →
        a (C' (z, σ)) ∉ range γ ∧ a (C' (z, σ)) ∉ range γ₁ := fun {z σ} hz hσ =>
      ⟨B.interior_off _ (hC.inside z hz σ), P.clear_high p₁ ⟨by linarith,
        by linarith [hhigh.lt]⟩ z (Ioo_subset_Icc_self hz) σ hσ _ (right_mem_segment ℝ _ _)
        (hC.inside z hz σ)⟩
    have hGs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G' := B.smooth.comp
      (hC.smooth.comp (contDiff_fst.prodMk contDiff_snd.neg)).contMDiff
    refine isFootFamily_flatten hh P.flow ⟨by linarith, by linarith⟩ (ε := e₂) hGs.contMDiffOn
      (fun z hz σ hσ => ?_) (fun σ hσ _ => ⟨(hfst (Or.inl rfl) (hse hσ).2).2,
        (hfst (Or.inr rfl) (hse hσ).2).2⟩) (fun z hz σ hσ _ => (hoff hz (hse hσ).2).2)
      (fun z hz z' hz' σ hσ hee => ?_) hy'm (fun σ hσ => ?_) isOpen_Ioo fun σ hσ s hs => ?_
    · have h1 := hC.height z hz (-σ) (hse hσ).2
      simp only [comp_apply, hG'd] at h1 ⊢
      linarith
    · simp only [hG'd] at hee
      rcases hz.1.eq_or_lt with h1 | h1 <;> rcases hz'.2.eq_or_lt with h2 | h2
      · subst h2
        rw [← h1] at hee
        exact absurd hee (hsep _ (hse hσ).1).2.2.2
      · rw [← h1] at hee
        exact absurd (hee ▸ (hfst (Or.inl rfl) (hse hσ).2).1)
          (hoff ⟨hy'm.1.trans_le hz'.1, h2⟩ (hse hσ).2).1
      · rw [h2] at hee
        exact absurd (hee.symm ▸ (hfst (Or.inr rfl) (hse hσ).2).1)
          (hoff ⟨h1, hz.2.trans_lt hy'm.2⟩ (hse hσ).2).1
      · have hz₁ : z ∈ Ioo (-1 : ℝ) 1 := ⟨h1, hz.2.trans_lt hy'm.2⟩
        have hz₂ : z' ∈ Ioo (-1 : ℝ) 1 := ⟨hy'm.1.trans_le hz'.1, h2⟩
        obtain ⟨j, hj⟩ := B.interior_injective _ _ (hC.inside z' hz₂ (-σ))
          (hC.inside z hz₁ (-σ)) hee.symm
        exact (hC.injOn _ (Ioo_subset_Icc_self hz₁) _ (Ioo_subset_Icc_self hz₂) _ _ (hse hσ).2
          (hse hσ).2 j hj).1
    · have hk : HasDerivAt (fun z => C' (z, -σ)) (fderiv ℝ C' (y' m', -σ) (1, 0)) (y' m') :=
        (hC.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (y' m')
          ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
      simp only [hG'd]
      rw [curveVelocity_comp (Φ := a) (k := fun z => C' (z, -σ))
        (B.smooth.mdifferentiableAt (by simp)) hk]
      intro h0
      have hv : fderiv ℝ C' (y' m', -σ) (1, 0) = 0 :=
        B.immersed _ (hC.abs_fst_le (Ioo_subset_Icc_self hy'm) _) (h0.trans
          (_root_.map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a (C' (y' m', -σ)))).symm)
      exact one_ne_zero (congrArg Prod.fst
        (hC.immersed _ (Ioo_subset_Icc_self hy'm) _ (hse hσ).2 (hv.trans (map_zero _).symm)))
    · have h1 := mul_le_of_le_one_left (neg_nonneg.2 hσ.2.le) hs.2
      have h2 := mul_nonneg hs.1 (neg_nonneg.2 hσ.2.le)
      have h3 := (hab (show -σ ∈ Ioo 0 e₂ from ⟨by linarith [hσ.2], by linarith [hσ.1]⟩)).2.2
      exact ⟨⟨by linarith [hσ.1], by linarith⟩, by linarith, by linarith⟩
  obtain ⟨g₃, hg₃, hg₃O, hg₃end, hg₃out⟩ := exists_isotopic_footFamily hsm hper hinj himm hh P.flow
    hδ hcT hdT hfinT f₃ H.curve.y_smooth hψs (u₀ := u₀) H.curve.pos H.min_mem hO'sub
    H.curve.y_left H.curve.y_right H.curve.y_mono (H.curve.y_deriv m' H.min_mem)
    (fun u hu hum => by
      simp only [hψd, deriv_sub_const, deriv_const_add, deriv.fun_neg, ne_eq, neg_eq_zero]
      rcases lt_or_gt_of_ne hum with h' | h'
      exacts [(H.falls u ⟨hu.1, h'⟩).ne, (H.rises u ⟨h', hu.2⟩).ne'])
    hG'
    (fun u hu => by
      have hh' : h (G' (y' u, -τ' u)) = t₁ + -τ' u := by
        have := H.curve.height hu
        simp only [hG'd, neg_neg, comp_apply] at this ⊢
        linarith
      refine ⟨?_, hψb u hu, ?_⟩
      · simp only [mem_ofPred_eq, hψd]
        constructor <;> linarith [(H.high u hu).1, (H.high u hu).2]
      · rw [hf₃O' u (Ioo_subset_Ico_self (hO'sub hu)) fun h' => hdisj h' hu, hf₁O' u hu,
          flattenFoot_zero P.flow hh']
        simp [hG'd])
    (fun u hu hI => by
      rw [hf₃O' u (Ioo_subset_Ico_self (hO'sub hu)) fun h' => hdisj h' hu]
      exact hkeep' u hu hI)
    fun s hs hsO' => by
      by_cases hs' : s ∈ O
      · refine Or.inr fun u hu he => ?_
        rw [(hlow s hs').1] at he
        simp only [hψd] at he
        have h1 := (hab (H.low s hs')).2.1
        have h2 := (hab (H.high u (Icc_subset_Ioo (by linarith [H.curve.pos])
          (by linarith [H.curve.pos]) hu))).2.2
        linarith
      · exact Or.inl ((hf₃O' s hs hs').trans (hf₁out s hs hs' hsO'))
  refine ⟨f₃.trans g₃, y, τ, y', τ', p, q, η, m, p', q', η', m', ?_, ?_, ?_, fun s hs hs₁ hs₂ => ?_⟩
  · have := hg₃.mul hf₃
    rwa [mul_one] at this
  · refine ⟨H.profile.y_smooth, H.profile.τ_smooth, ⟨by linarith, hA₁'⟩, ⟨hB₁', by linarith⟩,
      H.profile.pos, by linarith, hm, H.profile.y_mono, H.profile.y_left, H.profile.y_right,
      H.profile.y_deriv, fun u hu => ?_, fun u hu => (H.profile.bound u hu).trans (by linarith),
      H.profile.falls, H.profile.rises⟩
    have hfix : g₃ (f₃ (γ₁ u)) = f₃ (γ₁ u) :=
      hg₃out u (Ioo_subset_Ico_self (hOsub hu)) (hdisj hu)
    obtain ⟨h1, h2⟩ := hlow u hu
    refine ⟨⟨by linarith [(H.low u hu).1], by linarith [(hab (H.low u hu)).2.1]⟩, ?_, ?_⟩
    · show h (g₃ (f₃ (γ₁ u))) = _
      rw [hfix, h1]
    · show g₃ (f₃ (γ₁ u)) = _
      rw [hfix, h2]
  · refine ⟨H.curve.y_smooth, H.curve.τ_smooth, ⟨by linarith, hA₂'⟩, ⟨hB₂', by linarith⟩,
      H.curve.pos, by linarith, H.min_mem, H.curve.y_mono, H.curve.y_left, H.curve.y_right,
      H.curve.y_deriv, fun u hu => ?_, fun u hu => (H.bound u hu).trans (by linarith), H.falls,
      H.rises⟩
    have h1 := hg₃O u hu
    have h2 := (hab (H.high u hu)).2.2
    simp only [flattenFoot_one, hG'd, neg_zero, hC0] at h1
    have hl : h (levelProj h Θ₁ T (a (wh (y' u)))) = T := by
      refine P.flow.height_levelProj ⟨by linarith, by linarith⟩ ?_
      have := hhigh.arc.level _ (H.curve.y_mem u)
      simp only [comp_apply, neg_inj] at this
      rw [this]
      exact ⟨by linarith, hd⟩
    refine ⟨⟨by linarith, by linarith [(H.high u hu).1]⟩, ?_, ?_⟩
    · show h (g₃ (f₃ (γ₁ u))) = _
      have h3 := abs_le.1 (hψb u hu)
      rw [h1, P.flow.height _ _ ⟨by rw [hl]; linarith, by rw [hl]; linarith⟩
        ⟨by rw [hl]; linarith, by rw [hl]; linarith⟩, hl]
      simp only [hψd]
      ring
    · show g₃ (f₃ (γ₁ u)) = _
      rw [h1]
      simp only [hψd, ← sub_eq_add_neg]
  · show g₃ (f₃ (γ₁ s)) = γ₁ s
    by_cases hs' : s ∈ O'
    · exact hg₃end s hs' hs₂
    rw [hg₃out s hs hs']
    by_cases hs'' : s ∈ O
    · exact hg₂end s hs'' hs₁
    · exact (hf₃O' s hs hs'').trans (hf₁out s hs hs'' hs')

end Manifold3.SeifertIsotopy.Thin

end
