/-
Two straight top ends of a moving link fill a moving chart ball as standard strands.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Family
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Model
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Pair

/-!
# Chart balls along a family of links with straight ends

Let a link move over the unit interval so that the two highest ends at a puncture stay straight in
a chart, with the polar coordinates `A`, `θ` of their velocities.  Then for every small enough
common inverse speed the two ends are the standard strands of the chart balls with the angles `θ`
and any given heights, and these form a smooth family of strand pairs.

## Main definitions and statements

* `Skein.RogerYang.Quantum.IsTopPair`: the moving link with its two straight ends.
* `Skein.RogerYang.Quantum.IsPairHeights`: heights fitting the two ends.
* `Skein.RogerYang.Quantum.pairBall`, `IsTopPair.exists_isStrandFamily`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {v : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {σ r δ : ℝ} {n m : ℕ}
  {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ} {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ} {j₁ j₂ : Fin m}
  {e₁ e₂ : Bool} {θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}

/-- Over `[0, 1]` the links move smoothly, and two of their ends stay straight in the chart, of
length `δ`, the higher one with the velocity `-(A₁ / r) d θ₁` and the lower one with
`(A₂ / r) d θ₂`, for the direction `d = turnDir σ r`. -/
structure IsTopPair (V : Set Sbar) (χ : OpenPartialHomeomorph Sbar ℂ) (σ r δ : ℝ)
    (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m)
    (e₁ e₂ : Bool) (θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂ : ℝ → ℝ) : Prop where
  deformation : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a
  isLinkParam : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (c u) (a u)
  ne : j₁ ≠ j₂ ∨ e₁ ≠ e₂
  contDiff_upper : ContDiff ℝ ∞ θ₁ ∧ ContDiff ℝ ∞ A₁
  contDiff_lower : ContDiff ℝ ∞ θ₂ ∧ ContDiff ℝ ∞ A₂
  speed_pos : ∀ u, 0 < A₁ u ∧ 0 < A₂ u
  upper : ∀ u ∈ Icc (0 : ℝ) 1, IsStraightEnd χ (a u j₁ ∘ endFlip e₁) δ
    (((-(A₁ u / r)) : ℝ) * turnDir σ r (θ₁ u)) (m₁ u) (w₁ u)
  lower : ∀ u ∈ Icc (0 : ℝ) 1, IsStraightEnd χ (a u j₂ ∘ endFlip e₂) δ
    ((A₂ u / r : ℝ) * turnDir σ r (θ₂ u)) (m₂ u) (w₂ u)

/-- Changes of height carrying the standard intervals onto those of the two ends, under whose
lowest value all other ends at the puncture lie. -/
structure IsPairHeights (v : Sbar) (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m)
    (e₁ e₂ : Bool) (m₁ w₁ m₂ w₂ : ℝ → ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 q.2
  deriv_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, 0 < deriv (H u) z
  upper_eq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, H u (1 + s / 4) = m₁ u + w₁ u * s
  lower_eq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, H u (-1 + s / 4) = m₂ u + w₂ u * s
  below : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ p ∈ bandRect, (a u k p).1 = v →
    (k = j₁ ∧ (endFlip e₁ p).1 = 0) ∨ (k = j₂ ∧ (endFlip e₂ p).1 = 0) ∨
      (a u k p).2 < H u (-3)

/-- The chart ball of the two ends at the time `u`, for the inverse speed `γ`. -/
def pairBall (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (r : ℝ) (θ₁ A₁ θ₂ A₂ : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (γ u : ℝ) : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ :=
  chartBall φ₀ (blend (γ * A₂ u / r) (γ * A₁ u / r)) (blend (θ₂ u) (θ₁ u)) (H u)

theorem norm_turnDir (hσ : |σ| = 1) (hr : 0 < r) (θ : ℝ) : ‖turnDir σ r θ‖ = r := by
  have h2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [Complex.norm_def, show Complex.normSq (turnDir σ r θ) = r * r by
    simp only [Complex.normSq_mk, turnDir]
    linear_combination (r ^ 2 * Real.cos θ ^ 2) * h2 + r ^ 2 * Real.sin_sq_add_cos_sq θ]
  exact Real.sqrt_mul_self hr.le

/-- The division by a positive constant is a change of variable with two equal slopes. -/
theorem isWindowScale_div {γ : ℝ} (hγ : 0 < γ) : IsWindowScale γ γ fun x => x / γ :=
  ⟨hγ, hγ, ⟨contDiff_id.div_const γ,
    fun x => by
      rw [show deriv (fun x => x / γ) x = 1 / γ from ((hasDerivAt_id x).div_const γ).deriv]
      positivity,
    fun y => ⟨y * γ, mul_div_cancel_right₀ y hγ.ne'⟩⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The points of a family of links away from two germs of ends, over the unit interval. -/
def familyRest (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ)
    (j₁ j₂ : Fin m) (e₁ e₂ : Bool) (δ : ℝ) : Set (ℝ × Sbar × ℝ) :=
  (⋃ i, (fun q : ℝ × ℝ × ℝ => (q.1, c q.1 i q.2)) ''
      (Icc 0 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
    ⋃ k, (fun q : ℝ × ℝ × ℝ => (q.1, a q.1 k q.2)) ''
      (Icc 0 1 ×ˢ (bandRect ∩ {p | (k = j₁ → δ ≤ (endFlip e₁ p).1) ∧
        (k = j₂ → δ ≤ (endFlip e₂ p).1)}))

theorem isCompact_familyRest (hd : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a) :
    IsCompact (familyRest c a j₁ j₂ e₁ e₂ δ) := by
  refine (isCompact_iUnion fun i => ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    (continuous_fst.prodMk (hd.1 i).continuous))).union (isCompact_iUnion fun k => ?_)
  have hD : IsCompact (bandRect ∩ {p | (k = j₁ → δ ≤ (endFlip e₁ p).1) ∧
      (k = j₂ → δ ≤ (endFlip e₂ p).1)}) := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).inter_right ?_
    have h₁ : ∀ (P : Prop) (e : Bool), IsClosed {p : ℝ × ℝ | P → δ ≤ (endFlip e p).1} :=
      fun P e => by
        by_cases hP : P
        · simpa [hP] using isClosed_le continuous_const
            (continuous_fst.comp (contDiff_endFlip e).continuous)
        · simp [hP]
    exact (h₁ _ _).inter (h₁ _ _)
  exact (isCompact_Icc.prod hD).image_of_continuousOn (continuous_fst.continuousOn.prodMk
    (((hd.2 k).continuousOn).mono (prod_mono (subset_univ _) inter_subset_left)))

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- Near the axis, over the heights of the balls, a moving link has only its two germs. -/
theorem IsTopPair.exists_box_avoid
    (h : IsTopPair V χ σ r δ c a j₁ j₂ e₁ e₂ θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂)
    (hH : IsPairHeights v a j₁ j₂ e₁ e₂ m₁ w₁ m₂ w₂ H) (hχ : IsEndChart V χ v) (hv : v ∈ V) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ (z : ℂ) (y : ℝ), ‖z‖ < ε → y ∈ Icc (H u (-3)) (H u 3) →
      (χ.symm z, y) ∉ bandSet (c u) ∧ ∀ k, ∀ p ∈ bandRect, a u k p = (χ.symm z, y) →
        (k = j₁ ∧ (endFlip e₁ p).1 < δ) ∨ (k = j₂ ∧ (endFlip e₂ p).1 < δ) := by
  have hδ : 0 < δ := (h.upper 0 (left_mem_Icc.2 zero_le_one)).1.1
  have hne : ∀ z : ℝ, Continuous fun u => H u z := fun z =>
    hH.contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  set K := familyRest c a j₁ j₂ e₁ e₂ δ
  set S := (fun q : ℝ × ℝ => (q.1, (1 - q.2) * H q.1 (-3) + q.2 * H q.1 3)) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (continuous_fst.prodMk
    (((continuous_const.sub continuous_snd).mul ((hne _).comp continuous_fst)).add
      (continuous_snd.mul ((hne _).comp continuous_fst))))
  have hS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (H u (-3)) (H u 3), (u, y) ∈ S := fun u hu y hy => by
    have hlt : 0 < H u 3 - H u (-3) :=
      sub_pos.2 (strictMono_of_deriv_pos (hH.deriv_pos u hu) (by norm_num))
    refine ⟨(u, (y - H u (-3)) / (H u 3 - H u (-3))), ⟨hu, ⟨div_nonneg (sub_nonneg.2 hy.1) hlt.le,
      (div_le_one hlt).2 (by linarith [hy.2])⟩⟩, Prod.ext rfl ?_⟩
    field_simp
    ring
  have hO : IsOpen {q : ℂ × ℝ × ℝ | q.1 ∈ χ.target ∧ (q.2.1, χ.symm q.1, q.2.2) ∉ K} := by
    have hc : ContinuousOn (fun q : ℂ × ℝ × ℝ => (q.2.1, χ.symm q.1, q.2.2))
        (χ.target ×ˢ univ) :=
      (continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((χ.continuousOn_symm.comp continuous_fst.continuousOn fun q hq => hq.1).prodMk
          (continuous_snd.comp continuous_snd).continuousOn)
    have h' := hc.isOpen_inter_preimage (χ.open_target.prod isOpen_univ)
      (isCompact_familyRest (δ := δ) (j₁ := j₁) (j₂ := j₂) (e₁ := e₁) (e₂ := e₂)
        h.deformation).isClosed.isOpen_compl
    convert h' using 1
    ext q
    simp [K]
  have hsub : ({0} : Set ℂ) ×ˢ S ⊆
      {q : ℂ × ℝ × ℝ | q.1 ∈ χ.target ∧ (q.2.1, χ.symm q.1, q.2.2) ∉ K} := by
    rintro ⟨z, u, y⟩ ⟨hz, ⟨u', τ⟩, ⟨hu', hτ⟩, he⟩
    simp only [mem_singleton_iff, Prod.mk.injEq] at hz he
    obtain ⟨rfl, hy⟩ := he
    subst hz
    have h0 : (0 : ℂ) ∈ χ.target := hχ.map_self ▸ χ.map_source hχ.mem_source
    refine ⟨h0, ?_⟩
    change (u', χ.symm 0, y) ∉ K
    rw [← hχ.map_self, χ.left_inv hχ.mem_source]
    rintro (hx | hx) <;> obtain ⟨i, ⟨w, p⟩, ⟨hw, hp⟩, hpe⟩ := mem_iUnion.1 hx <;>
      simp only [Prod.mk.injEq] at hpe <;> obtain ⟨rfl, hpe⟩ := hpe
    · exact (h.isLinkParam w hw).2.1 _ ⟨i, p.1, p.2, abs_le.2 hp.2, rfl⟩
        (show (c w i p).1 ∈ V by rw [congrArg Prod.fst hpe]; exact hv)
    · rcases hH.below w hw i p hp.1 (congrArg Prod.fst hpe) with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | hlt
      · linarith [hp.2.1 rfl, h0]
      · linarith [hp.2.2 rfl, h0]
      · have hmono : H w (-3) ≤ H w 3 :=
          (strictMono_of_deriv_pos (hH.deriv_pos w hw)).monotone (by norm_num)
        have hge : H w (-3) ≤ y := by
          rw [← hy]
          nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hmono)]
        have : (a w i p).2 = y := congrArg Prod.snd hpe
        linarith
  obtain ⟨U₁, U₂, hU₁, -, h0U, hSU, hUO⟩ := generalized_tube_lemma isCompact_singleton hSc hO hsub
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU₁.mem_nhds (h0U rfl))
  refine ⟨ε, hε, fun u hu z y hz hy => ?_⟩
  have hmem := (hUO (mk_mem_prod (hball (mem_ball_zero_iff.2 hz)) (hSU (hS u hu y hy)))).2
  refine ⟨fun hb => hmem (Or.inl ?_), fun k p hp hpe => ?_⟩
  · obtain ⟨i, x, t, ht, hxt⟩ := hb
    refine mem_iUnion.2 ⟨i, (u, Int.fract x, t), ⟨hu, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
      abs_le.1 ht⟩, Prod.ext rfl ?_⟩
    change c u i (Int.fract x, t) = (χ.symm z, y)
    rw [← hxt, Int.fract, sub_eq_add_neg, ← Int.cast_neg]
    simpa using (Function.Periodic.int_mul (f := fun x => c u i (x, t)) (c := 1)
      (fun x => (h.isLinkParam u hu).1.2.1 i x t) (-⌊x⌋)) x
  · by_contra hcon
    rw [not_or, not_and, not_and, not_lt, not_lt] at hcon
    exact hmem (Or.inr (mem_iUnion.2 ⟨k, (u, p), ⟨hu, hp, hcon⟩, Prod.ext rfl hpe⟩))

/-- **The balls of a moving top pair.**  For every smooth small inverse speed the two ends are, in
some directions of the arcs, a smooth family of strand pairs in the chart balls, below which all
other ends lie. -/
theorem IsTopPair.exists_isStrandFamily
    (h : IsTopPair V χ σ r δ c a j₁ j₂ e₁ e₂ θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂)
    (hH : IsPairHeights v a j₁ j₂ e₁ e₂ m₁ w₁ m₂ w₂ H) (hb : IsBaseBall o χ σ r φ₀)
    (hχ : IsEndChart V χ v) (hv : v ∈ V) :
    ∃ γ₀ > 0, ∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → (∀ u, γ u ∈ Ioc 0 γ₀) →
      ∃ a' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ,
        IsStrandFamily o V v
          (fun u => pairBall φ₀ r θ₁ A₁ θ₂ A₂ H (γ u) (Real.smoothTransition u))
          (fun u => c (Real.smoothTransition u)) a' j₁ j₂ γ γ (fun u x => x / γ u) ∧
        (∀ u, bandSystemSet (c (Real.smoothTransition u)) (a' u) =
          bandSystemSet (c (Real.smoothTransition u)) (a (Real.smoothTransition u))) ∧
        (∀ u, IsAxisBall o V v
          (pairBall φ₀ r θ₁ A₁ θ₂ A₂ H (γ u) (Real.smoothTransition u))) ∧
        ∀ u, ∀ L : Link V,
          L.1 = bandSystemSet (c (Real.smoothTransition u)) (a (Real.smoothTransition u)) →
          IsTop v (pairBall φ₀ r θ₁ A₁ θ₂ A₂ H (γ u) (Real.smoothTransition u)) L := by
  classical
  obtain ⟨ε, hε, havoid⟩ := h.exists_box_avoid hH hχ hv
  obtain ⟨hδ, hδ1⟩ := (h.upper 0 (left_mem_Icc.2 zero_le_one)).1
  have hr := hb.radius_pos
  have hc₁ := h.contDiff_upper.2.continuous
  have hc₂ := h.contDiff_lower.2.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc₁.add hc₂).continuousOn (s := Icc (0 : ℝ) 1)
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, A₁ u < |M| + 1 ∧ A₂ u < |M| + 1 := fun u hu => by
    have := (le_abs_self _).trans (hM u hu)
    have := le_abs_self M
    rw [Pi.add_apply] at *
    constructor <;> linarith [(h.speed_pos u).1, (h.speed_pos u).2]
  set N := |M| + 1
  have hN : 0 < N := by positivity
  set γ₀ := min (1 / 7) (min (δ / 5) (min (3 * r / (8 * N)) (ε / (5 * N)))) with hγ₀
  refine ⟨γ₀, by positivity, fun γ hγ hγm => ?_⟩
  set τ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hτc : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hg : ∀ u, 0 < γ u ∧ γ u < 1 / 6 ∧ 5 * γ u ≤ δ ∧
      γ u * A₁ (τ u) / r ∈ Ioc 0 (3 / 8) ∧ γ u * A₂ (τ u) / r ∈ Ioc 0 (3 / 8) ∧
      5 * γ u * A₁ (τ u) < ε ∧ 5 * γ u * A₂ (τ u) < ε := fun u => by
    obtain ⟨h0, h1⟩ := hγm u
    have g1 : γ u ≤ 1 / 7 := h1.trans (min_le_left _ _)
    have g2 : γ u ≤ δ / 5 := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have g3 : γ u * (8 * N) ≤ 3 * r := (le_div_iff₀ (by positivity)).1
      (h1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have g4 : γ u * (5 * N) ≤ ε := (le_div_iff₀ (by positivity)).1
      (h1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    obtain ⟨p1, p2⟩ := h.speed_pos (τ u)
    obtain ⟨q1, q2⟩ := hA _ (hτ u)
    refine ⟨h0, by linarith, by linarith, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hr]; nlinarith
    · rw [div_le_iff₀ hr]; nlinarith
    · nlinarith
    · nlinarith
  have hdata : ∀ u, IsTurnData (blend (γ u * A₂ (τ u) / r) (γ u * A₁ (τ u) / r))
      (blend (θ₂ (τ u)) (θ₁ (τ u))) (H (τ u)) := fun u =>
    isTurnData_blend _ _ (hg u).2.2.2.2.1 (hg u).2.2.2.1
      (hH.contDiff.comp (contDiff_const.prodMk contDiff_id)) (hH.deriv_pos _ (hτ u))
  set φ := fun u => pairBall φ₀ r θ₁ A₁ θ₂ A₂ H (γ u) (τ u)
  set f : Fin m → Bool := fun k => if k = j₁ then !e₁ else if k = j₂ then e₂ else false
  set a' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ := fun u k => a (τ u) k ∘ endFlip (f k)
  have hf₂ : f j₂ = e₂ := by
    by_cases hj : j₂ = j₁
    · simp only [f, if_pos hj]
      exact (Bool.eq_not.2 (h.ne.resolve_left (not_not.2 hj.symm)).symm).symm
    · simp [f, hj]
  -- the strands in the coordinates of the ball
  have hupper : ∀ u, ∀ x ∈ Icc (-5 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      (a (τ u) j₁ ∘ endFlip e₁) (-(γ u * x), s) = φ u !₂[x, 0, 1 + s / 4] := by
    intro u x hx s hs
    obtain ⟨-, -, -, hE⟩ := h.upper _ (hτ u)
    have hp : ((-(γ u * x), s) : ℝ × ℝ) ∈ endRect δ :=
      ⟨⟨by nlinarith [(hg u).1, hx.2], by nlinarith [(hg u).1, (hg u).2.2.1, hx.1]⟩, hs⟩
    obtain ⟨-, he⟩ := hE _ hp
    obtain ⟨-, hseg⟩ := hb.chartBall_segment (hdata u) (x := x) (z := 1 + s / 4)
      (by nlinarith [hx.1, hx.2])
    rw [he, show φ u !₂[x, 0, 1 + s / 4] = _ from hseg,
      blend_of_ge _ _ (by linarith [hs.1]), blend_of_ge _ _ (by linarith [hs.1]),
      hH.upper_eq _ (hτ u) s hs]
    refine Prod.ext (congrArg χ.symm ?_) rfl
    simp only [straightFst]
    rw [Complex.real_smul]
    push_cast
    field_simp
  have hlower : ∀ u, ∀ x ∈ Icc (0 : ℝ) 5, ∀ s ∈ Icc (-1 : ℝ) 1,
      (a (τ u) j₂ ∘ endFlip e₂) (γ u * x, s) = φ u !₂[x, 0, -1 + s / 4] := by
    intro u x hx s hs
    obtain ⟨-, -, -, hE⟩ := h.lower _ (hτ u)
    have hp : ((γ u * x, s) : ℝ × ℝ) ∈ endRect δ :=
      ⟨⟨by nlinarith [(hg u).1, hx.1], by nlinarith [(hg u).1, (hg u).2.2.1, hx.2]⟩, hs⟩
    obtain ⟨-, he⟩ := hE _ hp
    obtain ⟨-, hseg⟩ := hb.chartBall_segment (hdata u) (x := x) (z := -1 + s / 4)
      (by nlinarith [hx.1, hx.2])
    rw [he, show φ u !₂[x, 0, -1 + s / 4] = _ from hseg,
      blend_of_le _ _ (by linarith [hs.2]), blend_of_le _ _ (by linarith [hs.2]),
      hH.lower_eq _ (hτ u) s hs]
    refine Prod.ext (congrArg χ.symm ?_) rfl
    simp only [straightFst]
    rw [Complex.real_smul]
    push_cast
    field_simp
  have hset : ∀ u, bandSystemSet (c (τ u)) (a' u) = bandSystemSet (c (τ u)) (a (τ u)) := fun u =>
    bandSystemSet_comp_endFlip _ _ f
  have hball := fun u => hb.isAxisBall_chartBall (hdata u) hχ hv
  have hinter : ∀ u, bandSystemSet (c (τ u)) (a' u) ∩ φ u '' standardBall =
      φ u '' (punctureStrands ∩ standardBall) := by
    intro u
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, q, hq, rfl⟩
      rw [hset] at hx
      obtain ⟨h0, h1⟩ := (hdata u).abs_apply_le q
      set T := axisTurn (blend (γ u * A₂ (τ u) / r) (γ u * A₁ (τ u) / r))
        (blend (θ₂ (τ u)) (θ₁ (τ u))) (H (τ u)) (axisSquash q) with hT
      set k := blend (γ u * A₂ (τ u) / r) (γ u * A₁ (τ u) / r) (q 2)
      obtain ⟨htgt, hqe⟩ := hb.apply_eq T h0 h1
      set Z : ℂ := ⟨r * σ * T 0, r * T 1⟩
      have hq18 : q 0 ^ 2 + q 1 ^ 2 ≤ 18 := by nlinarith [abs_le.1 (hq 0), abs_le.1 (hq 1)]
      have hk : 0 < k := (hdata u).scale_pos _
      have hZ : ‖Z‖ ≤ 5 * r * k := by
        have e : T 0 ^ 2 + T 1 ^ 2 = k ^ 2 * (q 0 ^ 2 + q 1 ^ 2) := by
          rw [hT, axisSquash_of_le (by linarith), sq_axisTurn]
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
        have h2 : σ ^ 2 = 1 := by rw [← sq_abs, hb.abs_sign, one_pow]
        calc r * σ * T 0 * (r * σ * T 0) + r * T 1 * (r * T 1)
            = r ^ 2 * (T 0 ^ 2 + T 1 ^ 2) := by linear_combination (r ^ 2 * T 0 ^ 2) * h2
          _ ≤ (5 * r * k) ^ 2 := by
            rw [e]
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg k)) (sub_nonneg.2 hq18)]
      have hrk : r * k < ε / 5 := by
        obtain ⟨-, -, -, hk₁, hk₂, hε₁, hε₂⟩ := hg u
        have hmax := (blend_mem_Icc (lo := 0) (hi := max (γ u * A₂ (τ u) / r) (γ u * A₁ (τ u) / r))
          ⟨hk₂.1.le, le_max_left _ _⟩ ⟨hk₁.1.le, le_max_right _ _⟩ (q 2)).2
        rcases le_max_iff.1 hmax with hm | hm <;> rw [le_div_iff₀ hr] at hm <;>
          linarith [mul_comm r k]
      have hval : φ u q = (χ.symm Z, H (τ u) (q 2)) := by
        refine hqe.trans (Prod.ext rfl ?_)
        simp [hT, axisTurn, axisSquash]
      have hmono := (strictMono_of_deriv_pos (hH.deriv_pos _ (hτ u)))
      obtain ⟨hK, hgerm⟩ := havoid _ (hτ u) Z (H (τ u) (q 2)) (by linarith)
        ⟨hmono.monotone (abs_le.1 (hq 2)).1, hmono.monotone (abs_le.1 (hq 2)).2⟩
      rw [show φ u q ∈ bandSystemSet (c (τ u)) (a (τ u)) ↔ _ by rw [hval]] at hx
      rcases hx with hx | hx
      · exact absurd hx hK
      obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hx
      refine mem_image_of_mem _ ⟨?_, hq⟩
      rcases hgerm j p hp hpe with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
      · set p' := endFlip e₁ p
        have hp' : p' ∈ bandRect := mapsTo_endFlip e₁ hp
        obtain ⟨-, -, -, hE⟩ := h.upper _ (hτ u)
        obtain ⟨htt, he⟩ := hE p' ⟨⟨hp'.1.1, ht.le⟩, hp'.2⟩
        rw [Function.comp_apply, endFlip_endFlip, hpe] at he
        obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
        have hz : q 2 = 1 + p'.2 / 4 :=
          hmono.injective ((he₂.trans (by simp [straightSnd])).trans
            (hH.upper_eq _ (hτ u) _ hp'.2).symm)
        have hk₁ : k = γ u * A₁ (τ u) / r := blend_of_ge _ _ (by linarith [hz, hp'.2.1])
        have hnorm : p'.1 * A₁ (τ u) ≤ 5 * γ u * A₁ (τ u) := by
          have e1 : ‖Z‖ = p'.1 * A₁ (τ u) := by
            rw [χ.symm.injOn htgt htt he₁, straightFst, norm_smul, norm_mul, Complex.norm_real,
              norm_turnDir hb.abs_sign hr, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hp'.1.1, abs_neg, abs_of_pos (div_pos (h.speed_pos _).1 hr)]
            field_simp
          rw [← e1]
          refine hZ.trans_eq ?_
          rw [hk₁]
          field_simp
        have hx5 : -(p'.1 / γ u) ∈ Icc (-5 : ℝ) 0 := by
          have := le_of_mul_le_mul_right hnorm (h.speed_pos (τ u)).1
          exact ⟨neg_le_neg ((div_le_iff₀ (hg u).1).2 this),
            neg_nonpos.2 (div_nonneg hp'.1.1 (hg u).1.le)⟩
        have hφq : φ u q = φ u !₂[-(p'.1 / γ u), 0, 1 + p'.2 / 4] := by
          rw [← hupper u _ hx5 _ hp'.2, hval, ← hpe]
          simp only [Function.comp_apply, mul_neg, neg_neg, mul_div_cancel₀ _ (hg u).1.ne']
          exact congrArg (a (τ u) j) (endFlip_endFlip e₁ p).symm
        have hqeq := (hball u).injective hφq
        refine Or.inl ⟨?_, ?_, ?_⟩
        · rw [hqeq]; simp
        · rw [hqeq]; simpa using div_nonneg hp'.1.1 (hg u).1.le
        · rw [hz, abs_le]
          constructor <;> linarith [hp'.2.1, hp'.2.2]
      · set p' := endFlip e₂ p
        have hp' : p' ∈ bandRect := mapsTo_endFlip e₂ hp
        obtain ⟨-, -, -, hE⟩ := h.lower _ (hτ u)
        obtain ⟨htt, he⟩ := hE p' ⟨⟨hp'.1.1, ht.le⟩, hp'.2⟩
        rw [Function.comp_apply, endFlip_endFlip, hpe] at he
        obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
        have hz : q 2 = -1 + p'.2 / 4 :=
          hmono.injective ((he₂.trans (by simp [straightSnd])).trans
            (hH.lower_eq _ (hτ u) _ hp'.2).symm)
        have hk₂ : k = γ u * A₂ (τ u) / r := blend_of_le _ _ (by linarith [hz, hp'.2.2])
        have hnorm : p'.1 * A₂ (τ u) ≤ 5 * γ u * A₂ (τ u) := by
          have e1 : ‖Z‖ = p'.1 * A₂ (τ u) := by
            rw [χ.symm.injOn htgt htt he₁, straightFst, norm_smul, norm_mul, Complex.norm_real,
              norm_turnDir hb.abs_sign hr, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hp'.1.1, abs_of_pos (div_pos (h.speed_pos _).2 hr)]
            field_simp
          rw [← e1]
          refine hZ.trans_eq ?_
          rw [hk₂]
          field_simp
        have hx5 : p'.1 / γ u ∈ Icc (0 : ℝ) 5 := by
          have := le_of_mul_le_mul_right hnorm (h.speed_pos (τ u)).2
          exact ⟨div_nonneg hp'.1.1 (hg u).1.le, (div_le_iff₀ (hg u).1).2 this⟩
        have hφq : φ u q = φ u !₂[p'.1 / γ u, 0, -1 + p'.2 / 4] := by
          rw [← hlower u _ hx5 _ hp'.2, hval, ← hpe]
          simp only [Function.comp_apply, mul_div_cancel₀ _ (hg u).1.ne']
          exact congrArg (a (τ u) j) (endFlip_endFlip e₂ p).symm
        have hqeq := (hball u).injective hφq
        refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [hqeq]; simp
        · rw [hqeq]; simpa using hx5.1
        · rw [hz, abs_le]
          constructor <;> linarith [hp'.2.1, hp'.2.2]
    · rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem _ hqb⟩
      rw [hset]
      refine Or.inr ?_
      have h0 := abs_le.1 (hqb 0)
      rcases hq with ⟨hy, hx, hz⟩ | ⟨hy, hx, hz⟩
      · have hs : 4 * (q 2 - 1) ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [abs_le.1 hz]
        refine mem_iUnion.2 ⟨j₁, endFlip e₁ (-(γ u * q 0), 4 * (q 2 - 1)),
          mapsTo_endFlip e₁ ⟨⟨by nlinarith [(hg u).1], by nlinarith [(hg u).1, (hg u).2.1]⟩, hs⟩, ?_⟩
        rw [← Function.comp_apply (f := a (τ u) j₁), hupper u _ ⟨by linarith, hx⟩ _ hs]
        congr 1
        ext i
        fin_cases i <;> simp [hy]
      · have hs : 4 * (q 2 + 1) ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [abs_le.1 hz]
        refine mem_iUnion.2 ⟨j₂, endFlip e₂ (γ u * q 0, 4 * (q 2 + 1)),
          mapsTo_endFlip e₂ ⟨⟨by nlinarith [(hg u).1], by nlinarith [(hg u).1, (hg u).2.1]⟩, hs⟩, ?_⟩
        rw [← Function.comp_apply (f := a (τ u) j₂), hlower u _ ⟨hx, by linarith⟩ _ hs]
        congr 1
        ext i
        fin_cases i <;> simp [hy]
  refine ⟨a', ⟨⟨fun i => ?_, fun k => ?_⟩, ?_, hγ.continuous, hγ.continuous,
    contDiff_snd.div (hγ.comp contDiff_fst) fun q => (hg q.1).1.ne',
    fun u => ⟨(h.isLinkParam _ (hτ u)).comp_endFlip f, (hball u).isOrientedBall,
      fun p _ => (hball u).mem_iff p, ?_, hinter u, ⟨(hg u).1, (hg u).2.1⟩, ⟨(hg u).1, (hg u).2.1⟩,
      fun x hx s hs => ?_, fun x hx s hs => ?_⟩,
    fun u => isWindowScale_div (hg u).1⟩, hset, hball, fun u L hL y hy => ?_⟩
  · exact (h.deformation.1 i).comp ((hτc.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  · have hcd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (τ q.1, endFlip (f k) q.2) :=
      (hτc.comp contDiff_fst).prodMk ((contDiff_endFlip _).comp contDiff_snd)
    exact (h.deformation.2 k).comp hcd.contMDiff.contMDiffOn
      fun q hq => ⟨trivial, mapsTo_endFlip _ hq.2⟩
  · have hS : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (4 * q.2 - 2) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have hbl : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        ContDiff ℝ ∞ fun q : ℝ × ℝ => blend (f q.1) (g q.1) q.2 := fun {f g} hf hg => by
      unfold blend
      exact (hf.comp contDiff_fst).add (((hg.comp contDiff_fst).sub (hf.comp contDiff_fst)).mul hS)
    exact hb.contMDiff_chartBall_family
      (K := fun u => blend (γ u * A₂ (τ u) / r) (γ u * A₁ (τ u) / r))
      (Θ := fun u => blend (θ₂ (τ u)) (θ₁ (τ u))) (Η := fun u => H (τ u))
      (hbl ((hγ.mul (h.contDiff_lower.2.comp hτc)).div_const r)
        ((hγ.mul (h.contDiff_upper.2.comp hτc)).div_const r))
      (hbl (h.contDiff_lower.1.comp hτc) (h.contDiff_upper.1.comp hτc))
      (hH.contDiff.comp ((hτc.comp contDiff_fst).prodMk contDiff_snd))
  · have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp
    rw [h0]
    exact (hball u).fst_axis 0
  · rw [← hupper u x ⟨by linarith [hx.1], hx.2⟩ s hs]
    simp only [a', f, Function.comp_apply, ↓reduceIte]
    cases e₁ <;> simp [endFlip]
  · rw [← hlower u x ⟨hx.1, by linarith [hx.2]⟩ s hs]
    simp only [a', hf₂, Function.comp_apply]
  · have hmono := (strictMono_of_deriv_pos (hH.deriv_pos _ (hτ u)))
    rw [show (pairBall φ₀ r θ₁ A₁ θ₂ A₂ H (γ u) (τ u) !₂[0, 0, 3]).2 = H (τ u) 3 by
      rw [pairBall, hb.snd_chartBall (hdata u)]; simp]
    rw [hL] at hy
    rcases hy with hy | hy
    · exact absurd hv ((h.isLinkParam _ (hτ u)).2.1 _ hy)
    obtain ⟨k, p, hp, hpe⟩ := mem_iUnion.1 hy
    have hy' : (a (τ u) k p).2 = y := congrArg Prod.snd hpe
    have hend : ∀ (e : Bool) (mm ww : ℝ → ℝ) (ζ : ℂ), 0 ≤ ww (τ u) →
        IsStraightEnd χ (a (τ u) k ∘ endFlip e) δ ζ (mm (τ u)) (ww (τ u)) →
        (endFlip e p).1 = 0 → y ≤ mm (τ u) + ww (τ u) := by
      intro e mm ww ζ hw0 hS h0
      obtain ⟨-, he⟩ := hS.2.2.2 (endFlip e p) ⟨⟨h0.ge, h0.le.trans hδ.le⟩, (mapsTo_endFlip e hp).2⟩
      rw [Function.comp_apply, endFlip_endFlip, hpe] at he
      have he2 : y = mm (τ u) + ww (τ u) * (endFlip e p).2 :=
        (congrArg Prod.snd he).trans (by simp [straightSnd])
      have := mul_le_mul_of_nonneg_left (mapsTo_endFlip e hp).2.2 hw0
      linarith
    have htop₁ : m₁ (τ u) + w₁ (τ u) ≤ H (τ u) 3 := by
      have := hH.upper_eq _ (hτ u) 1 ⟨by norm_num, le_rfl⟩
      rw [mul_one] at this
      rw [← this]
      exact hmono.monotone (by norm_num)
    have htop₂ : m₂ (τ u) + w₂ (τ u) ≤ H (τ u) 3 := by
      have := hH.lower_eq _ (hτ u) 1 ⟨by norm_num, le_rfl⟩
      rw [mul_one] at this
      rw [← this]
      exact hmono.monotone (by norm_num)
    rcases hH.below _ (hτ u) k p hp (congrArg Prod.fst hpe) with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | hlt
    · exact (hend e₁ m₁ w₁ _ (h.upper _ (hτ u)).2.2.1.le (h.upper _ (hτ u)) h0).trans htop₁
    · exact (hend e₂ m₂ w₂ _ (h.lower _ (hτ u)).2.2.1.le (h.lower _ (hτ u)) h0).trans htop₂
    · linarith [hmono.monotone (show (-3 : ℝ) ≤ 3 by norm_num)]

end Skein.RogerYang.Quantum
