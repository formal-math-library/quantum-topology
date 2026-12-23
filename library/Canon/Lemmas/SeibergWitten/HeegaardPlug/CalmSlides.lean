/-
The sets near which a slide does not change a still field contain the zeros and the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines

/-!
# Slides and calm points

A slide moves the lines of a still field in the neck of one handle. It moves neither the other calm
points nor the zeros of the field with their flat coordinates nor the short orbit. So all of them
lie in each set that contains the moved calm points.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.subset_of_image_calm_subset`
-/

open Complex Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- **The zeros of solutions on moved lines** lie in each set that contains the moved calm points,
and so do the flat coordinates at the zeros of the field and the tube about the short orbit. -/
theorem AlignedField.IsSlide.subset_of_image_calm_subset (hK : N.IsSlide j E Θ K) (hμ : 0 < μ)
    (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {k : ℕ} {δ₁ η₁ : ℝ}
    {R : N.SolvableSurface (K 0).isFrame u G G k k 0 δ₁ η₁} {x : SymmetricProductSpace S g}
    {x' : Fin g ⊕ Fin g → ℝ} {s₁ s₂ : ℝ}
    (hR : R.surface = {p | p.2 ∈ (fun y => Θ s₂ ((Θ s₁).symm y)) '' N.stillLines x x'})
    (hc : ∃ l, 1 / 4 ≤ l ∧ l + 1 / 8 ≤ H.core ∧ ∀ j, IsRayChart (R.still.chart j) (N.handle j)
      H.speed (zeroSign j) μ l (1 / 8)) {O : Set M}
    (hO : (fun y => Θ s₂ ((Θ s₁).symm y)) '' N.calm x x' j ⊆ O) :
    (∀ y, (0, y) ∈ R.zeros → y ∈ O) ∧
      (∀ i, (R.still.chart i).toFun '' (R.still.chart i).region ⊆ O) ∧
        F.short.image F.short.radius ⊆ O := by
  obtain ⟨l, hl, hlH, hc⟩ := hc
  have hBd : H.radius d + 1 ≤ B := by linarith [H.strictMono_radius (lt_add_one d)]
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius.monotone hd]
  have hpart : E.part H ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hK.isFlat.part_subset hBd
  -- calm points that do not move
  have h1 {y : M} (hy : y ∈ N.calm x x' j) (hy' : y ∉ N.handle j '' E.part H) : y ∈ O := by
    have h2 := (hK.eq_of_notMem y hy').1
    refine hO ⟨y, hy, ?_⟩
    have h3 : (Θ s₁).symm y = y :=
      (Θ s₁).injective (((Θ s₁).apply_symm_apply y).trans (h2 s₁).symm)
    exact (congrArg (Θ s₂) h3).trans (h2 s₂)
  have h2 {y : M} (hy : y ∉ (N.handle j).target) : y ∈ O := h1 (.inr hy) fun ⟨p, hp, hpy⟩ =>
    hy (hpy ▸ (N.handle j).map_source (hpart hp))
  have h3 (i) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ H.core) : N.handle i p ∈ O := by
    have h4 : ‖p‖ ≤ H.radius 0 := hp.trans (H.le_radius 0 le_rfl)
    have h5 (i) : p ∈ (N.handle i).source :=
      (N.isScaled i).source_eq ▸ mem_ball_zero_iff.2 (h4.trans_lt hB0)
    obtain rfl | hij := eq_or_ne i j
    · refine h1 (.inl (.inr ⟨p, mem_closedBall_zero_iff.2 h4, rfl⟩)) ?_
      rintro ⟨q, hq, h6⟩
      obtain rfl := (N.handle i).injOn (hpart hq) (h5 i) h6
      have h7 : √(q 0 ^ 2 + q 1 ^ 2) ≤ ‖q‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        exact Real.sqrt_le_sqrt (by simp [sq_nonneg])
      linarith [hq.1.1, H.strictMono_radius (show 0 < E.first by linarith [hK.isFlat.one_le])]
    · exact h2 fun h6 => disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (h5 i)))
        (.inl h6)
  have h4 : F.short.image F.short.radius ⊆ O := fun y hy => h2 fun h => (hs y hy).not_gt (hH j y h)
  refine ⟨fun y hy => ?_, fun i => ?_, h4⟩
  · obtain hy | hy | ⟨-, t, hy⟩ := hy
    · rw [hR] at hy
      exact (image_mono fun z hz => .inl (.inl hz)).trans hO hy
    · obtain ⟨i, rfl⟩ := AlignedField.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt hB0) hy
      exact h3 i (by rw [norm_zero]; linarith)
    · exact h4 ⟨(t, 0), by simpa using F.short.radius_pos, hy⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [(hc i).region_eq] at hp
    rw [(hc i).toFun_eq]
    refine h3 i (le_trans ?_ hlH)
    have h5 : (zeroSign i * p.1) ^ 2 ≤ (μ * l) ^ 2 :=
      sq_le_sq' (by nlinarith [hp.1.1]) hp.1.2.le
    have h6 : ‖p.2‖ ^ 2 ≤ (μ * (1 / 8)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp.2.le 2
    have h7 : zeroSign i ^ 2 = 1 := by cases i <;> simp [zeroSign]
    rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), norm_spacePoint_sq, norm_div, div_pow,
      ← normSq_eq_norm_sq, ← ofReal_mul, normSq_add_mul_I, norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, ← add_div, div_le_iff₀ (by positivity), mul_pow (zeroSign i) p.2.im, h7, one_mul]
    rw [← normSq_eq_norm_sq, normSq_apply] at h6
    nlinarith [mul_pos hμ hμ]

end SeibergWitten.HeegaardPlug
