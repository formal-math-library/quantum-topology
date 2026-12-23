/-
Gluing of finitely many fields that nearly solve the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldGluing

/-!
# Gluing of many fields

Several pairs of a connection and a spinor are given on parts of the product of the line with a
three-manifold, and they are close to each other where the parts meet. We glue them with cut-off
functions.

## Main results

* `SeibergWitten.VortexSurface.exists_patched`: the fields after gluing, and their errors in the
  Seiberg-Witten equations.
* `SeibergWitten.VortexSurface.exists_joined`: the same for fields that are close to each other.
-/

open Filter Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Convex combinations are close to a point if the end points are. -/
private theorem norm_add_smul_sub_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x y a : W} {c δ : ℝ} (hc : c ∈ Icc 0 1) (hx : ‖x - a‖ ≤ δ) (hy : ‖y - a‖ ≤ δ) :
    ‖x + c • (y - x) - a‖ ≤ δ := by
  have h := (convex_closedBall a δ) (mem_closedBall_iff_norm.2 hx) (mem_closedBall_iff_norm.2 hy)
    (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)
  rwa [mem_closedBall_iff_norm, show (1 - c) • x + c • y = x + c • (y - x) by module] at h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ}

/-- **Gluing of many fields.** The pairs `(A j, φ j)` are given on the sets `D j`, and `(A₀, φ₀)` is
good on `D₀`. Where all pairs are close to `(a, f)`, the result is so too. -/
theorem exists_patched (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {J : Type*}
    {χ : J → ℝ → Y → ℝ} {A φ : J → ℝ → Y → ℍ[ℝ]} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]} {D : J → Set (ℝ × Y)}
    (D₀ : Set (ℝ × Y))
    (hχ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ j p.1 p.2)
    (h01 : ∀ j t y, χ j t y ∈ Icc 0 1)
    (hD : ∀ j, ∀ p ∉ D j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 0)
    (hA₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A₀ p.1 p.2)
    (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₀ p.1 p.2)
    (hA : ∀ j, ∀ p ∈ D j,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A j p.1 p.2) p ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ j p.1 p.2) p)
    (s : Finset J) :
    ∃ A' φ' : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) ∧
      (∀ t t' y, A₀ t y = A₀ t' y → φ₀ t y = φ₀ t' y → (∀ j, χ j t y = χ j t' y ∧
        (χ j t y ≠ 0 → A j t y = A j t' y ∧ φ j t y = φ j t' y)) →
          A' t y = A' t' y ∧ φ' t y = φ' t' y) ∧
      ∀ p : ℝ × Y, (p ∈ D₀ ∨ ∃ j ∈ s, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 1) →
        ∀ (a f : ℍ[ℝ]) (δ : ℝ), (p ∈ D₀ → ‖A₀ p.1 p.2 - a‖ ≤ δ ∧ ‖φ₀ p.1 p.2 - f‖ ≤ δ) →
        (∀ j, p ∈ D j → ‖A j p.1 p.2 - a‖ ≤ δ ∧ ‖φ j p.1 p.2 - f‖ ≤ δ) →
        ‖A' p.1 p.2 - a‖ ≤ δ ∧ ‖φ' p.1 p.2 - f‖ ≤ δ ∧ ∀ L η : ℝ,
          (∀ j, ‖pathGradient e (χ j) p.1 p.2‖ ≤ L) →
          (p ∈ D₀ → ‖pathError he u w A₀ φ₀ p.1 p.2‖ ≤ η) →
          (∀ j, p ∈ D j → ‖pathError he u w (A j) (φ j) p.1 p.2‖ ≤ η) →
          ‖pathError he u w A' φ' p.1 p.2‖ ≤ η + s.card * (16 * L * δ + 16 * δ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A₀, φ₀, hA₀, hφ₀, fun t t' y h1 h2 _ => ⟨h1, h2⟩, fun p hp a f δ h1 _ => ?_⟩
    have hp' : p ∈ D₀ := by simpa using hp
    exact ⟨(h1 hp').1, (h1 hp').2, fun L η _ h2 _ => by simpa using h2 hp'⟩
  | insert i s hi ih =>
    obtain ⟨A', φ', hA', hφ', ht, h⟩ := ih
    refine ⟨fun t y => A' t y + χ i t y • (A i t y - A' t y),
      fun t y => φ' t y + χ i t y • (φ i t y - φ' t y), contMDiff_glue (hχ i) hA' fun p => ?_,
      contMDiff_glue (hχ i) hφ' fun p => ?_, fun t t' y h1 h2 h3 => ?_, fun p hp a f δ h0 hj => ?_⟩
    · exact (em (p ∈ D i)).symm.imp (hD i p) fun hp => (hA i p hp).1
    · exact (em (p ∈ D i)).symm.imp (hD i p) fun hp => (hA i p hp).2
    · obtain ⟨h4, h5⟩ := ht t t' y h1 h2 h3
      obtain ⟨h6, h7⟩ := h3 i
      simp only
      rcases eq_or_ne (χ i t y) 0 with h8 | h8
      · rw [← h6, h8, h4, h5]
        simp
      · rw [← h6, h4, h5, (h7 h8).1, (h7 h8).2]
        exact ⟨rfl, rfl⟩
    · have hcard : ((insert i s).card : ℝ) = s.card + 1 := by
        rw [Finset.card_insert_of_notMem hi]
        push_cast
        rfl
      by_cases h1 : ∀ᶠ q : ℝ × Y in 𝓝 p, χ i q.1 q.2 = 1
      · have h2 : χ i p.1 p.2 = 1 := h1.self_of_nhds
        have h3 : p ∈ D i := by
          by_contra h3
          simpa [h2] using (hD i p h3).self_of_nhds
        obtain ⟨h4, h5⟩ := hj i h3
        refine ⟨by simpa [h2] using h4, by simpa [h2] using h5, fun L η hL _ hE => ?_⟩
        rw [pathError_congr (A' := A i) (φ' := φ i)
          (h1.mono fun q hq => by rw [hq, one_smul, add_sub_cancel])
          (h1.mono fun q hq => by rw [hq, one_smul, add_sub_cancel])]
        have h6 := (norm_nonneg _).trans h4
        have h7 := (norm_nonneg _).trans (hL i)
        exact (hE i h3).trans (le_add_of_nonneg_right (by positivity))
      · have hp' : p ∈ D₀ ∨ ∃ j ∈ s, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 1 := by
          refine hp.imp_right ?_
          rintro ⟨j, hj, hj'⟩
          obtain rfl | hj := Finset.mem_insert.1 hj
          · exact absurd hj' h1
          · exact ⟨j, hj, hj'⟩
        obtain ⟨h2, h3, h4⟩ := h p hp' a f δ h0 hj
        have hδ := (norm_nonneg _).trans h2
        by_cases h5 : p ∈ D i
        · obtain ⟨h6, h7⟩ := hj i h5
          refine ⟨norm_add_smul_sub_sub_le (h01 i _ _) h2 h6,
            norm_add_smul_sub_sub_le (h01 i _ _) h3 h7, fun L η hL hE₀ hE => ?_⟩
          have h8 {x y a : ℍ[ℝ]} (hx : ‖x - a‖ ≤ δ) (hy : ‖y - a‖ ≤ δ) : ‖y - x‖ ≤ 2 * δ := by
            rw [← sub_sub_sub_cancel_right y x a]
            exact (norm_sub_le _ _).trans (by linarith)
          have hL0 := (norm_nonneg _).trans (hL i)
          refine (norm_pathError_glue_le (w := w) hn1 ((hχ i p).mdifferentiableAt (by simp))
            (h01 i _ _) (hL i) (δ := 2 * δ) (by linarith) ((hA' p).mdifferentiableAt (by simp))
            ((hφ' p).mdifferentiableAt (by simp)) (.inr (.inr
              ⟨(hA i p h5).1.mdifferentiableAt (by simp), (hA i p h5).2.mdifferentiableAt (by simp),
                h8 h2 h6, h8 h3 h7⟩))).trans ?_
          have h9 := mul_le_mul_of_nonneg_left (h4 L η hL hE₀ hE) (sub_nonneg.2 (h01 i p.1 p.2).2)
          have h10 := mul_le_mul_of_nonneg_left (hE i h5) (h01 i p.1 p.2).1
          have h11 : 0 ≤ χ i p.1 p.2 * (s.card * (16 * L * δ + 16 * δ ^ 2)) :=
            mul_nonneg (h01 i _ _).1 (by positivity)
          rw [hcard]
          linarith
        · have h6 := hD i p h5
          have h7 : χ i p.1 p.2 = 0 := h6.self_of_nhds
          refine ⟨by simpa [h7] using h2, by simpa [h7] using h3, fun L η hL hE₀ hE => ?_⟩
          rw [pathError_congr (A' := A') (φ' := φ')
            (h6.mono fun q hq => by rw [hq, zero_smul, add_zero])
            (h6.mono fun q hq => by rw [hq, zero_smul, add_zero])]
          have hL0 := (norm_nonneg _).trans (hL i)
          refine (h4 L η hL hE₀ hE).trans ?_
          rw [hcard]
          have : 0 ≤ 16 * L * δ + 16 * δ ^ 2 := by positivity
          linarith

/-- **Gluing of fields that are close to each other.** The pairs `(A j, φ j)` are close to each
other, and on `Ω` they are close to `(a, f)`, like the pair `(A₀, φ₀)`. -/
theorem exists_joined (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {J : Type*} [Fintype J]
    {χ : J → ℝ → Y → ℝ} {A φ : J → ℝ → Y → ℍ[ℝ]} {A₀ φ₀ a f : ℝ → Y → ℍ[ℝ]} {D : J → Set (ℝ × Y)}
    {D₀ Ω : Set (ℝ × Y)} {δ L η M : ℝ} (hL0 : 0 ≤ L) (hη0 : 0 ≤ η)
    (hΩ : D₀ ⊆ Ω)
    (hχ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ j p.1 p.2)
    (h01 : ∀ j t y, χ j t y ∈ Icc 0 1) (hL : ∀ j t y, ‖pathGradient e (χ j) t y‖ ≤ L)
    (hD : ∀ j, ∀ p ∉ D j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 0)
    (hD₀ : ∀ p ∉ D₀, ∃ j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 1)
    (hA₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A₀ p.1 p.2)
    (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₀ p.1 p.2)
    (hA : ∀ j, ∀ p ∈ D j,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A j p.1 p.2) p ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ j p.1 p.2) p)
    (hM₀ : ∀ t y, ‖A₀ t y‖ ≤ M ∧ ‖φ₀ t y‖ ≤ M)
    (hM : ∀ j, ∀ p ∈ D j, ‖A j p.1 p.2‖ ≤ M ∧ ‖φ j p.1 p.2‖ ≤ M)
    (hη : ∀ j, ∀ p ∈ D j, ‖pathError he u w (A j) (φ j) p.1 p.2‖ ≤ η)
    (h₀ : ∀ t y, ‖A₀ t y - a t y‖ ≤ δ ∧ ‖φ₀ t y - f t y‖ ≤ δ)
    (hΩj : ∀ j, ∀ p ∈ D j ∩ Ω, ‖A j p.1 p.2 - a p.1 p.2‖ ≤ δ ∧ ‖φ j p.1 p.2 - f p.1 p.2‖ ≤ δ)
    (hij : ∀ i j, ∀ p ∈ D i ∩ D j, ‖A i p.1 p.2 - A j p.1 p.2‖ ≤ δ ∧
      ‖φ i p.1 p.2 - φ j p.1 p.2‖ ≤ δ) :
    ∃ A' φ' : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) ∧
      (∀ t t' y, A₀ t y = A₀ t' y → φ₀ t y = φ₀ t' y → (∀ j, χ j t y = χ j t' y ∧
        (χ j t y ≠ 0 → A j t y = A j t' y ∧ φ j t y = φ j t' y)) →
          A' t y = A' t' y ∧ φ' t y = φ' t' y) ∧
      (∀ t y, ‖A' t y‖ ≤ M + 2 * δ ∧ ‖φ' t y‖ ≤ M + 2 * δ) ∧
      (∀ p ∈ Ω, ‖A' p.1 p.2 - a p.1 p.2‖ ≤ δ ∧ ‖φ' p.1 p.2 - f p.1 p.2‖ ≤ δ) ∧
      (∀ j, ∀ p ∈ D j, ‖A' p.1 p.2 - A j p.1 p.2‖ ≤ 2 * δ ∧
        ‖φ' p.1 p.2 - φ j p.1 p.2‖ ≤ 2 * δ) ∧
      ∀ p, ‖pathError he u w A' φ' p.1 p.2‖ ≤
        D₀.indicator (fun p => ‖pathError he u w A₀ φ₀ p.1 p.2‖) p + η +
          Fintype.card J * (32 * L * δ + 64 * δ ^ 2) := by
  obtain ⟨A', φ', hA', hφ', ht, h⟩ := exists_patched (w := w) hn1 D₀ hχ h01 hD hA₀ hφ₀ hA
    Finset.univ
  have hcov (p : ℝ × Y) : p ∈ D₀ ∨ ∃ j ∈ Finset.univ, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 1 :=
    (em (p ∈ D₀)).imp_right fun hp => (hD₀ p hp).imp fun j hj => ⟨Finset.mem_univ j, hj⟩
  have hδ (p : ℝ × Y) : 0 ≤ δ := (norm_nonneg _).trans (h₀ p.1 p.2).1
  have h1 (p : ℝ × Y) (hp : p ∈ Ω) := h p (hcov p) (a p.1 p.2) (f p.1 p.2) δ
    (fun _ => h₀ p.1 p.2) fun j hj => hΩj j p ⟨hj, hp⟩
  have h2 (j : J) (p : ℝ × Y) (hp : p ∈ D j) := h p (hcov p) (A j p.1 p.2) (φ j p.1 p.2) (2 * δ)
    (fun hp0 => by
      obtain ⟨h3, h4⟩ := hΩj j p ⟨hp, hΩ hp0⟩
      obtain ⟨h5, h6⟩ := h₀ p.1 p.2
      rw [norm_sub_rev] at h3 h4
      have h7 := norm_add_le_of_le h5 h3
      have h8 := norm_add_le_of_le h6 h4
      rw [sub_add_sub_cancel] at h7 h8
      exact ⟨by linarith, by linarith⟩) fun i hi => by
      obtain ⟨h3, h4⟩ := hij i j p ⟨hi, hp⟩
      exact ⟨by linarith [hδ p], by linarith [hδ p]⟩
  have h3 (p : ℝ × Y) (hp : p ∉ D₀) : ∃ j, p ∈ D j := by
    obtain ⟨j, hj⟩ := hD₀ p hp
    refine ⟨j, by_contra fun h4 => ?_⟩
    simpa using hj.self_of_nhds.symm.trans (hD j p h4).self_of_nhds
  refine ⟨A', φ', hA', hφ', ht, fun t y => ?_, fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1⟩,
    fun j p hp => ⟨(h2 j p hp).1, (h2 j p hp).2.1⟩, fun p => ?_⟩
  · by_cases hp : (t, y) ∈ D₀
    · obtain ⟨h4, h5, -⟩ := h1 _ (hΩ hp)
      obtain ⟨h6, h7⟩ := h₀ t y
      obtain ⟨h8, h9⟩ := hM₀ t y
      rw [norm_sub_rev] at h6 h7
      have h10 := norm_add_le_of_le (norm_add_le_of_le h4 h6) h8
      have h11 := norm_add_le_of_le (norm_add_le_of_le h5 h7) h9
      rw [sub_add_sub_cancel, sub_add_cancel] at h10 h11
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨j, hj⟩ := h3 _ hp
      obtain ⟨h4, h5, -⟩ := h2 j _ hj
      obtain ⟨h6, h7⟩ := hM j _ hj
      exact ⟨(norm_le_insert' _ _).trans (add_le_add h6 h4),
        (norm_le_insert' _ _).trans (add_le_add h7 h5)⟩
  · by_cases hp : p ∈ D₀
    · rw [indicator_of_mem hp]
      refine ((h1 p (hΩ hp)).2.2 L (‖pathError he u w A₀ φ₀ p.1 p.2‖ + η) (fun j => hL j _ _)
        (fun _ => le_add_of_nonneg_right hη0)
        fun j hj => (hη j p hj).trans (le_add_of_nonneg_left (norm_nonneg _))).trans ?_
      rw [Finset.card_univ]
      gcongr
      · exact hδ p
      · norm_num
      · norm_num
    · obtain ⟨j, hj⟩ := h3 _ hp
      rw [indicator_of_notMem hp]
      refine ((h2 j p hj).2.2 L η (fun j => hL j _ _) (fun hp' => absurd hp' hp)
        fun j hj => hη j p hj).trans (le_of_eq ?_)
      rw [Finset.card_univ]
      ring

end SeibergWitten.VortexSurface
