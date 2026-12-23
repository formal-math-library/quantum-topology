/-
Convergence of monopoles of bounded energy inside a long flat neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.SliceOscillation
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.ThreeLines

/-!
# Monopoles in the middle of a long neck

Let `r > 0` and let a family of sets of periods along the slices of three-space have slice nets
(for one lattice: dense second coordinates).  On a neck `|x₂| < ℓ` perturbed by `r ⋆ dx₀` a
monopole with bounded spinor and bounded energy of the first curvature component is close to the
constant solution `β = 0`, `|α|² = 4 r`, `∇ψ = 0`, `da = 0` at a distance from the ends that
depends on the accuracy, the nets and the bounds only, not on `ℓ`, the member of the family or
the monopole.  This is quantitative:
maximum principles for `|β|²`, `|α|²`, the squares of the derivatives and `log (|α|² + κ)`.

The bound on the energy cannot be dropped: `ψ = 0`, `a = (0, r x₂, 0)` solves the equations on
necks of every length.

## Main definitions and results

* `SeibergWitten.Cylinder.IsNeckMonopole.exists_inner_bounds`: the bounds off the ends.
* `SeibergWitten.Cylinder.exists_neck_convergence`: the convergence.
-/

open scoped Manifold Topology ContDiff ComplexConjugate Quaternion
open Set Filter Complex Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

variable {r M E₀ : ℝ} {𝓛 : Set (Set (Fin 3 → ℝ))}

/-- A positive number whose multiples by a given one are bounded. -/
private theorem exists_pos_mul_le {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : ℝ, 0 ≤ x → x ≤ s → c * x ≤ t := by
  refine ⟨t / (c + 1), by positivity, fun x hx0 hx => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hx
  linarith

/-- **The bounds away from the ends**: `|β|²` and its derivative are as small as wished, both
derivatives are bounded and `|α|²` is nearly constant on slices. -/
theorem IsNeckMonopole.exists_inner_bounds (hr : 0 < r) (hM0 : 0 ≤ M)
    (hnets : HasSliceNets 𝓛)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      C = (2 * (21 * (M / 4 + r) + 24 * M) + 41) * (M + r * M / 2) ∧
      ∀ Lat ∈ 𝓛, ∀ (ℓ : ℝ) (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsNeckMonopole r ℓ Lat ψ a →
      (∀ y : Fin 3 → ℝ, |y 2| < ℓ → alphaSq (ψ y) + betaSq (ψ y) ≤ M) →
      ∀ y : Fin 3 → ℝ, |y 2| ≤ ℓ - D →
        |y 2| < ℓ ∧ betaSq (ψ y) ≤ δ ∧
        covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y ≤ C ∧
        covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ δ ∧
        ∀ x : Fin 3 → ℝ, x 2 = y 2 → |alphaSq (ψ y) - alphaSq (ψ x)| ≤ η := by
  set C := (2 * (21 * (M / 4 + r) + 24 * M) + 41) * (M + r * M / 2)
  have hC : 0 ≤ C := by positivity
  set K₁ := Real.sqrt M * Real.sqrt C
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_pos_mul_le (c := 8 * K₁) (by positivity) hη
  obtain ⟨L, hL, hslice⟩ := exists_abs_sub_slice_le hnets hs₁
  obtain ⟨R, hR⟩ := hnets.exists_box
  obtain ⟨s₂, hs₂, hs₂'⟩ := exists_pos_mul_le (c := 16 * Real.sqrt M * L) (by positivity) hη
  set B := (2 * (21 * (M / 4 + r) + 6 * K₁) + 41) * (6 * K₁ + 1)
  have hB : 1 ≤ B := by
    have : 0 ≤ K₁ := by positivity
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  set g₁ := min δ (s₂ ^ 2)
  have hg₁ : 0 < g₁ := lt_min hδ (pow_pos hs₂ 2)
  set δ₁ := g₁ / B
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁g : δ₁ ≤ g₁ := div_le_self hg₁.le hB
  set d := 2 * M / (r * δ₁) + 1
  have hd : 1 ≤ d := le_add_of_nonneg_left (by positivity)
  refine ⟨C, d + 3, hC, by linarith, rfl, fun Lat hLat ℓ ψ a h hM => ?_⟩
  have hbox := hR Lat hLat
  have hb : ∀ y : Fin 3 → ℝ, |y 2| + d < ℓ → betaSq (ψ y) ≤ δ₁ := fun y hy => by
    refine (h.betaSq_le_decay hbox hr hM (by linarith) hy).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * M ≤ δ₁ * (r * d) := by
      have : δ₁ * (r * d) = 2 * M + δ₁ * r := by simp only [d]; field_simp
      linarith [mul_pos hδ₁ hr]
    calc 2 * M ≤ δ₁ * (r * d) := h1
      _ ≤ δ₁ * (r * d ^ 2) := by gcongr; exact le_self_pow₀ hd two_ne_zero
  have hα : ∀ p : ℍ[ℝ], 0 ≤ alphaSq p ∧ 0 ≤ betaSq p := fun p => by
    unfold alphaSq betaSq
    constructor <;> positivity
  have hgrad : ∀ y : Fin 3 → ℝ, |y 2| + 1 < ℓ →
      covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y +
        covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ C := fun y hy => by
    have hin : ∀ x : Fin 3 → ℝ, x 2 ∈ Icc (y 2 - 1) (y 2 + 1) →
        alphaSq (ψ x) + betaSq (ψ x) ≤ M := fun x hx =>
      hM x (abs_lt.2 ⟨by linarith [hx.1, neg_abs_le (y 2)], by linarith [hx.2, le_abs_self (y 2)]⟩)
    refine h.covSq_add_le hbox hr hM (m := 0) (η := M) (μ := r * M / 2) hy (by positivity)
      (fun x hx => ⟨add_nonneg (hα _).1 (hα _).2, by linarith [hin x hx]⟩) (fun x hx => ?_) rfl
    have h1 := mul_le_mul_of_nonneg_left (show alphaSq (ψ x) ≤ M by
      linarith [hin x hx, (hα (ψ x)).2]) hr.le
    have h2 : 0 ≤ (alphaSq (ψ x) + betaSq (ψ x)) / 8 * alphaSq (ψ x) := by
      have := hα (ψ x)
      exact mul_nonneg (by linarith) this.1
    linarith
  have hgb : ∀ y : Fin 3 → ℝ, |y 2| + d + 2 < ℓ →
      covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ g₁ := fun y hy => by
    have hnear : ∀ x : Fin 3 → ℝ, x 2 ∈ Icc (y 2 - 1) (y 2 + 1) → |x 2| ≤ |y 2| + 1 :=
      fun x hx => abs_le.2
        ⟨by linarith [hx.1, neg_abs_le (y 2)], by linarith [hx.2, le_abs_self (y 2)]⟩
    refine (h.covSq_beta_le hbox hr hM (δ := δ₁) (C := C) (by linarith)
      (fun x hx => hgrad x (by linarith [hnear x hx]))
      (fun x hx => hb x (by linarith [hnear x hx])) rfl).trans_eq ?_
    rw [← mul_assoc]
    exact mul_div_cancel₀ g₁ (by positivity)
  intro y hy
  have hyl : |y 2| < ℓ := by linarith
  have hgy := hgb y (by linarith)
  refine ⟨hyl, (hb y (by linarith)).trans (hδ₁g.trans (min_le_left _ _)),
    le_trans (le_add_of_nonneg_right (covSq_nonneg y)) (hgrad y (by linarith)),
    hgy.trans (min_le_left _ _), fun x hx => ?_⟩
  refine (hslice Lat hLat (fun z => alphaSq (ψ z)) (y 2) (4 * Real.sqrt M * Real.sqrt g₁)
    (2 * Real.sqrt M * Real.sqrt C) (h.smooth_squares.1.differentiable (by simp))
    (fun l hl hl2 z _ => (h.periodic l hl hl2 z).1) (fun z hz => ?_) y x rfl hx).trans ?_
  · have hzl : |z 2| < ℓ := hz ▸ hyl
    exact h.abs_axisDeriv_alphaSq_le hzl (by linarith [hM z hzl, (hα (ψ z)).2])
      (le_trans (le_add_of_nonneg_right (covSq_nonneg z)) (hgrad z (by rw [hz]; linarith)))
      (hgb z (by rw [hz]; linarith))
  · have h1 := hs₂' _ (Real.sqrt_nonneg g₁)
      ((Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq hs₂.le))
    have h2 := hs₁' s₁ hs₁.le le_rfl
    simp only [K₁] at h2
    linarith

/-- **In the middle of the neck** `|β|²` is small and `|α|²` is close to `4 r`. -/
theorem IsNeckMonopole.exists_middle_bounds (hr : 0 < r) (hM0 : 0 ≤ M)
    (hnets : HasSliceNets 𝓛)
    {e : ℝ} (he : 0 < e) (her : e ≤ r / 4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Lat ∈ 𝓛, ∀ (ℓ : ℝ) (ψ : (Fin 3 → ℝ) → ℍ[ℝ])
      (a : (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsNeckMonopole r ℓ Lat ψ a →
      (∀ y : Fin 3 → ℝ, |y 2| < ℓ → alphaSq (ψ y) + betaSq (ψ y) ≤ M) →
      (∀ z z' : ℝ, -ℓ ≤ z → z ≤ z' → z' ≤ ℓ →
        ∫ y in Icc ![0, 0, z] ![1, 1, z'], ((alphaSq (ψ y) - betaSq (ψ y)) / 4 - r) ^ 2 ≤ E₀) →
      ∀ y : Fin 3 → ℝ, |y 2| ≤ ℓ - D →
        |y 2| < ℓ ∧ betaSq (ψ y) ≤ e / 8 ∧ |alphaSq (ψ y) - 4 * r| ≤ e / 2 := by
  set n := (|E₀| + 1) * (16 / e) ^ 2
  have hn : 0 < n := by positivity
  set X := (M + 1) * Real.exp (2 * (r + 2) * (2 * n) ^ 2)
  have hX : 0 < X := by positivity
  set κ := min (r ^ 2 / X) 1 / 3
  have hκ : 0 < κ := by positivity
  have hκ1 : 3 * κ ≤ 1 := by simp only [κ]; linarith [min_le_right (r ^ 2 / X) 1]
  have hκX : 3 * κ * X ≤ r ^ 2 :=
    (le_div_iff₀ hX).1 (by simp only [κ]; linarith [min_le_left (r ^ 2 / X) 1])
  set C := (2 * (21 * (M / 4 + r) + 24 * M) + 41) * (M + r * M / 2)
  have hC : 0 ≤ C := by positivity
  obtain ⟨t, ht, ht'⟩ := exists_pos_mul_le (c := 4 * Real.sqrt C + 5) (by positivity) hκ
  set δ := min (min 1 (t ^ 2)) (min (e / 8) (e * κ / 193))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδt : δ ≤ t ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδe : δ ≤ e / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδκ : δ ≤ e * κ / 193 := (min_le_right _ _).trans (min_le_right _ _)
  have hT : 4 * Real.sqrt C * Real.sqrt δ + 5 * δ ≤ κ := by
    have h1 := ht' _ (Real.sqrt_nonneg δ)
      ((Real.sqrt_le_sqrt hδt).trans_eq (Real.sqrt_sq ht.le))
    have h2 : δ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  obtain ⟨C', D₀, -, hD₀, rfl, hin⟩ := IsNeckMonopole.exists_inner_bounds hr hM0 hnets
    (η := min κ (e / 8)) (lt_min hκ (by positivity)) hδ
  obtain ⟨R, hR⟩ := hnets.exists_box
  refine ⟨D₀ + 3 * n, by positivity, fun Lat hLat ℓ ψ a h hM hE => ?_⟩
  have hbox := hR Lat hLat
  replace hin := hin Lat hLat ℓ ψ a h hM
  set w := fun z => alphaSq (ψ z)
  have hw0 : ∀ z, 0 ≤ w z := fun z => by simp only [w, alphaSq]; positivity
  have hb0 : ∀ z, 0 ≤ betaSq (ψ z) := fun z => by simp only [betaSq]; positivity
  -- a good slice in every interval
  have hgood : ∀ z : ℝ, |z| ≤ ℓ - D₀ → |z + n| ≤ ℓ - D₀ →
      ∃ z' ∈ Icc z (z + n), ∀ x : Fin 3 → ℝ, x 2 = z' → |w x - 4 * r| ≤ e / 2 := by
    intro z h1 h2
    have hmem : ∀ {x : Fin 3 → ℝ}, x 2 ∈ Icc z (z + n) → |x 2| ≤ ℓ - D₀ := fun hx =>
      abs_le.2 ⟨by linarith [(abs_le.1 h1).1, hx.1], by linarith [(abs_le.1 h2).2, hx.2]⟩
    exact h.exists_slice_near he (h1.trans (by linarith)) (h2.trans (by linarith)) hE
      (fun x hx => (hin x (hmem hx)).2.1.trans hδe)
      fun x x' hx hx' => ((hin x (hmem hx)).2.2.2.2 x' hx').trans (min_le_right _ _)
  -- no small values
  have hlow : ∀ y : Fin 3 → ℝ, |y 2| + 2 * n ≤ ℓ - D₀ → κ ≤ w y := by
    intro y hy
    by_contra hsmall
    obtain ⟨z', hz', hz''⟩ := hgood (y 2) (by linarith) (abs_le.2
      ⟨by linarith [neg_abs_le (y 2)], by linarith [le_abs_self (y 2)]⟩)
    have hmem : ∀ {x : Fin 3 → ℝ}, x 2 ∈ Icc (y 2) (y 2 + 2 * n) → |x 2| ≤ ℓ - D₀ := fun hx =>
      abs_le.2 ⟨by linarith [neg_abs_le (y 2), hx.1], by linarith [le_abs_self (y 2), hx.2]⟩
    have key := h.alphaSq_add_le_of_small_slice hbox hr (M := M) (z := y 2) (d := 2 * n)
      (σ := 3 * κ) (g := δ) hκ (by positivity)
      (fun x hx => ⟨(hin x (hmem hx)).1, by linarith [hM x (hin x (hmem hx)).1, hb0 x],
        (hin x (hmem hx)).2.2.1, (hin x (hmem hx)).2.2.2.1⟩)
      hT (by linarith) (by linarith) (fun x hx => ?_) ?_ (x := ![0, 0, z'])
      (by simpa using ⟨hz'.1, by linarith [hz'.2]⟩)
    · have := abs_le.1 (hz'' ![0, 0, z'] (by simp))
      simp only [w] at this
      linarith
    · have h1 := (hin y (by linarith)).2.2.2.2 x hx
      have h2 := abs_le.1 (h1.trans (min_le_left _ _))
      simp only [w, not_le] at hsmall
      linarith
    · refine le_of_eq_of_le ?_ hκX
      simp only [X]
      ring
  -- between two good slices
  have hmid : ∀ y : Fin 3 → ℝ, |y 2| + 3 * n ≤ ℓ - D₀ → |w y - 4 * r| ≤ e / 2 := by
    intro y hy
    have hy1 := neg_abs_le (y 2)
    have hy2 := le_abs_self (y 2)
    obtain ⟨z₀, hz₀, g₀⟩ := hgood (y 2 - n)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [sub_add_cancel]; linarith)
    obtain ⟨z₁, hz₁, g₁⟩ := hgood (y 2) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have hmem : ∀ {x : Fin 3 → ℝ}, x 2 ∈ Icc z₀ z₁ → |x 2| + 2 * n ≤ ℓ - D₀ := fun {x} hx => by
      have : |x 2| ≤ |y 2| + n :=
        abs_le.2 ⟨by linarith [hx.1, hz₀.1], by linarith [hx.2, hz₁.2]⟩
      linarith
    have hyI : y 2 ∈ Icc z₀ z₁ := ⟨by linarith [hz₀.2], hz₁.1⟩
    obtain ⟨hw2, -⟩ := h.contDiff_two_squares
    rw [abs_le]
    constructor
    · have hneg : ∀ (f : (Fin 3 → ℝ) → ℝ) (k : Fin 3), axisDeriv k (fun z => -f z) =
          fun z => -axisDeriv k f z := fun f k => by
        funext z
        simp [axisDeriv, fderiv_fun_neg]
      have key := le_of_slab_maximum hbox (F := fun z => -alphaSq (ψ z)) hw2.neg
        (B := -(4 * r - e / 2)) (fun l hl hl2 x _ => by simp [(h.periodic l hl hl2 x).1])
        (fun x hx => ?_) (fun x hx hcrit hΔ => ?_) hyI
      · simp only [w]
        linarith
      · rcases hx with hx | hx
        · linarith [(abs_le.1 (g₀ x hx)).1]
        · linarith [(abs_le.1 (g₁ x hx)).1]
      · by_contra hlt
        simp only [not_le, neg_lt_neg_iff] at hlt
        have hx' := hmem (x := x) ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        obtain ⟨hxl, hxb, -, hxg, -⟩ := hin x (by linarith [abs_nonneg (x 2)])
        have hneg' := h.laplacian_alphaSq_neg hxl he hκ
          (fun k => by have := hcrit k; rw [hneg] at this; linarith)
          (hlow x hx') hlt.le (hxb.trans (by linarith)) hxg
          (by nlinarith [mul_pos he hκ])
        simp only [hneg, Finset.sum_neg_distrib] at hΔ
        linarith
    · have key := le_of_slab_maximum hbox (F := fun z => alphaSq (ψ z)) hw2
        (B := 4 * r + e / 2) (fun l hl hl2 x _ => (h.periodic l hl hl2 x).1)
        (fun x hx => ?_) (fun x hx _ hΔ => ?_) hyI
      · simp only [w]
        linarith
      · rcases hx with hx | hx
        · linarith [(abs_le.1 (g₀ x hx)).2]
        · linarith [(abs_le.1 (g₁ x hx)).2]
      · by_contra hlt
        simp only [not_le] at hlt
        have hx' := hmem (x := x) ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        obtain ⟨hxl, -⟩ := hin x (by linarith [abs_nonneg (x 2)])
        rw [h.laplacian_alphaSq hxl] at hΔ
        have hpos : 0 < ((alphaSq (ψ x) + betaSq (ψ x)) / 8 - r / 2) * alphaSq (ψ x) :=
          mul_pos (by linarith [hb0 x]) (by linarith)
        linarith [covSq_nonneg (A := halfForm a) (u := fun z => spinorAlpha (ψ z)) x]
  intro y hy
  obtain ⟨hyl, hyb, -⟩ := hin y (by linarith)
  exact ⟨hyl, hyb.trans hδe, hmid y (by linarith)⟩

/-- **Monopoles of bounded energy converge to the constant solution inside long necks.**  For
every accuracy `ε` there is a distance `D` such that on every neck, at distance `D` from the ends,
`|β|²`, `||α|² - 4 r|`, the covariant derivatives of the spinor and the curl of the gauge field
are at most `ε`. -/
theorem exists_neck_convergence (hr : 0 < r)
    (hnets : HasSliceNets 𝓛)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ Lat ∈ 𝓛, ∀ (ℓ : ℝ) (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsNeckMonopole r ℓ Lat ψ a →
      (∀ y : Fin 3 → ℝ, |y 2| < ℓ → alphaSq (ψ y) + betaSq (ψ y) ≤ M) →
      (∀ z z' : ℝ, -ℓ ≤ z → z ≤ z' → z' ≤ ℓ →
        ∫ y in Icc ![0, 0, z] ![1, 1, z'], ((alphaSq (ψ y) - betaSq (ψ y)) / 4 - r) ^ 2 ≤ E₀) →
      ∀ y : Fin 3 → ℝ, |y 2| ≤ ℓ - D →
        betaSq (ψ y) ≤ ε ∧ |alphaSq (ψ y) - 4 * r| ≤ ε ∧
        (∀ k, alphaSq (covDeriv (a y k) (ψ y) (axisDeriv k ψ y)) +
          betaSq (covDeriv (a y k) (ψ y) (axisDeriv k ψ y)) ≤ ε) ∧
        ∀ l k, |axisDeriv l a y k - axisDeriv k a y l| ≤ ε := by
  -- it suffices to treat a non-negative bound of the spinor
  wlog hM0 : 0 ≤ M generalizing M
  · obtain ⟨D, hD⟩ := this (M := 0) le_rfl
    exact ⟨D, fun Lat hLat ℓ ψ a h hM =>
      hD Lat hLat ℓ ψ a h fun y hy => (hM y hy).trans (le_of_not_ge hM0)⟩
  set ε₁ := min ε r
  have hε₁ : 0 < ε₁ := lt_min hε hr
  set G := 2 * (21 * (M / 4 + r) + 24 * M) + 41
  obtain ⟨e', he', he''⟩ := exists_pos_mul_le (c := G * (3 + M)) (by positivity) hε₁
  set e := min (min (ε₁ / 4) e') (ε ^ 2 / (5 * r + 1))
  have he : 0 < e := by positivity
  have hee : e ≤ ε₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have her : e ≤ r / 4 := hee.trans (by linarith [min_le_right ε r])
  have heε : e ≤ ε / 4 := hee.trans (by linarith [min_le_left ε r])
  have heC : e * (5 * r + 1) ≤ ε ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨D₁, hD₁, hmid⟩ :=
    IsNeckMonopole.exists_middle_bounds (E₀ := E₀) hr hM0 hnets he her
  obtain ⟨R, hR⟩ := hnets.exists_box
  refine ⟨D₁ + 2, fun Lat hLat ℓ ψ a h hM hE => ?_⟩
  have hbox := hR Lat hLat
  replace hmid := hmid Lat hLat ℓ ψ a h hM hE
  have hb0 : ∀ z, 0 ≤ betaSq (ψ z) := fun z => by simp only [betaSq]; positivity
  -- the conclusion
  intro y hy
  obtain ⟨hyl, hyb, hwy⟩ := hmid y (by linarith)
  rw [abs_le] at hwy
  have hslab : ∀ x : Fin 3 → ℝ, x 2 ∈ Icc (y 2 - 1) (y 2 + 1) →
      |x 2| < ℓ ∧ betaSq (ψ x) ≤ e / 8 ∧ |alphaSq (ψ x) - 4 * r| ≤ e / 2 := fun x hx => by
    refine hmid x ?_
    have : |x 2| ≤ |y 2| + 1 :=
      abs_le.2 ⟨by linarith [hx.1, neg_abs_le (y 2)], by linarith [hx.2, le_abs_self (y 2)]⟩
    linarith
  have hgrad := h.covSq_add_le hbox hr hM (z := y 2) (m := 4 * r - e) (η := 3 * e) (μ := e * M)
    (by linarith) (by positivity) (fun x hx => ?_) (fun x hx => ?_) (x := y) rfl
  · refine ⟨hyb.trans (by linarith), abs_le.2 ⟨by linarith, by linarith⟩, fun k => ?_,
      fun l k => ?_⟩
    · obtain ⟨eu, ev⟩ := covAxis_spinor (a := a) (h.smooth_spinor.differentiable (by simp)) k y
      rw [← normSq_spinorAlpha, ← normSq_spinorBeta, ← eu, ← ev]
      have h1 := Finset.single_le_sum (fun j _ => normSq_nonneg
        (covAxis (halfForm a) j (fun z => spinorAlpha (ψ z)) y)) (Finset.mem_univ k)
      have h2 := Finset.single_le_sum (fun j _ => normSq_nonneg
        (covAxis (halfForm a) j (fun z => spinorBeta (ψ z)) y)) (Finset.mem_univ k)
      have h3 := he'' e he.le ((min_le_left _ _).trans (min_le_right _ _))
      have h4 : ε₁ ≤ ε := min_le_left _ _
      simp only [covSq] at hgrad
      simp only [G] at h3
      linarith
    · obtain ⟨f12, f20, f01⟩ := h.curvature y hyl
      have hwr : alphaSq (ψ y) ≤ 5 * r := by linarith
      have hcross : alphaSq (ψ y) * betaSq (ψ y) ≤ ε ^ 2 := by
        have := mul_le_mul hwr hyb (hb0 y) (by positivity)
        linarith [mul_pos he hr]
      have hc1 : |(ψ y).imI * (ψ y).imJ + (ψ y).re * (ψ y).imK| ≤ ε := by
        refine abs_le_of_sq_le_sq (le_trans ?_ hcross) hε.le
        unfold alphaSq betaSq
        linarith [sq_nonneg ((ψ y).imI * (ψ y).imK - (ψ y).re * (ψ y).imJ)]
      have hc2 : |(ψ y).imI * (ψ y).imK - (ψ y).re * (ψ y).imJ| ≤ ε := by
        refine abs_le_of_sq_le_sq (le_trans ?_ hcross) hε.le
        unfold alphaSq betaSq
        linarith [sq_nonneg ((ψ y).imI * (ψ y).imJ + (ψ y).re * (ψ y).imK)]
      rw [abs_le] at hc1 hc2
      have hbase : |axisDeriv 1 a y 2 - axisDeriv 2 a y 1| ≤ ε ∧
          |axisDeriv 2 a y 0 - axisDeriv 0 a y 2| ≤ ε ∧
          |axisDeriv 0 a y 1 - axisDeriv 1 a y 0| ≤ ε := by
        rw [f12, f20, f01]
        refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
          linarith [hb0 y]
      obtain ⟨b12, b20, b01⟩ := hbase
      fin_cases l <;> fin_cases k <;>
        first
        | assumption
        | (rw [abs_sub_comm]; assumption)
        | (simp only [sub_self, abs_zero]; exact hε.le)
  · obtain ⟨-, hxb, hxw⟩ := hslab x hx
    rw [abs_le] at hxw
    constructor <;> linarith [hb0 x]
  · obtain ⟨hxl, -, hxw⟩ := hslab x hx
    rw [abs_le] at hxw
    have hw0 : 0 ≤ alphaSq (ψ x) := by linarith
    have h2 : alphaSq (ψ x) ≤ M := by linarith [hM x hxl, hb0 x]
    have h3 : (r / 2 - (alphaSq (ψ x) + betaSq (ψ x)) / 8) * alphaSq (ψ x) ≤ e * alphaSq (ψ x) :=
      mul_le_mul_of_nonneg_right (by linarith [hb0 x]) hw0
    linarith [mul_le_mul_of_nonneg_left h2 he.le]

end SeibergWitten.Cylinder
