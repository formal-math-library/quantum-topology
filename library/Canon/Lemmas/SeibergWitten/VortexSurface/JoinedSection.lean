/-
Normal coordinates with the same zeros are joined.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalSectionExists
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion

/-!
# Normal sections with the same zeros are joined

Let `σ` and `σ₁` be normal coordinates of two holomorphic curves, and let `χ` be a function with
values in `[0, 1]`. Suppose that on the support of `χ` the zeros of `σ` are zeros of `σ₁`, with the
same derivative, and that the two sections point to the same side where `χ` is not zero. Then
`σ + χ (σ₁ - σ)` is a normal coordinate, too. The difference of the sections vanishes to second
order at the zeros, and up to such terms both conditions on a normal coordinate are affine in the
section and its corrections.

## Main results

* `SeibergWitten.VortexSurface.IsTransverseSection.isBigO_smul`: functions that vanish to second
  order at the zeros of a section are bounded by its square.
* `SeibergWitten.VortexSurface.IsTransverseSection.add_smul_sub`: the joined section is transverse.
* `SeibergWitten.VortexSurface.IsNormalSection.joined`: the joined section is normal.
-/

open Asymptotics Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The square of a combination of two numbers with an error. -/
private theorem abs_mul_self_sub_le {x a b ε T : ℝ} (hx : x ∈ Icc 0 1)
    (hT : T = a + (ε + x * (b - a))) :
    |T * T - ((1 - x) * (a * a) + x * (b * b))| ≤ x * (b - a) ^ 2 + |ε| * (|T| + |a| + |b|) := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : T * T - ((1 - x) * (a * a) + x * (b * b)) =
      ε * (T + (1 - x) * a + x * b) - x * (1 - x) * (b - a) ^ 2 := by
    rw [hT]
    ring
  have h3 : |T + (1 - x) * a + x * b| ≤ |T| + |a| + |b| := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
    have h4 := mul_le_of_le_one_left (abs_nonneg a) (sub_le_self 1 h0)
    have h5 := mul_le_of_le_one_left (abs_nonneg b) h1
    linarith
  have h6 : x * (1 - x) * (b - a) ^ 2 ≤ x * (b - a) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h0 (sub_le_self 1 h0)) (sq_nonneg _)
  rw [h2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (b - a))),
    add_comm]
  exact add_le_add h6 (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

/-- Bounds of second order for the parts give one for their combination. -/
private theorem le_div_mul_sq_mul {x s s₁ r C C₀ C₁ D b n n₀ n₁ w : ℝ} (hx : x ∈ Icc 0 1)
    (hb : 0 < b) (hs : 0 ≤ s) (hw : 0 ≤ w) (hD : 0 ≤ D) (hbs : b * s ≤ r)
    (hs₁ : x * s₁ ^ 2 ≤ D * s ^ 2) (h : n ≤ C * s ^ 2 * w + ((1 - x) * n₀ + x * n₁))
    (h₀ : x ≠ 1 → n₀ ≤ C₀ * s ^ 2 * w) (h₁ : x ≠ 0 → n₁ ≤ C₁ * s₁ ^ 2 * w) :
    n ≤ (|C| + |C₀| + |C₁| * D) / b ^ 2 * r ^ 2 * w := by
  obtain ⟨hx0, hx1⟩ := hx
  have h2 : (1 - x) * n₀ ≤ |C₀| * (s ^ 2 * w) := by
    rcases eq_or_ne x 1 with rfl | hx
    · rw [sub_self, zero_mul]
      positivity
    · refine (mul_le_mul_of_nonneg_left (h₀ hx) (sub_nonneg.2 hx1)).trans ?_
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C₀)
        (by positivity)) (sub_nonneg.2 hx1)).trans ?_
      exact mul_le_of_le_one_left (by positivity) (sub_le_self 1 hx0)
  have h3 : x * n₁ ≤ |C₁| * (D * s ^ 2 * w) := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_mul]
      positivity
    · calc x * n₁ ≤ x * (C₁ * s₁ ^ 2 * w) := mul_le_mul_of_nonneg_left (h₁ hx) hx0
        _ = C₁ * (x * s₁ ^ 2 * w) := by ring
        _ ≤ |C₁| * (x * s₁ ^ 2 * w) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := by gcongr
  have h4 : s ^ 2 ≤ r ^ 2 / b ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbs 2
  calc n ≤ C * s ^ 2 * w + (|C₀| * (s ^ 2 * w) + |C₁| * (D * s ^ 2 * w)) :=
        h.trans (add_le_add_right (add_le_add h2 h3) _)
    _ ≤ |C| * s ^ 2 * w + (|C₀| * (s ^ 2 * w) + |C₁| * (D * s ^ 2 * w)) := by
        gcongr
        exact le_abs_self C
    _ = (|C| + |C₀| + |C₁| * D) * s ^ 2 * w := by ring
    _ ≤ (|C| + |C₀| + |C₁| * D) * (r ^ 2 / b ^ 2) * w := by gcongr
    _ = _ := by ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Derivatives vanish off the support. -/
theorem tsupport_pathDeriv_subset {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℝ → Y → W) (a : ℍ[ℝ]) :
    (tsupport fun p : ℝ × Y => pathDeriv e f p.1 p.2 a) ⊆ tsupport fun p : ℝ × Y => f p.1 p.2 := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _)
  by_contra h
  refine hp ?_
  exact (congrFun (pathDeriv_congr (g := fun _ _ => 0) (notMem_tsupport_iff_eventuallyEq.1 h))
    a).trans (pathDeriv_const 0 a)

/-- Functions with bounded derivatives are bounded. -/
theorem HasBoundedDerivs.isBigO_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Y → F} (hf : HasBoundedDerivs e f) :
    (fun p : ℝ × Y => f p.1 p.2) =O[⊤] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le []
  exact isBigO_top.2 ⟨C, fun p => (hC p.1 p.2).trans_eq (by simp)⟩

variable {σ σ₁ : ℝ → Y → ℍ[ℝ]} {χ : ℝ → Y → ℝ}

/-- The difference of two sections with the same zeros and derivatives vanishes to second order
there. -/
theorem sub_eq_zero_of_mem_tsupport (hs : IsSteady e σ) (hs₁ : IsSteady e σ₁)
    (h0 : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → σ₁ p.1 p.2 = 0 ∧
      ∀ a, pathDeriv e σ₁ p.1 p.2 a = pathDeriv e σ p.1 p.2 a) {p : ℝ × Y}
    (hp : p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2) (hp0 : σ p.1 p.2 = 0) :
    σ₁ p.1 p.2 - σ p.1 p.2 = 0 ∧ ∀ a, pathDeriv e (fun t y => σ₁ t y - σ t y) p.1 p.2 a = 0 :=
  ⟨by rw [(h0 p hp hp0).1, hp0, sub_zero], fun a => by
    rw [hs₁.1.pathDeriv_sub hs.1, (h0 p hp hp0).2, sub_self]⟩

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

include he in
/-- The zeros of a section and its derivatives there stay when it is joined to another one. -/
theorem pathDeriv_add_smul_sub_of_eq_zero (hs : IsSteady e σ) (hs₁ : IsSteady e σ₁)
    (hχ : IsSteady e χ)
    (h0 : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → σ₁ p.1 p.2 = 0 ∧
      ∀ a, pathDeriv e σ₁ p.1 p.2 a = pathDeriv e σ p.1 p.2 a) {t : ℝ} {y : Y} (ht : σ t y = 0) :
    σ t y + χ t y • (σ₁ t y - σ t y) = 0 ∧
      ∀ a, pathDeriv e (fun t y => σ t y + χ t y • (σ₁ t y - σ t y)) t y a =
        pathDeriv e σ t y a := by
  by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => χ p.1 p.2
  · obtain ⟨h1, h2⟩ := h0 _ hp ht
    have hd := hs₁.sub he hs
    have h3 : σ₁ t y - σ t y = 0 := by rw [h1, ht, sub_zero]
    refine ⟨by rw [h3, ht, smul_zero, add_zero], fun a => ?_⟩
    have h4 := hχ.1.pathDeriv_bilin_of_eq_zero hd.1 (.lsmul ℝ ℝ) h3 a
    rw [hs₁.1.pathDeriv_sub hs.1, h2, sub_self, map_zero] at h4
    exact (hs.1.pathDeriv_add (hχ.smul he hd).1 a).trans ((congrArg (_ + ·) h4).trans (add_zero _))
  · have h1 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y),
        σ p.1 p.2 + χ p.1 p.2 • (σ₁ p.1 p.2 - σ p.1 p.2) = σ p.1 p.2 :=
      (notMem_tsupport_iff_eventuallyEq.1 hp).mono fun p hp => by
        rw [show χ p.1 p.2 = 0 from hp, zero_smul, add_zero]
    exact ⟨h1.self_of_nhds.trans ht, congrFun (pathDeriv_congr h1)⟩

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsTransverseSection he u v σ)

include hn hn1 hv hv1 hσ

/-- Multiples of a function that vanishes to second order at the zeros in the support of the
factor. -/
theorem IsTransverseSection.isBigO_smul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hχ : IsSteady e χ) {q : ℝ → Y → G} (hq : IsSteady e q)
    (h : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → q p.1 p.2 = 0 ∧
      ∀ a, pathDeriv e q p.1 p.2 a = 0) :
    (fun p : ℝ × Y => χ p.1 p.2 • q p.1 p.2) =O[⊤] fun p => ‖σ p.1 p.2‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hσ.exists_norm_le_sq hn hn1 hv.1 hv1 (χ := fun _ _ => 1)
    (IsSteady.const he contMDiff_const).1 (hχ.smul he hq).1 fun t y _ h0 => by
      by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => χ p.1 p.2
      · obtain ⟨h1, h2⟩ := h _ hp h0
        refine ⟨by rw [h1, smul_zero], fun w _ => ?_⟩
        refine (hχ.pathDeriv_bilin_of_eq_zero hq.1 (.lsmul ℝ ℝ) h1 _).trans ?_
        rw [h2, map_zero]
      · have h1 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), χ p.1 p.2 • q p.1 p.2 = 0 :=
          (notMem_tsupport_iff_eventuallyEq.1 hp).mono fun p hp => by
            rw [show χ p.1 p.2 = 0 from hp, zero_smul]
        exact ⟨h1.self_of_nhds, fun w _ => (congrFun (pathDeriv_congr (g := fun _ _ => 0) h1)
          _).trans (pathDeriv_const 0 _)⟩
  refine isBigO_top.2 ⟨C, fun p => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC p.1 p.2 rfl

/-- The gradients of the squared lengths of two sections that agree to first order. -/
theorem IsTransverseSection.isBigO_smul_normalVector_sub (hχ : IsSteady e χ) {a b : ℝ → Y → ℍ[ℝ]}
    (ha : IsSteady e a) (hb : IsSteady e b)
    (h : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → a p.1 p.2 = 0 ∧
      b p.1 p.2 = 0 ∧ ∀ X, pathDeriv e a p.1 p.2 X = pathDeriv e b p.1 p.2 X) :
    (fun p : ℝ × Y => χ p.1 p.2 • (normalVector e a p.1 p.2 (a p.1 p.2) -
      normalVector e b p.1 p.2 (b p.1 p.2))) =O[⊤] fun p => ‖σ p.1 p.2‖ ^ 2 := by
  refine hσ.isBigO_smul hn hn1 hv hv1 hχ ((ha.normalVector he ha).sub he (hb.normalVector he hb))
    fun p hp h0 => ?_
  obtain ⟨h1, h2, h3⟩ := h p hp h0
  refine ⟨by simp [h1, h2, normalVector], fun X => ?_⟩
  refine ((ha.normalVector he ha).1.pathDeriv_sub (hb.normalVector he hb).1 X).trans ?_
  rw [pathDeriv_normalVector_of_eq_zero he ha ha h1, pathDeriv_normalVector_of_eq_zero he hb hb h2]
  simp only [normalVector, h3, sub_self]

variable (hs : IsSteady e σ) (hs₁ : IsSteady e σ₁) (hχ : IsSteady e χ)
  (h0 : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → σ₁ p.1 p.2 = 0 ∧
    ∀ a, pathDeriv e σ₁ p.1 p.2 a = pathDeriv e σ p.1 p.2 a)

include hs hs₁ hχ h0

/-- The joined section is transverse. -/
theorem IsTransverseSection.add_smul_sub
    (hσ₁ : ∀ t y, imQ (v t y) * σ₁ t y = σ₁ t y * imQ (direction he u y)) {c : ℝ} (hc : 0 < c)
    (hσσ : ∀ t y, χ t y ≠ 0 → c * ‖σ t y‖ ^ 2 ≤ ⟪σ t y, σ₁ t y⟫) (h01 : ∀ t y, χ t y ∈ Icc 0 1) :
    (∃ b > 0, ∀ t y, b * ‖σ t y‖ ≤ ‖σ t y + χ t y • (σ₁ t y - σ t y)‖) ∧
      IsTransverseSection he u v fun t y => σ t y + χ t y • (σ₁ t y - σ t y) := by
  have h1 (t : ℝ) (y : Y) : min 1 c * ‖σ t y‖ ≤ ‖σ t y + χ t y • (σ₁ t y - σ t y)‖ := by
    rcases eq_or_ne ‖σ t y‖ 0 with h2 | h2
    · rw [h2, mul_zero]
      exact norm_nonneg _
    refine le_of_mul_le_mul_right ?_ ((norm_nonneg _).lt_of_ne' h2)
    rw [mul_assoc, ← sq, mul_comm ‖_ + _‖]
    refine le_trans ?_ (real_inner_le_norm _ _)
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    obtain ⟨h3, h4⟩ := h01 t y
    have h5 := sq_nonneg ‖σ t y‖
    rcases eq_or_ne (χ t y) 0 with h6 | h6
    · rw [h6, zero_mul, add_zero]
      exact mul_le_of_le_one_left h5 (min_le_left _ _)
    · have h7 := mul_le_mul_of_nonneg_left (hσσ t y h6) h3
      have h8 := mul_nonneg (mul_nonneg h3 h5) (sub_nonneg.2 (min_le_right 1 c))
      have h9 := mul_nonneg (mul_nonneg (sub_nonneg.2 h4) h5) (sub_nonneg.2 (min_le_left 1 c))
      linarith
  have hb : 0 < min 1 c := lt_min one_pos hc
  refine ⟨⟨_, hb, h1⟩, hσ.of_pathDeriv_eq_smul hn hn1 hv hv1 hs (hs.add he (hχ.smul he
    (hs₁.sub he hs))) (fun t y => ?_) (.const he (contMDiff_const (c := (1 : ℝ)))) one_pos
      (fun _ _ => le_rfl) hb h1 fun t y ht a => ?_⟩
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hσ.imQ_mul, hσ₁]
  · rw [one_smul]
    exact (pathDeriv_add_smul_sub_of_eq_zero (he := he) hs hs₁ hχ h0 ht).2 a

/-- The equation of the joined section is that of its parts, up to terms of second order. -/
theorem IsTransverseSection.isBigO_pathDirac_sub {P P₁ B B₁ : ℝ → Y → ℍ[ℝ]} (hP : IsSteady e P)
    (hP₁ : IsSteady e P₁) (hB : IsSteady e B) (hB₁ : IsSteady e B₁) :
    let j (x x₁ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) := x t y + χ t y • (x₁ t y - x t y)
    let E (P σ B : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) := pathDirac he u P σ p.1 p.2 -
      (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) p.1 p.2) * B p.1 p.2)
    (fun p => E (j P P₁) (j σ σ₁) (j B B₁) p - ((1 - χ p.1 p.2) • E P σ B p +
      χ p.1 p.2 • E P₁ σ₁ B₁ p)) =O[⊤] fun p => ‖σ p.1 p.2‖ ^ 2 := by
  intro j E
  set g : ℝ × Y → ℝ := fun p => ‖σ p.1 p.2‖ ^ 2
  have hj : IsSteady e (j σ σ₁) := hs.add he (hχ.smul he (hs₁.sub he hs))
  have h1 : IsSteady e fun (_ : ℝ) (_ : Y) => (1 : ℝ) := .const he contMDiff_const
  have hδ := hs₁.sub he hs
  have hN : IsSteady e fun _ y => imQ (direction he u y) := .const he (imQCLM.contMDiff.comp hn)
  have hmul {a f : ℝ × Y → ℍ[ℝ]} (ha : a =O[⊤] fun _ => (1 : ℝ)) (hf : f =O[⊤] g) :
      (fun p => a p * f p) =O[⊤] g := by simpa using ha.mul hf
  have hmul' {a f : ℝ × Y → ℍ[ℝ]} (ha : a =O[⊤] fun _ => (1 : ℝ)) (hf : f =O[⊤] g) :
      (fun p => f p * a p) =O[⊤] g := by simpa using hf.mul ha
  have hsmul {a : ℝ × Y → ℝ} {f : ℝ × Y → ℍ[ℝ]} (ha : a =O[⊤] fun _ => (1 : ℝ)) (hf : f =O[⊤] g) :
      (fun p => a p • f p) =O[⊤] g := by simpa using ha.smul hf
  have hstar {f : ℝ × Y → ℍ[ℝ]} (hf : f =O[⊤] g) : (fun p => star (f p)) =O[⊤] g :=
    isBigO_norm_left.1 ((isBigO_norm_left.2 hf).congr_left fun p => (norm_star _).symm)
  -- the differences of the sections
  have h2 {p : ℝ × Y} := sub_eq_zero_of_mem_tsupport (p := p) hs hs₁ h0
  have h3 := hσ.isBigO_smul hn hn1 hv hv1 hχ hδ fun p => h2
  have h4 (k : Fin 4) := hσ.isBigO_smul hn hn1 hv hv1 (hχ.pathDeriv he k) hδ fun p hp =>
    h2 (tsupport_pathDeriv_subset _ _ hp)
  -- the differences of the gradients
  have h5 := hσ.isBigO_smul_normalVector_sub hn hn1 hv hv1 h1 hj hs fun p _ hp0 => by
    have h := pathDeriv_add_smul_sub_of_eq_zero (he := he) hs hs₁ hχ h0 hp0
    exact ⟨h.1, hp0, h.2⟩
  have h6 := hσ.isBigO_smul_normalVector_sub hn hn1 hv hv1 hχ hs₁ hs fun p hp hp0 =>
    ⟨(h0 p hp hp0).1, hp0, (h0 p hp hp0).2⟩
  simp only [one_smul] at h5
  have hE (P B : ℝ → Y → ℍ[ℝ]) {σ : ℝ → Y → ℍ[ℝ]} (hσ : IsSteady e σ) (p : ℝ × Y) :
      E P σ B p = pathDirac he u P σ p.1 p.2 -
        star (normalVector e σ p.1 p.2 (σ p.1 p.2)) * B p.1 p.2 := by
    simp only [E]
    rw [pathGradient_norm_sq hσ.1.mdifferentiableAt, Quaternion.star_smul, smul_mul_assoc,
      smul_smul]
    norm_num
  have h7 := (h1.sub he hχ).1.isBigO_one
  have h8 := (hP₁.sub he hP).clm he starQuaternionCLM
  refine (((IsBigO.fun_sum (s := Finset.univ) fun k _ => hmul (isBigO_const_const (star (unit k))
    one_ne_zero ⊤) (h4 k)).add (hmul' hN.1.isBigO_one (hmul h8.1.isBigO_one (hsmul
      (h7.const_mul_left (1 / 2)) h3)))).sub ((hsmul h7 (hmul' hB.1.isBigO_one (hstar h5))).add
        ((hsmul hχ.1.isBigO_one (hmul' hB₁.1.isBigO_one (hstar h5))).sub
          (hmul' hB₁.1.isBigO_one (hstar h6))))).congr_left fun p => ?_
  rw [hE _ _ hj, hE _ _ hs, hE _ _ hs₁, pathDirac_add_smul_sub hχ.contMDiff hs.contMDiff
    hs₁.contMDiff]
  have h9 : star (pathGradient e χ p.1 p.2) * (σ₁ p.1 p.2 - σ p.1 p.2) =
      ∑ k, star (unit k) * (pathDeriv e χ p.1 p.2 (unit k) • (σ₁ p.1 p.2 - σ p.1 p.2)) := by
    simp only [pathGradient, star_sum, Quaternion.star_smul, Finset.sum_mul, smul_mul_assoc,
      mul_smul_comm]
  rw [h9, show starQuaternionCLM (P₁ p.1 p.2 - P p.1 p.2) = star (P₁ p.1 p.2 - P p.1 p.2) from rfl]
  generalize normalVector e (j σ σ₁) p.1 p.2 (j σ σ₁ p.1 p.2) = N'
  generalize ∑ k, star (unit k) * (pathDeriv e χ p.1 p.2 (unit k) • (σ₁ p.1 p.2 - σ p.1 p.2)) = S
  simp only [j, star_sub, Quaternion.star_smul, smul_sub, sub_mul, mul_sub, mul_add,
    smul_mul_assoc, mul_smul_comm]
  module

/-- The normal vectors of the joined section are as long as those of its parts, up to terms of
second order. -/
theorem IsTransverseSection.exists_norm_normalVector_sub_le (h01 : ∀ t y, χ t y ∈ Icc 0 1) :
    ∃ C, ∀ t y w, |‖normalVector e (fun t y => σ t y + χ t y • (σ₁ t y - σ t y)) t y w‖ ^ 2 -
      ((1 - χ t y) * ‖normalVector e σ t y w‖ ^ 2 + χ t y * ‖normalVector e σ₁ t y w‖ ^ 2)| ≤
        C * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2 := by
  set δ : ℝ → Y → ℍ[ℝ] := fun t y => σ₁ t y - σ t y
  set τ : ℝ → Y → ℍ[ℝ] := fun t y => σ t y + χ t y • δ t y
  have hδ : IsSteady e δ := hs₁.sub he hs
  have hτ : IsSteady e τ := hs.add he (hχ.smul he hδ)
  have h1 {p : ℝ × Y} := sub_eq_zero_of_mem_tsupport (p := p) hs hs₁ h0
  have h2 (k : Fin 4) := hσ.isBigO_smul hn hn1 hv hv1 (hχ.pathDeriv he k) hδ fun p hp =>
    h1 (tsupport_pathDeriv_subset _ _ hp)
  have h3 (k : Fin 4) := hσ.isBigO_smul hn hn1 hv hv1 hχ ((hδ.pathDeriv he k).inner he
    (hδ.pathDeriv he k)) fun p hp hp0 => by
      have h4 := (h1 hp hp0).2 (unit k)
      refine ⟨by rw [h4, inner_zero_left], fun a => ?_⟩
      refine ((hδ.pathDeriv he k).1.pathDeriv_bilin_of_eq_zero (hδ.pathDeriv he k).1
        (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap h4 a).trans ?_
      rw [h4, map_zero, zero_apply]
  choose C₂ hC₂ using fun k => isBigO_top.1 (h2 k)
  choose C₃ hC₃ using fun k => isBigO_top.1 (h3 k)
  choose M hM using fun k => hτ.exists_norm_le [k]
  choose M₀ hM₀ using fun k => hs.exists_norm_le [k]
  choose M₁ hM₁ using fun k => hs₁.exists_norm_le [k]
  refine ⟨∑ k, (|C₃ k| + |C₂ k| * (M k + M₀ k + M₁ k)), fun t y w => ?_⟩
  have h4 (σ : ℝ → Y → ℍ[ℝ]) : ‖normalVector e σ t y w‖ ^ 2 =
      ∑ k, ⟪pathDeriv e σ t y (unit k), w⟫ * ⟪pathDeriv e σ t y (unit k), w⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_normalVector_normalVector]
  rw [h4, h4, h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h5 : pathDeriv e τ t y (unit k) = pathDeriv e σ t y (unit k) +
      (pathDeriv e χ t y (unit k) • δ t y + χ t y • pathDeriv e δ t y (unit k)) :=
    (hs.1.pathDeriv_add (hχ.smul he hδ).1 _).trans
      (congrArg (_ + ·) (hχ.1.pathDeriv_bilin hδ.1 (.lsmul ℝ ℝ) _))
  have h6 : pathDeriv e δ t y (unit k) = pathDeriv e σ₁ t y (unit k) - pathDeriv e σ t y (unit k) :=
    hs₁.1.pathDeriv_sub hs.1 _
  obtain ⟨hx0, hx1⟩ := h01 t y
  have h7 : χ t y * ⟪pathDeriv e δ t y (unit k), w⟫ ^ 2 ≤ |C₃ k| * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2 := by
    have h8 := hC₃ k (t, y)
    rw [norm_smul, Real.norm_of_nonneg hx0, real_inner_self_eq_norm_sq, norm_pow, norm_norm,
      norm_pow, norm_norm] at h8
    have h9 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (pathDeriv e δ t y (unit k)) w) 2
    rw [sq_abs, mul_pow] at h9
    refine (mul_le_mul_of_nonneg_left h9 hx0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h8.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity))) (by positivity)
  have h8 : |⟪pathDeriv e χ t y (unit k) • δ t y, w⟫| ≤ |C₂ k| * ‖σ t y‖ ^ 2 * ‖w‖ := by
    have h9 := hC₂ k (t, y)
    rw [norm_pow, norm_norm] at h9
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h9.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (norm_nonneg _))
  have h9 {a : ℍ[ℝ]} {m : ℝ} (ha : ‖a‖ ≤ m) : |⟪a, w⟫| ≤ m * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h10 := h9 (hM k t y)
  have h11 := h9 (hM₀ k t y)
  have h12 := h9 (hM₁ k t y)
  have h13 := abs_mul_self_sub_le (T := ⟪pathDeriv e τ t y (unit k), w⟫) ⟨hx0, hx1⟩
    (by rw [h5, h6, inner_add_left, inner_add_left, real_inner_smul_left _ _ (χ t y),
      inner_sub_left])
  rw [← inner_sub_left, ← h6] at h13
  refine h13.trans ?_
  rw [add_mul, add_mul]
  refine add_le_add h7 ((mul_le_mul h8 (add_le_add (add_le_add h10 h11) h12) (by positivity)
    (by positivity)).trans_eq ?_)
  ring

omit hs hs₁ hχ h0

/-- **Normal sections are joined** by a cut-off function, where they have the same zeros and the
same derivative there. -/
theorem IsNormalSection.joined {Ω Ω₁ : Set (ℝ × Y)} {P B P₁ B₁ : ℝ → Y → ℍ[ℝ]}
    (h : IsNormalSection he u v Ω σ P B) (h₁ : IsNormalSection he u v Ω₁ σ₁ P₁ B₁)
    (hs : ∀ j, IsSteady e (![σ, P, B, σ₁, P₁, B₁] j)) (hχ : IsSteady e χ)
    (h01 : ∀ t y, χ t y ∈ Icc 0 1)
    (h0 : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → σ₁ p.1 p.2 = 0 ∧
      ∀ a, pathDeriv e σ₁ p.1 p.2 a = pathDeriv e σ p.1 p.2 a) {c : ℝ} (hc : 0 < c)
    (hσσ : ∀ t y, χ t y ≠ 0 → c * ‖σ t y‖ ^ 2 ≤ ⟪σ t y, σ₁ t y⟫) :
    let j (x x₁ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) := x t y + χ t y • (x₁ t y - x t y)
    IsTransverseSection he u v (j σ σ₁) ∧
      IsNormalSection he u v {p | (χ p.1 p.2 ≠ 1 → p ∈ Ω) ∧ (χ p.1 p.2 ≠ 0 → p ∈ Ω₁)}
        (j σ σ₁) (j P P₁) (j B B₁) := by
  intro j
  have hσs : IsSteady e σ := hs 0
  have hP : IsSteady e P := hs 1
  have hB : IsSteady e B := hs 2
  have hσ₁ : IsSteady e σ₁ := hs 3
  have hP₁ : IsSteady e P₁ := hs 4
  have hB₁ : IsSteady e B₁ := hs 5
  have hj {x x₁ : ℝ → Y → ℍ[ℝ]} (hx : IsSteady e x) (hx₁ : IsSteady e x₁) : IsSteady e (j x x₁) :=
    hx.add he (hχ.smul he (hx₁.sub he hx))
  obtain ⟨⟨b, hb, hbσ⟩, hT⟩ := hσ.add_smul_sub hn hn1 hv hv1 hσs hσ₁ hχ h0 h₁.imQ_mul hc hσσ h01
  obtain ⟨D, hD, hD'⟩ : ∃ D, 0 ≤ D ∧ ∀ t y, χ t y * ‖σ₁ t y‖ ^ 2 ≤ D * ‖σ t y‖ ^ 2 := by
    obtain ⟨D, hD⟩ := isBigO_top.1 (hσ.isBigO_smul hn hn1 hv hv1 hχ (hσ₁.inner he hσ₁)
      fun p hp hp0 => by
        have h2 := (h0 p hp hp0).1
        refine ⟨by rw [h2, inner_zero_left], fun a => ?_⟩
        refine (hσ₁.1.pathDeriv_bilin_of_eq_zero hσ₁.1
          (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap h2 a).trans ?_
        rw [h2, map_zero, zero_apply])
    refine ⟨|D|, abs_nonneg D, fun t y => ?_⟩
    have h2 := hD (t, y)
    rw [norm_smul, Real.norm_of_nonneg (h01 t y).1, real_inner_self_eq_norm_sq, norm_pow, norm_norm,
      norm_pow, norm_norm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _))
  refine ⟨hT, (hj hσs hσ₁).contMDiff, (hj hP hP₁).contMDiff, (hj hB hB₁).contMDiff, fun l => ?_,
    hT.imQ_mul, fun t y => ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (hj hσs hσ₁).exists_norm_le l
    obtain ⟨C₁, hC₁⟩ := (hj hP hP₁).exists_norm_le l
    obtain ⟨C₂, hC₂⟩ := (hj hB hB₁).exists_norm_le l
    exact ⟨max C (max C₁ C₂), fun t y => ⟨(hC t y).trans (le_max_left _ _),
      (hC₁ t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC₂ t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · simp only [j, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      h.imQ_mul_spinor, h₁.imQ_mul_spinor]
    module
  · obtain ⟨C, hC⟩ := isBigO_top.1
      (hσ.isBigO_pathDirac_sub hn hn1 hv hv1 hσs hσ₁ hχ h0 hP hP₁ hB hB₁)
    obtain ⟨C₀, hC₀⟩ := h.exists_pathDirac_le
    obtain ⟨C₁, hC₁⟩ := h₁.exists_pathDirac_le
    refine ⟨(|C| + |C₀| + |C₁| * D) / b ^ 2, fun t y hy => ?_⟩
    refine (le_div_mul_sq_mul (C := C) (h01 t y) hb (norm_nonneg _) zero_le_one hD (hbσ t y)
      (hD' t y) ?_ (fun h2 => (hC₀ t y (hy.1 h2)).trans_eq (mul_one _).symm)
      fun h2 => (hC₁ t y (hy.2 h2)).trans_eq (mul_one _).symm).trans_eq (mul_one _)
    have h2 := hC (t, y)
    rw [norm_pow, norm_norm] at h2
    rw [mul_one]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add h2 ((norm_add_le _ _).trans_eq ?_))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (h01 t y).1,
      Real.norm_of_nonneg (sub_nonneg.2 (h01 t y).2)]
  · obtain ⟨C, hC⟩ := hσ.exists_norm_normalVector_sub_le hn hn1 hv hv1 hσs hσ₁ hχ h0 h01
    obtain ⟨C₀, hC₀⟩ := h.exists_normalVector_le
    obtain ⟨C₁, hC₁⟩ := h₁.exists_normalVector_le
    refine ⟨(|C| + |C₀| + |C₁| * D) / b ^ 2, fun t y hy w hw => ?_⟩
    refine le_div_mul_sq_mul (C := C) (h01 t y) hb (norm_nonneg _) (sq_nonneg _) hD (hbσ t y)
      (hD' t y) ?_ (fun h2 => hC₀ t y (hy.1 h2) w hw) fun h2 => hC₁ t y (hy.2 h2) w hw
    have h2 (a a₀ a₁ b x : ℝ) : a - b =
        a - ((1 - x) * a₀ + x * a₁) + ((1 - x) * (a₀ - b) + x * (a₁ - b)) := by ring
    rw [h2 _ (‖normalVector e σ t y w‖ ^ 2) (‖normalVector e σ₁ t y w‖ ^ 2) _ (χ t y)]
    refine (abs_add_le _ _).trans (add_le_add (hC t y w) ((abs_add_le _ _).trans_eq ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (h01 t y).1, abs_of_nonneg (sub_nonneg.2 (h01 t y).2)]

end SeibergWitten.VortexSurface
