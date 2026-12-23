/-
Holomorphic curves over a wide strip, with one sheet for each component behind the edges.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCharts
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.StripUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.WideLift

/-!
# Curves over a wide strip

A holomorphic curve lies over a wide strip. Over `[0, 1] × ℝ` functions on the strip are normal
fields along it. Near the edges and behind them the curve has one sheet for each component of the
functions. We join the pages and the sheets.

## Main definitions

* `SeibergWitten.VortexSurface.EdgeSheets`: the sheets near the edges.
* `SeibergWitten.VortexSurface.EdgeSheets.IsAtlas`: the conditions for the pages and the sheets.
* `SeibergWitten.VortexSurface.EdgeSheets.IsJoined`: the fields of functions on the wide strip.

## Main results

* `SeibergWitten.VortexSurface.EdgeSheets.IsAtlas.exists_isJoined`: pages and sheets have common
  fields.
* `SeibergWitten.VortexSurface.EdgeSheets.IsAtlas.exists_isWideLift`: **they are a wide strip**.
-/

open Complex FloerAnalysis MeasureTheory FurtherProofs.InstantonKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- The part of a wide strip near the left edge (`false`) or the right one (`true`). It ends at the
distance `ℓ` from the edge and, behind the edge, at most `r` behind the number `q i s`. -/
def sheetPart (r ℓ : ℝ) (q : Fin g → Bool → ℝ) (i : Fin g) (s : Bool) : Set ℂ :=
  {z | z.re ∈ if s then Ioo (1 - ℓ) (q i true + r) else Ioo (q i false - r) ℓ}

theorem isOpen_sheetPart (r ℓ : ℝ) (q : Fin g → Bool → ℝ) (i : Fin g) (s : Bool) :
    IsOpen (sheetPart r ℓ q i s) := by
  cases s <;> exact isOpen_Ioo.preimage continuous_re

/-- A place is in the parts of one edge only. -/
theorem eq_of_mem_sheetPart {r ℓ : ℝ} {q : Fin g → Bool → ℝ} (hℓ : ℓ ≤ 1 / 2) {i i' : Fin g}
    {s s' : Bool} {z : ℂ} (h : z ∈ sheetPart r ℓ q i s) (h' : z ∈ sheetPart r ℓ q i' s') :
    s = s' := by
  cases s <;> cases s' <;> simp only [sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
    if_false] at h h' <;> first | rfl | linarith [h.1, h.2, h'.1, h'.2]

/-- The sheets of a holomorphic curve near the edges of a wide strip: one for each component of the
functions and for each edge. -/
structure EdgeSheets (Y : Type*) (g : ℕ) where
  /-- The points of the sheets. -/
  point : Fin g → Bool → ℂ → ℝ × Y
  /-- The normal fields of functions. -/
  field : Fin g → Bool → ℂ → ℂ →L[ℝ] ℍ[ℝ]
  /-- The values of the linearised equation. -/
  value : Fin g → Bool → ℂ → ℂ →L[ℝ] ℍ[ℝ]
  /-- The coefficient of the derivative in the time. -/
  factor : Fin g → Bool → ℂ → ℂ
  /-- The term of order zero. -/
  term : Fin g → Bool → ℂ → ℂ →L[ℝ] ℂ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Functions on the strip `[0, 1] × ℝ` off the set `Z` are normal fields `L₀` along the curve, with
the potential `S`, as in `IsStripLift`. Near the edges and behind them there are the sheets `X` with
the walls `m`, `c`, and the fields agree. -/
structure EdgeSheets.IsAtlas (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y))
    (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (K r ℓ : ℝ) (Z : Set ℂ)
    (p q : Fin g → Bool → ℝ) (π₀ : ℝ × Y → ℂ)
    (L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g))
    (m c : Fin g → ℝ × ℝ →ᵇ ℝ) (X : EdgeSheets Y g) : Prop where
  exists_isStripLift : ∃ K', IsStripLift he u v Ω σ P B d foot K'
    (fun _ => {z | z ∉ Z ∧ z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)}) π₀ L₀ L₀'
    (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) (fun _ => .id ℝ _)
    (fun z => S (z.re, z.im))
  integral_le {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : IsPlaneTest {z | z ∉ Z ∧ z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)} a) :
    ∫ z, ‖a z‖ ^ 2 ≤ K * curveIntegral e σ foot (fun t y => ‖L₀ (t, y) (a (π₀ (t, y)))‖ ^ 2) ∧
      curveIntegral e σ foot (fun t y => ‖L₀' (t, y) (a (π₀ (t, y)))‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2
  exists_isCurveChart (i : Fin g) (s : Bool) : ∃ U, sheetPart r ℓ q i s ⊆ U ∧
    IsCurveChart he u v σ P B d foot K U (X.point i s) (X.field i s) (X.value i s)
      (fun _ => .mul ℝ ℂ (-I)) (fun z => .mul ℝ ℂ (X.factor i s z)) (X.term i s)
  continuousOn (i : Fin g) (s : Bool) : ContinuousOn (X.point i s) (sheetPart r ℓ q i s) ∧
    ContinuousOn (X.factor i s) (sheetPart r ℓ q i s) ∧
      ContinuousOn (X.term i s) (sheetPart r ℓ q i s)
  mem_interior (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s) :
    X.point i s z ∈ interior Ω ∧ σ (X.point i s z).1 (X.point i s z).2 = 0
  eq_of_eq (i i' : Fin g) (s s' : Bool) (z z' : ℂ) (hz : z ∈ sheetPart r ℓ q i s)
    (hz' : z' ∈ sheetPart r ℓ q i' s') (h : X.point i s z = X.point i' s' z') :
    i = i' ∧ s = s' ∧ z = z'
  page (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s) (h : z.re ∈ Ioo 0 1) :
    π₀ (X.point i s z) = z ∧ ∀ b : EuclideanSpace ℂ (Fin g),
      L₀ (X.point i s z) b = X.field i s z (b i) ∧ L₀' (X.point i s z) b = X.value i s z (b i)
  notMem (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s) (h : z.re ∉ Ioo 0 1) :
    (π₀ (X.point i s z)).re ∉ Ioo 0 1
  exists_point (i : Fin g) (s : Bool) (t : ℝ) (y : Y) (h0 : σ t y = 0)
    (h : π₀ (t, y) ∈ sheetPart r ℓ q i s) (h' : (π₀ (t, y)).re ∈ Ioo 0 1) :
    ∃ j, X.point j s (π₀ (t, y)) = (t, y)
  term_eq (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s) (h : z.re ∈ Icc 0 1) :
    X.factor i s z = 1 ∧ ∀ b : EuclideanSpace ℂ (Fin g), X.term i s z (b i) = S (z.re, z.im) b i
  norm_sub_le (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s) (h : z.re ∉ Icc 0 1) :
    ‖X.factor i s z - 1‖ ≤ 1 / 8 ∧ ∀ b : EuclideanSpace ℂ (Fin g),
      ‖X.term i s z (b i) - wallField m c (z.re, z.im) b i‖ ≤ K * ‖b i‖ ∧
      (z.re ∉ Icc (p i false) (p i true) →
        X.factor i s z = 1 ∧ X.term i s z (b i) = wallField m c (z.re, z.im) b i)

/-- The places of the points of the curve and the fields of functions on the wide strip: over the
pages they are those of `L₀`, and behind the edges those of the sheets. Elsewhere they vanish. -/
structure EdgeSheets.IsJoined (r ℓ : ℝ) (q : Fin g → Bool → ℝ) (π₀ : ℝ × Y → ℂ)
    (L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (π : ℝ × Y → ℂ)
    (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (X : EdgeSheets Y g) : Prop where
  page (x : ℝ × Y) (h : (π₀ x).re ∈ Ioo 0 1) : π x = π₀ x ∧ L x = L₀ x ∧ L' x = L₀' x
  sheet (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s) : π (X.point i s z) = z ∧
    ∀ b, L (X.point i s z) b = X.field i s z (b i) ∧ L' (X.point i s z) b = X.value i s z (b i)
  cases (x : ℝ × Y) : (π₀ x).re ∈ Ioo 0 1 ∨
    (∃ i s, ∃ z ∈ sheetPart r ℓ q i s, z.re ∉ Ioo 0 1 ∧ X.point i s z = x) ∨
      (π x).re ∉ Icc 0 1 ∧ (∀ i s, π x ∉ sheetPart r ℓ q i s) ∧ L x = 0 ∧ L' x = 0

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {K r ℓ : ℝ} {Z : Set ℂ} {p q : Fin g → Bool → ℝ} {π₀ π : ℝ × Y → ℂ}
  {L₀ L₀' L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {m c : Fin g → ℝ × ℝ →ᵇ ℝ} {X : EdgeSheets Y g}

/-- The fields over the pages and those of the sheets are one map. -/
theorem EdgeSheets.IsAtlas.exists_isJoined
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c) :
    ∃ (π : ℝ × Y → ℂ) (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]),
      X.IsJoined r ℓ q π₀ L₀ L₀' π L L' := by
  have key (x : ℝ × Y) : ∃ (w : ℂ) (Λ Λ' : EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]),
      ((π₀ x).re ∈ Ioo 0 1 → w = π₀ x ∧ Λ = L₀ x ∧ Λ' = L₀' x) ∧
      (∀ i s, ∀ z ∈ sheetPart r ℓ q i s, X.point i s z = x →
        w = z ∧ ∀ b, Λ b = X.field i s z (b i) ∧ Λ' b = X.value i s z (b i)) ∧
      ((π₀ x).re ∈ Ioo 0 1 ∨
        (∃ i s, ∃ z ∈ sheetPart r ℓ q i s, z.re ∉ Ioo 0 1 ∧ X.point i s z = x) ∨
          w.re ∉ Icc 0 1 ∧ (∀ i s, w ∉ sheetPart r ℓ q i s) ∧ Λ = 0 ∧ Λ' = 0) := by
    by_cases h1 : (π₀ x).re ∈ Ioo 0 1
    · refine ⟨π₀ x, L₀ x, L₀' x, fun _ => ⟨rfl, rfl, rfl⟩, ?_, .inl h1⟩
      rintro i s z hz rfl
      exact h.page i s z hz (by_contra fun h2 => h.notMem i s z hz h2 h1)
    by_cases h2 : ∃ i s, ∃ z ∈ sheetPart r ℓ q i s, X.point i s z = x
    · obtain ⟨i, s, z, hz, rfl⟩ := h2
      refine ⟨z, (X.field i s z).comp ((EuclideanSpace.proj i).restrictScalars ℝ),
        (X.value i s z).comp ((EuclideanSpace.proj i).restrictScalars ℝ), fun h3 => absurd h3 h1,
          fun i' s' z' hz' h3 => ?_, .inr (.inl ⟨i, s, z, hz, fun h3 => h1 ?_, rfl⟩)⟩
      · obtain ⟨rfl, rfl, rfl⟩ := h.eq_of_eq i' i s' s z' z hz' hz h3
        exact ⟨rfl, fun b => ⟨rfl, rfl⟩⟩
      · rwa [(h.page i s z hz h3).1]
    · have h3 (i : Fin g) : |q i true + r| ≤ ∑ i, |q i true + r| :=
        Finset.single_le_sum (f := fun i => |q i true + r|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)
      have h4 : 0 ≤ ∑ i, |q i true + r| := Finset.sum_nonneg fun i _ => abs_nonneg _
      refine ⟨((2 + |ℓ| + ∑ i, |q i true + r| : ℝ) : ℂ), 0, 0, fun h3 => absurd h3 h1,
        fun i s z hz h5 => absurd ⟨i, s, z, hz, h5⟩ h2,
          .inr (.inr ⟨fun h5 => ?_, fun i s => ?_, rfl, rfl⟩)⟩
      · rw [ofReal_re] at h5
        linarith [h5.2, abs_nonneg ℓ]
      · cases s <;> simp only [sheetPart, mem_ofPred_eq, ofReal_re, if_true, Bool.false_eq_true,
          if_false] <;> intro h5
        · linarith [h5.2, le_abs_self ℓ]
        · linarith [h5.2, abs_nonneg ℓ, le_abs_self (q i true + r), h3 i]
  choose π L L' h1 h2 h3 using key
  exact ⟨π, L, L', h1, fun i s z hz => h2 _ i s z hz rfl, h3⟩

/-- Cut-off functions for the parts of a wide strip. The squares have the sum one. -/
private theorem exists_stripCutoffs {ℓ : ℝ} (hℓ : ℓ ∈ Ioc 0 (1 / 2)) : ∃ χ : Option Bool → ℂ → ℝ,
    (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ z, ∑ n, χ n z ^ 2 = 1) ∧
      tsupport (χ none) ⊆ {z | z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)} ∧
      tsupport (χ (some false)) ⊆ {z | z.re < ℓ} ∧
      tsupport (χ (some true)) ⊆ {z | 1 - ℓ < z.re} := by
  obtain ⟨hℓ0, hℓ1⟩ := hℓ
  obtain ⟨θ, hθ, h0, h1⟩ : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x ≤ 5 * ℓ / 8, Real.sin (θ x) = 0) ∧
      ∀ x, 7 * ℓ / 8 ≤ x → Real.cos (θ x) = 0 := by
    refine ⟨fun x => Real.pi / 2 * Real.smoothTransition ((x - 5 * ℓ / 8) / (ℓ / 4)),
      contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)), fun x hx => ?_, fun x hx => ?_⟩
    · beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)), mul_zero, Real.sin_zero]
    · beta_reduce
      rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith)),
        mul_one, Real.cos_pi_div_two]
  have hre : ContDiff ℝ ∞ fun z : ℂ => θ z.re := hθ.comp reCLM.contDiff
  have hre' : ContDiff ℝ ∞ fun z : ℂ => θ (1 - z.re) := hθ.comp (contDiff_const.sub reCLM.contDiff)
  have hcl {f : ℂ → ℝ} {T : Set ℝ} (hT : IsClosed T) (h2 : ∀ z, f z ≠ 0 → z.re ∈ T) {z : ℂ}
      (hz : z ∈ tsupport f) : z.re ∈ T :=
    closure_minimal (s := Function.support f) h2 (hT.preimage continuous_re) hz
  refine ⟨fun n z => n.elim (Real.sin (θ z.re) * Real.sin (θ (1 - z.re))) fun s =>
    if s then Real.cos (θ (1 - z.re)) else Real.cos (θ z.re), ?_, fun z => ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | _)
    · exact (Real.contDiff_sin.comp hre).mul (Real.contDiff_sin.comp hre')
    · exact Real.contDiff_cos.comp hre
    · exact Real.contDiff_cos.comp hre'
  · have h2 : Real.cos (θ z.re) * Real.cos (θ (1 - z.re)) = 0 := by
      rcases le_total (7 * ℓ / 8) z.re with h | h
      · rw [h1 _ h, zero_mul]
      · rw [h1 (1 - z.re) (by linarith), mul_zero]
    simp only [Fintype.sum_option, Fintype.sum_bool, Option.elim, if_true, Bool.false_eq_true,
      if_false]
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
    linear_combination (Real.cos (θ z.re) * Real.cos (θ (1 - z.re))) * h2
  · intro z hz
    have h2 := hcl (T := Icc (5 * ℓ / 8) (1 - 5 * ℓ / 8)) isClosed_Icc (fun z hz => ?_) hz
    · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · by_contra h2
      rcases lt_or_ge z.re (5 * ℓ / 8) with h3 | h3
      · exact hz (by simp only [Option.elim, h0 _ h3.le, zero_mul])
      · exact hz (by simp only [Option.elim, h0 (1 - z.re) (by
          by_contra h4
          exact h2 ⟨h3, by linarith⟩), mul_zero])
  · intro z hz
    have h2 := hcl (T := Iic (7 * ℓ / 8)) isClosed_Iic (fun z hz => ?_) hz
    · exact (show z.re ≤ 7 * ℓ / 8 from h2).trans_lt (by linarith)
    · by_contra h2
      exact hz (h1 _ (not_le.1 h2).le)
  · intro z hz
    have h2 := hcl (T := Ici (1 - 7 * ℓ / 8)) isClosed_Ici (fun z hz => ?_) hz
    · exact (show 1 - ℓ < 1 - 7 * ℓ / 8 by linarith).trans_le h2
    · by_contra h2
      exact hz (h1 _ (by linarith [not_le.1 (mt mem_Ici.2 h2)]))

/-- Coefficients on the wide strip. -/
private structure EdgeSheets.AreCoefficients (r ℓ : ℝ) (q : Fin g → Bool → ℝ)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g))
    (m c : Fin g → ℝ × ℝ →ᵇ ℝ) (X : EdgeSheets Y g)
    (A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) : Prop where
  page (z : ℂ) (h : z.re ∈ Icc 0 1) : A z = .id ℝ _ ∧ C z = S (z.re, z.im)
  sheet (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s)
    (b : EuclideanSpace ℂ (Fin g)) : A z b i = X.factor i s z * b i ∧ C z b i = X.term i s z (b i)
  behind (z : ℂ) (i : Fin g) (h : z.re ∉ Icc 0 1) (hz : ∀ s, z ∉ sheetPart r ℓ q i s)
    (b : EuclideanSpace ℂ (Fin g)) : A z b i = b i ∧ C z b i = wallField m c (z.re, z.im) b i

private theorem EdgeSheets.IsAtlas.exists_areCoefficients
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c) (hℓ : ℓ ≤ 1 / 2) :
    ∃ A C, X.AreCoefficients r ℓ q S m c A C := by
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
  let pr (i : Fin g) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
  have key (z : ℂ) : ∃ A C : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
      (z.re ∈ Icc 0 1 → A = .id ℝ _ ∧ C = S (z.re, z.im)) ∧
      (∀ i s, z ∈ sheetPart r ℓ q i s → ∀ b : EuclideanSpace ℂ (Fin g),
        A b i = X.factor i s z * b i ∧ C b i = X.term i s z (b i)) ∧
      ∀ i, z.re ∉ Icc 0 1 → (∀ s, z ∉ sheetPart r ℓ q i s) → ∀ b : EuclideanSpace ℂ (Fin g),
        A b i = b i ∧ C b i = wallField m c (z.re, z.im) b i := by
    by_cases hz : z.re ∈ Icc 0 1
    · refine ⟨.id ℝ _, S (z.re, z.im), fun _ => ⟨rfl, rfl⟩, fun i s hs b => ?_,
        fun i h => absurd hz h⟩
      obtain ⟨h1, h2⟩ := h.term_eq i s z hs hz
      rw [h1, one_mul, h2]
      exact ⟨rfl, rfl⟩
    · have h1 (i : Fin g) : ∃ α γ : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ,
          (∀ s, z ∈ sheetPart r ℓ q i s → ∀ b : EuclideanSpace ℂ (Fin g),
            α b = X.factor i s z * b i ∧ γ b = X.term i s z (b i)) ∧
          ((∀ s, z ∉ sheetPart r ℓ q i s) → ∀ b : EuclideanSpace ℂ (Fin g),
            α b = b i ∧ γ b = wallField m c (z.re, z.im) b i) := by
        by_cases hs : ∃ s, z ∈ sheetPart r ℓ q i s
        · obtain ⟨s, hs⟩ := hs
          refine ⟨(ContinuousLinearMap.mul ℝ ℂ (X.factor i s z)).comp (pr i),
            (X.term i s z).comp (pr i), fun s' hs' b => ?_, fun h => absurd hs (h s)⟩
          obtain rfl := eq_of_mem_sheetPart hℓ hs hs'
          exact ⟨rfl, rfl⟩
        · exact ⟨pr i, (pr i).comp (wallField m c (z.re, z.im)),
            fun s hs' => absurd ⟨s, hs'⟩ hs, fun _ _ => ⟨rfl, rfl⟩⟩
      choose α γ h1 h2 using h1
      exact ⟨e.symm.toContinuousLinearMap.comp (.pi α), e.symm.toContinuousLinearMap.comp (.pi γ),
        fun h => absurd h hz, fun i s hs b => h1 i s hs b, fun i _ hs b => h2 i hs b⟩
  choose A C h1 h2 h3 using key
  exact ⟨A, C, h1, fun i s z hz b => h2 z i s hz b, fun z i h hz b => h3 z i h hz b⟩

variable {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- The sheets at one edge. -/
private theorem EdgeSheets.IsAtlas.isStripLift_sheet [T2Space Y] [CompactSpace Y]
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' π L L') (hA : X.AreCoefficients r ℓ q S m c A C)
    (hℓ : ℓ ≤ 1 / 2) (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) (s : Bool) :
    IsStripLift he u v Ω σ P B d foot K (fun i => sheetPart r ℓ q i s) π L L'
        (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) A C ∧
      ∀ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (sheetPart r ℓ q i s) fun z => a z i) →
        ∫ z, ‖a z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2 := by
  choose U hU hF using fun i => h.exists_isCurveChart i s
  refine hS.isStripLift hF hU (fun i => (h.continuousOn i s).1) (fun i z hz =>
    ⟨(h.mem_interior i s z hz).1, (h.mem_interior i s z hz).2, (hj.sheet i s z hz).1⟩)
    (fun i j z hz hz' => (h.eq_of_eq i j s s z z hz.1 hz.2 hz').1) (fun i t y h0 hi => ?_)
    (fun i z hz => (hj.sheet i s z hz).2) fun i z hz b => ⟨?_, hA.sheet i s z hz b⟩
  · obtain h1 | ⟨j, s', z, hz, h1, h2⟩ | ⟨-, h1, -⟩ := hj.cases (t, y)
    · rw [(hj.page _ h1).1] at hi ⊢
      obtain ⟨j, hj⟩ := h.exists_point i s t y h0 hi h1
      refine ⟨j, ?_, hj⟩
      have h2 := hq i
      have h3 := hq j
      cases s <;> simp only [sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
        if_false] at hi ⊢
      · exact ⟨by linarith [h1.1], hi.2⟩
      · exact ⟨hi.1, by linarith [h1.2]⟩
    · have h3 := (hj.sheet j s' z hz).1
      rw [h2] at h3
      rw [h3] at hi ⊢
      obtain rfl := eq_of_mem_sheetPart hℓ hi hz
      exact ⟨j, hz, h2⟩
    · exact absurd hi (h1 i s)
  · simp

/-- The pages. -/
private theorem EdgeSheets.IsAtlas.exists_isStripLift_page
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' π L L') (hA : X.AreCoefficients r ℓ q S m c A C)
    (hℓ : 0 < ℓ) : ∃ K', IsStripLift he u v Ω σ P B d foot K'
      (fun _ => {z | z ∉ Z ∧ z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)}) π L L'
        (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) A C := by
  have h0 {z : ℂ} (hz : z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)) : z.re ∈ Ioo 0 1 :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨K', hK'⟩ := h.exists_isStripLift
  refine ⟨K', hK'.congr hS.isRetraction (fun _ => subset_rfl) (fun i t y _ hi => ?_)
    fun i z hz => ⟨rfl, hA.page z (Ioo_subset_Icc_self (h0 hz.2))⟩⟩
  rcases hi with hi | hi
  · exact hj.page _ (h0 hi.2)
  · obtain h1 | ⟨j, s', z, hz, h1, h2⟩ | ⟨h1, -⟩ := hj.cases (t, y)
    · exact hj.page _ h1
    · have h3 := (hj.sheet j s' z hz).1
      rw [h2] at h3
      exact absurd (h0 hi.2) (h3 ▸ h1)
    · exact absurd (Ioo_subset_Icc_self (h0 hi.2)) h1

/-- A larger bound. -/
private theorem isStripLift_of_le {K' : ℝ} {W : Fin g → Set ℂ}
    {A' : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) (hK : K ≤ K') :
    IsStripLift he u v Ω σ P B d foot K' W π L L' A A' C :=
  { h with
    curveIntegral_le := fun φ hφ a ha hL => (h.curveIntegral_le φ hφ a ha hL).trans
      (mul_le_mul_of_nonneg_right hK (integral_nonneg fun _ => sq_nonneg _)) }

/-- The parts of a wide strip. -/
private def widePart (r ℓ : ℝ) (Z : Set ℂ) (q : Fin g → Bool → ℝ) (n : Option Bool) (i : Fin g) :
    Set ℂ :=
  n.elim {z | z ∉ Z ∧ z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)} (sheetPart r ℓ q i)

/-- The functions on the wide strip. -/
private theorem EdgeSheets.IsAtlas.exists_isStripLift_wide [T2Space Y] [CompactSpace Y]
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' π L L') (hA : X.AreCoefficients r ℓ q S m c A C)
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    (hZ : IsClosed Z) : ∃ K', IsStripLift he u v Ω σ P B d foot K' (stripPart r Z q) π L L'
        (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) A C := by
  obtain ⟨K₁, hK₁⟩ := h.exists_isStripLift_page hS hj hA hℓ.1
  have h1 := h.isStripLift_sheet hS hj hA hℓ.2 hr hq
  have h2 (n : Option Bool) : IsStripLift he u v Ω σ P B d foot (max |K₁| |K|) (widePart r ℓ Z q n)
      π L L' (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) A C := by
    cases n with
    | none => exact isStripLift_of_le hK₁ ((le_abs_self K₁).trans (le_max_left _ _))
    | some s => exact isStripLift_of_le (h1 s).1 ((le_abs_self K).trans (le_max_right _ _))
  refine ⟨_, (hS.isStripLift_iUnion (by positivity) (fun n i => ?_) h2).congr hS.isRetraction
    (fun i z hz => ?_) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  · cases n with
    | none => exact hZ.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re)
    | some s => exact isOpen_sheetPart r ℓ q i s
  · rw [mem_iUnion]
    rcases le_or_gt z.re (ℓ / 2) with h3 | h3
    · exact ⟨some false, hz.2.1, by linarith [hℓ.1]⟩
    · rcases lt_or_ge z.re (1 - ℓ / 2) with h4 | h4
      · exact ⟨none, hz.1, h3, h4⟩
      · exact ⟨some true, by linarith [hℓ.1], hz.2.2⟩

/-- The norms of fields and values. -/
private theorem curveIntegral_le_of_isStripLift [T2Space Y] [CompactSpace Y]
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {W : Fin g → Set ℂ}
    {A' : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) :
    curveIntegral e σ foot (fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2 ∧
      curveIntegral e σ foot (fun t y => ‖L' (t, y) (a (π (t, y)))‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2 := by
  obtain ⟨η, w', h1, -, -, h2, -⟩ := h.exists_field a ha
  obtain ⟨w, h3, -, h4, -⟩ := h.exists_conormal a ha
  have h5 := h.curveIntegral_le η h1.1.continuous a ha (.inl fun t y h0 => (h2 t y h0).1)
  have h6 := h.curveIntegral_le w h3.1.continuous a ha (.inr h4)
  refine ⟨(hS.curveIntegral_congr fun t y h0 => ?_).trans_le h5,
    (hS.curveIntegral_congr fun t y h0 => ?_).trans_le h6⟩
  · rw [(h2 t y h0).1]
  · rw [h4 t y h0]

/-- Norms and cut-off functions: if the squares of the functions `χ n` have the sum one, the squares
of the norms of the parts `χ n a` of a field have the sum of the whole. -/
private theorem IsStripLift.curveIntegral_eq_sum_smul [T2Space Y] [CompactSpace Y]
    {W : Fin g → Set ℂ} {A' : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {ι : Type} [Fintype ι] {χ : ι → ℂ → ℝ}
    (hχ : ∀ n, ContDiff ℝ ∞ (χ n)) (hχ1 : ∀ z, ∑ n, χ n z ^ 2 = 1)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) :
    ∫ z, ‖a z‖ ^ 2 = ∑ n, ∫ z, ‖χ n z • a z‖ ^ 2 ∧
      curveIntegral e σ foot (fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2) =
        ∑ n, curveIntegral e σ foot
          (fun t y => ‖L (t, y) (χ n (π (t, y)) • a (π (t, y)))‖ ^ 2) ∧
      curveIntegral e σ foot (fun t y => ‖L' (t, y) (a (π (t, y)))‖ ^ 2) =
        ∑ n, curveIntegral e σ foot
          (fun t y => ‖L' (t, y) (χ n (π (t, y)) • a (π (t, y)))‖ ^ 2) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hb (n : ι) (i : Fin g) : IsPlaneTest (W i) fun z => (χ n z • a z) i := by
    change IsPlaneTest (W i) fun z => χ n z • a z i
    exact ⟨(hχ n).smul (ha i).contDiff, (ha i).hasCompactSupport.mono fun z hz (h0 : a z i = 0) =>
      hz (show χ n z • a z i = 0 by rw [h0, smul_zero]),
        (tsupport_smul_subset_right (χ n) fun z => a z i).trans (ha i).tsupport_subset⟩
  have hb' (n : ι) : IsPlaneTest (⋃ i, W i) fun z => χ n z • a z :=
    isPlaneTest_of_components (hb n)
  have hsum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : EuclideanSpace ℂ (Fin g) →L[ℝ] F) (z : ℂ) :
      ‖T (a z)‖ ^ 2 = ∑ n, ‖T (χ n z • a z)‖ ^ 2 := by
    simp only [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, hχ1,
      one_mul]
  have key (Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (hΛ : Λ = L ∨ Λ = L') :
      curveIntegral e σ foot (fun t y => ‖Λ (t, y) (a (π (t, y)))‖ ^ 2) =
        ∑ n, curveIntegral e σ foot
          (fun t y => ‖Λ (t, y) (χ n (π (t, y)) • a (π (t, y)))‖ ^ 2) := by
    choose f hf hfb hfs using fun n => h.exists_isTestField hΛ (hb n)
    have hZ (n : ι) : ∃ Z : Set (ℝ × Y), IsClosed Z ∧ Z ⊆ Ω ∧
        ∀ t y, σ t y = 0 → f n t y ≠ 0 → (t, y) ∈ Z := by
      refine ⟨{p : ℝ × Y | σ p.1 p.2 = 0} ∩
        tsupport fun p : ℝ × Y => spread σ d foot (f n) p.1 p.2,
        (isClosed_eq hS.isNormalSection.contMDiff.continuous continuous_const).inter
          (isClosed_tsupport _), fun p hp => ?_, fun t y h0 h' => ⟨h0, subset_tsupport _ fun h4 =>
            h' ((spread_of_eq_zero hS.isRetraction h0).symm.trans h4)⟩⟩
      have h3 := (hfs n {p | ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport fun z => χ n z • a z}
        fun p _ hp' _ => hp').2.2 hp.2 (by
          rw [show σ p.1 p.2 = 0 from hp.1, norm_zero]
          exact hS.isRetraction.pos)
      rw [hS.isRetraction.eq_self p hp.1] at h3
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hb' n).tsupport_subset h3)
      exact interior_subset (h.mem_interior j p.1 p.2 hp.1 hj)
    choose Z hZ1 hZ2 hZ3 using hZ
    refine (curveIntegral_eq_sum hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection
      hS.isRetraction hS.exists_norm_le hS.exists_norm_pathDerivs_le
      (f := fun n t y => ‖f n t y‖ ^ 2) (fun n => (hf n).1.continuous.norm.pow 2)
      (fun n => (hf n).2.1.mono fun p hp hp' => hp (by simp [hp'])) (fun n t y => sq_nonneg _)
      (fun n => (closure_minimal (fun p hp => hZ3 n p.1 p.2 hp.1 fun h => hp.2 (by simp [h]))
        (hZ1 n)).trans (hZ2 n)) fun t y h0 => ?_).trans
          (Finset.sum_congr rfl fun n _ => hS.curveIntegral_congr fun t y h0 => ?_)
    · exact (hsum (Λ (t, y)) (π (t, y))).trans (Finset.sum_congr rfl fun n _ =>
        (congrArg (fun x : ℍ[ℝ] => ‖x‖ ^ 2) (hfb n t y h0)).symm)
    · exact congrArg (fun x : ℍ[ℝ] => ‖x‖ ^ 2) (hfb n t y h0)
  refine ⟨?_, key L (.inl rfl), key L' (.inr rfl)⟩
  have hi (n : ι) : Integrable fun z => ‖χ n z • a z‖ ^ 2 :=
    ((hb' n).contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hb' n).hasCompactSupport.mono fun z hz hz' => hz (show ‖χ n z • a z‖ ^ 2 = 0 by
        rw [show χ n z • a z = 0 from hz', norm_zero, zero_pow two_ne_zero]))
  have h1 : (fun z => ‖a z‖ ^ 2) = fun z => ∑ n, ‖χ n z • a z‖ ^ 2 :=
    funext fun z => hsum (F := EuclideanSpace ℂ (Fin g)) (.id ℝ _) z
  rw [h1, integral_finsetSum _ fun n _ => hi n]

/-- Norms of smooth functions on the wide strip. -/
private theorem EdgeSheets.IsAtlas.integral_le_wide [T2Space Y] [CompactSpace Y]
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' π L L') (hA : X.AreCoefficients r ℓ q S m c A C)
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    (hZ : IsClosed Z) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (stripPart r Z q i) fun z => a z i) :
    ∫ z, ‖a z‖ ^ 2 ≤ K * curveIntegral e σ foot (fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2) ∧
      curveIntegral e σ foot (fun t y => ‖L' (t, y) (a (π (t, y)))‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2 ∧
      ((∀ z : ℂ, z.re ∈ Icc (ℓ / 4) (1 - ℓ / 4) → a z = 0) → curveIntegral e σ foot
        (fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨K', hK'⟩ := h.exists_isStripLift_wide hS hj hA hℓ hr hq hZ
  have hs := h.isStripLift_sheet hS hj hA hℓ.2 hr hq
  obtain ⟨χ, hχ, hχ1, k0, k1, k2⟩ := exists_stripCutoffs hℓ
  obtain ⟨b, hb⟩ : ∃ b : Option Bool → ℂ → EuclideanSpace ℂ (Fin g), ∀ n z, b n z = χ n z • a z :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := hK'.curveIntegral_eq_sum_smul hS hχ hχ1 ha
  simp only [← hb] at h1 h2 h3
  -- the parts
  have hbt (n : Option Bool) (i : Fin g) : IsPlaneTest (widePart r ℓ Z q n i) fun z => b n z i := by
    rw [show (fun z => b n z i) = fun z => χ n z • a z i from funext fun z => by rw [hb]; rfl]
    refine ⟨(hχ n).smul (ha i).contDiff, (ha i).hasCompactSupport.mono fun z hz (h0 : a z i = 0) =>
      hz (show χ n z • a z i = 0 by rw [h0, smul_zero]), fun z hz => ?_⟩
    have h4 := (ha i).tsupport_subset (tsupport_smul_subset_right (χ n) (fun z => a z i) hz)
    have h5 := tsupport_smul_subset_left (χ n) (fun z => a z i) hz
    rcases n with _ | _ | _
    · exact ⟨h4.1, k0 h5⟩
    · exact ⟨h4.2.1, k1 h5⟩
    · exact ⟨k2 h5, h4.2.2⟩
  have hb0 (z : ℂ) (hz : z.re ∉ Ioo (ℓ / 2) (1 - ℓ / 2)) : b none z = 0 := by
    rw [hb, image_eq_zero_of_notMem_tsupport fun h => hz (k0 h), zero_smul]
  have h0 {x : ℝ} (hx : x ∉ Ioo 0 1) : x ∉ Ioo (ℓ / 2) (1 - ℓ / 2) := fun h =>
    hx ⟨by linarith [h.1, hℓ.1], by linarith [h.2, hℓ.1]⟩
  have hpage (x : ℝ × Y) : L x (b none (π x)) = L₀ x (b none (π₀ x)) ∧
      L' x (b none (π x)) = L₀' x (b none (π₀ x)) := by
    by_cases h4 : (π₀ x).re ∈ Ioo 0 1
    · obtain ⟨h5, h6, h7⟩ := hj.page x h4
      rw [h5, h6, h7]
      exact ⟨rfl, rfl⟩
    · have h5 : (π x).re ∉ Ioo 0 1 := by
        obtain h5 | ⟨i, s, z, hz, h5, rfl⟩ | ⟨h5, -⟩ := hj.cases x
        · exact absurd h5 h4
        · rwa [(hj.sheet i s z hz).1]
        · exact fun h6 => h5 (Ioo_subset_Icc_self h6)
      simp [hb0 _ (h0 h4), hb0 _ (h0 h5)]
  have hn := h.integral_le (a := b none)
    ⟨(isPlaneTest_of_components (hbt none)).contDiff,
      (isPlaneTest_of_components (hbt none)).hasCompactSupport,
      (isPlaneTest_of_components (hbt none)).tsupport_subset.trans
        (iUnion_subset fun _ => subset_rfl)⟩
  have hnorm (n : Option Bool) : ∫ z, ‖b n z‖ ^ 2 ≤ K * curveIntegral e σ foot (fun t y =>
        ‖L (t, y) (b n (π (t, y)))‖ ^ 2) ∧
      curveIntegral e σ foot (fun t y => ‖L' (t, y) (b n (π (t, y)))‖ ^ 2) ≤
        K * ∫ z, ‖b n z‖ ^ 2 := by
    cases n with
    | none => simpa only [hpage] using hn
    | some s => exact ⟨(hs s).2 _ (hbt (some s)), (curveIntegral_le_of_isStripLift hS (hs s).1
        (hbt (some s))).2⟩
  refine ⟨?_, ?_, fun h4 => ?_⟩
  · rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (hnorm n).1
  · rw [h1, h3, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (hnorm n).2
  · rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    cases n with
    | none =>
      have h5 : b none = 0 := funext fun z => by
        by_cases h6 : z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)
        · rw [hb, h4 z ⟨by linarith [h6.1, hℓ.1],
            by linarith [h6.2, hℓ.1]⟩, smul_zero]
          rfl
        · exact hb0 z h6
      simpa [h5] using hn.2
    | some s => exact (curveIntegral_le_of_isStripLift hS (hs s).1 (hbt (some s))).1

/-- **Pages and sheets as a wide strip.** -/
theorem EdgeSheets.IsAtlas.exists_isWideLift [T2Space Y] [CompactSpace Y]
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' π L L') (hK : 0 ≤ K) (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hr : 0 < r)
    (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) (hZ : IsClosed Z) :
    ∃ A C, IsWideLift r (ℓ / 4) Z p q he u v Ω σ P B d foot K π L L' S m c A C := by
  obtain ⟨A, C, hA⟩ := h.exists_areCoefficients hℓ.2
  have hL := h.exists_isStripLift_wide hS hj hA hℓ hr hq hZ
  have hW (i : Fin g) : IsOpen (stripPart r Z q i) :=
    hZ.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re)
  have hnorm {a : ℂ → EuclideanSpace ℂ (Fin g)}
      (ha : ∀ i, IsPlaneTest (stripPart r Z q i) fun z => a z i) :=
    h.integral_le_wide hS hj hA hℓ hr hq hZ ha
  obtain ⟨K', hK'⟩ := hL
  refine ⟨A, C, ⟨K', hK'⟩, fun {a} ha hac haW => ?_, fun {a} ha hac haW => ?_,
    fun {a} ha hac haW h0 => ?_, fun b j => ?_, fun {z} hz b => ?_, fun {z} hz j b => ?_,
      fun {t y} h0 {i} hi hz => ?_⟩
  · obtain ⟨b, h1, h2, h3, h4, h5⟩ := hK'.exists_tendsto hS hW ha hac haW
    exact le_of_tendsto_of_tendsto' h3 (h4.const_mul K) fun n => (hnorm (h1 n)).1
  · obtain ⟨b, h1, h2, h3, h4, h5⟩ := hK'.exists_tendsto hS hW ha hac haW
    exact le_of_tendsto_of_tendsto' h5 (h3.const_mul K) fun n => (hnorm (h1 n)).2.1
  · obtain ⟨b, h1, h2, h3, h4, h5⟩ := hK'.exists_tendsto hS hW ha hac haW
    exact le_of_tendsto_of_tendsto' h4 (h3.const_mul K) fun n => (hnorm (h1 n)).2.2 fun z hz =>
      h2 n z (h0 z hz)
  · have key (z : ℂ) (hz : z ∈ stripPart r Z q j) :
        ContinuousAt (fun z => A z b j) z ∧ ContinuousAt (fun z => C z b j) z := by
      by_cases h1 : z.re ∈ Ioo 0 1
      · have h2 : ∀ᶠ x in 𝓝 z, A x b j = b j ∧ C x b j = S (x.re, x.im) b j := by
          filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds h1] with x hx
          obtain ⟨h2, h3⟩ := hA.page x (Ioo_subset_Icc_self hx)
          rw [h2, h3]
          exact ⟨rfl, rfl⟩
        refine ⟨continuousAt_const.congr (h2.mono fun x hx => hx.1.symm),
          ContinuousAt.congr ?_ (h2.mono fun x hx => hx.2.symm)⟩
        exact ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp ((S.continuous.comp
          (by fun_prop : Continuous fun x : ℂ => (x.re, x.im))).clm_apply
            continuous_const)).continuousAt
      · obtain ⟨s, hs⟩ : ∃ s, z ∈ sheetPart r ℓ q j s := by
          rcases not_and_or.1 h1 with h2 | h2
          · exact ⟨false, hz.2.1, by linarith [hℓ.1]⟩
          · exact ⟨true, by linarith [hℓ.1], hz.2.2⟩
        have h2 := (isOpen_sheetPart r ℓ q j s).mem_nhds hs
        obtain ⟨-, h3, h4⟩ := h.continuousOn j s
        have h5 : ∀ᶠ x in 𝓝 z, A x b j = X.factor j s x * b j ∧ C x b j = X.term j s x (b j) := by
          filter_upwards [h2] with x hx using hA.sheet j s x hx b
        exact ⟨((h3.continuousAt h2).mul continuousAt_const).congr (h5.mono fun x hx => hx.1.symm),
          ((h4.continuousAt h2).clm_apply continuousAt_const).congr (h5.mono fun x hx => hx.2.symm)⟩
    exact ⟨fun z hz => (key z hz).1.continuousWithinAt,
      fun z hz => (key z hz).2.continuousWithinAt⟩
  · obtain ⟨h1, h2⟩ := hA.page z hz
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · by_cases hs : ∃ s, z ∈ sheetPart r ℓ q j s
    · obtain ⟨s, hs⟩ := hs
      obtain ⟨h1, h2⟩ := h.norm_sub_le j s z hs hz
      obtain ⟨h3, h4⟩ := hA.sheet j s z hs b
      obtain ⟨h5, h6⟩ := h2 b
      rw [PiLp.sub_apply, PiLp.sub_apply, h3, h4, ← sub_one_mul, norm_mul]
      refine ⟨?_, h5, fun h7 => ?_⟩
      · linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (b j))]
      · obtain ⟨h8, h9⟩ := h6 h7
        rw [h8, h9, sub_self, sub_self, zero_mul]
        exact ⟨rfl, rfl⟩
    · obtain ⟨h3, h4⟩ := hA.behind z j hz (not_exists.1 hs) b
      simp only [PiLp.sub_apply, h3, h4, sub_self, norm_zero]
      exact ⟨by positivity, by positivity, fun _ => ⟨trivial, trivial⟩⟩
  · obtain h1 | ⟨j, s, x, hx, h1, h2⟩ | ⟨-, h1, -⟩ := hj.cases (t, y)
    · rw [(hj.page _ h1).1] at hz
      exact absurd (Ioo_subset_Icc_self h1) hz
    · obtain ⟨h3, h4⟩ := hj.sheet j s x hx
      rw [h2] at h3 h4
      refine ⟨j, ⟨hi.1, ?_⟩, fun a b hab => ?_⟩
      · rw [h3] at hz ⊢
        have h5 := hq j
        cases s <;> simp only [sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
          if_false] at hx
        · exact ⟨hx.1, by linarith [hx.2, hℓ.2]⟩
        · exact ⟨by linarith [hx.1, hℓ.2], hx.2⟩
      · rw [(h4 a).1, (h4 b).1, (h4 a).2, (h4 b).2, hab]
        exact ⟨rfl, rfl⟩
    · rcases not_and_or.1 hz with h2 | h2
      · exact absurd ⟨hi.2.1, by linarith [hℓ.1]⟩ (h1 i false)
      · exact absurd ⟨by linarith [hℓ.1], hi.2.2⟩ (h1 i true)

end SeibergWitten.VortexSurface
