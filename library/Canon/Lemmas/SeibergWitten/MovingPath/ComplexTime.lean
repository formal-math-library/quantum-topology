/-
Positive currents for a field with a complex time.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.MovingPath.LocalVanishing
import Canon.Lemmas.SeibergWitten.MovingPath.PositiveForm
import Canon.Lemmas.SeibergWitten.MovingPath.SlowCurrent

/-!
# Positive currents and complex times

Let a field `v` on an open set of a three-manifold have a complex time: a function `H` such that
`s + H y` is a holomorphic function of the points `(s, y)`. The imaginary part of `H` is the time on
the lines of the field. A positive current that vanishes at the first times of a set, or at the last
ones, and near the other points of the boundary of the set, vanishes in the set. This is Stokes'
theorem for a function of the time that is convex and zero at the other end of the set.

## Main definition

* `SeibergWitten.MovingPath.IsComplexTime`

## Main results

* `SeibergWitten.MovingPath.IsPositiveCurrent.smul`: currents for smaller fields.
* `SeibergWitten.MovingPath.IsComplexTime.exists_vanishesOn`: the current vanishes.
-/

open Complex Filter Manifold Matrix Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingPath

/-- Four terms that are small, compared with two squares. -/
private theorem le_of_four_terms {A B R δ c t₁ t₂ t₃ t₄ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : 1 ≤ R) (hδ : 0 < δ) (hδR : 32 * R ^ 2 * δ ≤ 1) (hc : 0 ≤ c) (hcR : 32 * R ^ 3 * c ≤ δ)
    (h₁ : |t₁| ≤ 2 * R * δ * (A * B)) (h₂ : |t₂| ≤ 4 * R ^ 2 * (δ ^ 2 * A ^ 2 + δ * (A * B)))
    (h₃ : δ * |t₃| ≤ 2 * R * c * (δ * A ^ 2 + A * B))
    (h₄ : |t₄| ≤ 4 * R ^ 3 * c * (δ ^ 2 * A ^ 2 + B ^ 2)) :
    t₂ + t₃ - t₁ - t₄ ≤ (A ^ 2 + B ^ 2) / 4 := by
  have hAB : A * B ≤ (A ^ 2 + B ^ 2) / 2 := by linarith only [sq_nonneg (A - B)]
  have hAB0 : 0 ≤ A * B := mul_nonneg hA hB
  have e0 : R * δ ≤ R ^ 2 * δ := mul_le_mul_of_nonneg_right (le_self_pow₀ hR two_ne_zero) hδ.le
  have e1 : R * δ ≤ 1 / 32 := by linarith only [e0, hδR]
  have e2 : δ ≤ 1 / 32 := (le_mul_of_one_le_left hδ.le hR).trans e1
  have e3 : R * c ≤ δ / 32 := by
    have h5 := mul_le_mul_of_nonneg_right (le_self_pow₀ hR three_ne_zero) hc
    linarith only [h5, hcR]
  have hm : 0 ≤ δ * A ^ 2 + A * B := by positivity
  have g1 : |t₁| ≤ A * B / 16 := by linarith only [h₁, mul_le_mul_of_nonneg_right e1 hAB0]
  have g2 : |t₂| ≤ (δ * A ^ 2 + A * B) / 8 := by
    linarith only [h₂, mul_le_mul_of_nonneg_right hδR hm]
  have g3 : |t₃| ≤ (δ * A ^ 2 + A * B) / 16 := by
    refine le_of_mul_le_mul_left ?_ hδ
    linarith only [h₃, mul_le_mul_of_nonneg_right e3 hm]
  have g4 : |t₄| ≤ (A ^ 2 + B ^ 2) / 256 := by
    have h5 : δ ^ 2 * A ^ 2 ≤ A ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg A) (pow_le_one₀ hδ.le (by linarith only [e2]))
    have h6 : R ^ 3 * c ≤ 1 / 1024 := by linarith only [hcR, e2]
    have h7 : 0 ≤ δ ^ 2 * A ^ 2 + B ^ 2 := by positivity
    linarith only [h₄, h5, mul_le_mul_of_nonneg_right h6 h7]
  have g5 := mul_le_mul_of_nonneg_right e2 (sq_nonneg A)
  linarith only [g1, g2, g3, g4, g5, hAB, neg_abs_le t₁, le_abs_self t₂, le_abs_self t₃,
    neg_abs_le t₄, sq_nonneg A, sq_nonneg B]

/-- The estimate at one point, for real numbers. -/
private theorem half_le_of_le {X Z V P Q y b b₁ b₂ c R : ℝ} (hR : 1 ≤ R) (hy : 0 ≤ y)
    (hV : |V - X| ≤ R * y) (hP : |P| ≤ R * y) (hQ : |Q| ≤ R * (|V| + y)) (hb : 0 ≤ b)
    (hb₂ : b ≤ b₂) (hb₁ : b₁ ^ 2 ≤ 2 * b * b₂) {δ : ℝ} (hδ : 0 < δ) (hδR : 32 * R ^ 2 * δ ≤ 1)
    (hc : 32 * R ^ 3 * |c| ≤ δ) :
    (b₂ * (X ^ 2 + Z ^ 2) + δ ^ 2 * b * y ^ 2) / 2 ≤ b₂ * (X ^ 2 + Z ^ 2) + δ ^ 2 * b * y ^ 2 +
      δ ^ 2 * b₁ * (X * P - Z * Q) + c * V * (δ ^ 2 * b * Q - b₁ * Z) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = b := ⟨√b, Real.sqrt_nonneg b, Real.sq_sqrt hb⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ r ^ 2 = b₂ :=
    ⟨√b₂, Real.sqrt_nonneg b₂, Real.sq_sqrt (hb.trans hb₂)⟩
  have hsr : s ≤ r := le_of_sq_le_sq hb₂ hr
  have hm : |b₁| ≤ 2 * s * r := by
    refine abs_le_of_sq_le_sq (hb₁.trans ?_) (by positivity)
    linarith only [mul_nonneg (sq_nonneg s) (sq_nonneg r)]
  obtain ⟨S, hS⟩ : ∃ S, S = |X| + |Z| := ⟨_, rfl⟩
  have hX : |X| ≤ S := hS ▸ le_add_of_nonneg_right (abs_nonneg Z)
  have hZ : |Z| ≤ S := hS ▸ le_add_of_nonneg_left (abs_nonneg X)
  have hS0 : 0 ≤ S := (abs_nonneg X).trans hX
  have hS2 : S ^ 2 ≤ 2 * (X ^ 2 + Z ^ 2) := by
    rw [hS, ← sq_abs X, ← sq_abs Z]
    linarith only [sq_nonneg (|X| - |Z|)]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hV' : |V| ≤ R * (S + y) := by
    linarith only [abs_sub_abs_le_abs_sub V X, hV, hX, mul_le_mul_of_nonneg_right hR hS0]
  have hQ' : |Q| ≤ 2 * R ^ 2 * (S + y) := by
    have h1 : y ≤ R * (S + y) := by
      linarith only [mul_le_mul_of_nonneg_right hR hy, mul_nonneg hR0 hS0]
    exact (hQ.trans (mul_le_mul_of_nonneg_left (add_le_add hV' h1) hR0)).trans_eq (by ring)
  have h0 := le_of_four_terms (A := r * S) (B := δ * s * y) (t₁ := δ ^ 2 * b₁ * (X * P))
    (t₂ := δ ^ 2 * b₁ * (Z * Q)) (t₃ := c * V * (b₁ * Z)) (t₄ := c * V * (δ ^ 2 * s ^ 2 * Q))
    (by positivity) (by positivity) hR hδ hδR (abs_nonneg c) hc ?_ ?_ ?_ ?_
  · linarith only [h0, mul_le_mul_of_nonneg_left hS2 (sq_nonneg r), sq_nonneg (δ * s * y)]
  · calc |δ ^ 2 * b₁ * (X * P)| = δ ^ 2 * |b₁| * (|X| * |P|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ)]
      _ ≤ δ ^ 2 * (2 * s * r) * (S * (R * y)) := by gcongr
      _ = _ := by ring
  · calc |δ ^ 2 * b₁ * (Z * Q)| = δ ^ 2 * |b₁| * (|Z| * |Q|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ)]
      _ ≤ δ ^ 2 * (2 * s * r) * (S * (2 * R ^ 2 * (S + y))) := by gcongr
      _ = 4 * R ^ 2 * (δ ^ 2 * (s * (r * S ^ 2)) + δ * ((r * S) * (δ * s * y))) := by ring
      _ ≤ 4 * R ^ 2 * (δ ^ 2 * (r * (r * S ^ 2)) + δ * ((r * S) * (δ * s * y))) := by gcongr
      _ = _ := by ring
  · calc δ * |c * V * (b₁ * Z)| = δ * (|c| * |V| * (|b₁| * |Z|)) := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ δ * (|c| * (R * (S + y)) * (2 * s * r * S)) := by gcongr
      _ = 2 * R * |c| * (δ * (s * (r * S ^ 2)) + (r * S) * (δ * s * y)) := by ring
      _ ≤ 2 * R * |c| * (δ * (r * (r * S ^ 2)) + (r * S) * (δ * s * y)) := by gcongr
      _ = _ := by ring
  · calc |c * V * (δ ^ 2 * s ^ 2 * Q)| = |c| * |V| * (δ ^ 2 * s ^ 2 * |Q|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (a := δ ^ 2 * s ^ 2) (by positivity)]
      _ ≤ |c| * (R * (S + y)) * (δ ^ 2 * s ^ 2 * (2 * R ^ 2 * (S + y))) := by gcongr
      _ = 2 * R ^ 3 * |c| * (δ ^ 2 * s ^ 2 * (S + y) ^ 2) := by ring
      _ ≤ 2 * R ^ 3 * |c| * (δ ^ 2 * s ^ 2 * (2 * (S ^ 2 + y ^ 2))) := by
          gcongr
          exact add_sq_le
      _ = 4 * R ^ 3 * |c| * (δ ^ 2 * (s ^ 2 * S ^ 2) + (δ * s * y) ^ 2) := by ring
      _ ≤ 4 * R ^ 3 * |c| * (δ ^ 2 * (r ^ 2 * S ^ 2) + (δ * s * y) ^ 2) := by gcongr
      _ = _ := by ring

/-- The derivative of a one-form in the complex time, on complex planes. -/
private theorem complexTime_apply {v τ η φ : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {a : Fin 3 → ℝ}
    (hτ : τ ⬝ᵥ (v ⨯₃ a) = η ⬝ᵥ a) (hη : η ⬝ᵥ (v ⨯₃ a) = v ⬝ᵥ a - τ ⬝ᵥ a) (k b₁ b₂ c d : ℝ) :
    let ξ := b₂ • τ + c • (d • φ - b₁ • η)
    let ζ := d • v + k • (τ ⨯₃ φ) - b₂ • (τ ⨯₃ η)
    (v ⬝ᵥ a) * ((ξ - ζ) ⬝ᵥ a) + (ζ ⬝ᵥ v) * (a ⬝ᵥ a) =
      b₂ * ((τ ⬝ᵥ a) ^ 2 + (η ⬝ᵥ a) ^ 2) + d * (a ⬝ᵥ a - (v ⬝ᵥ a) ^ 2) +
        k * ((τ ⬝ᵥ a) * (φ ⬝ᵥ (v ⨯₃ a)) - (η ⬝ᵥ a) * (φ ⬝ᵥ a)) +
          c * (v ⬝ᵥ a) * (d * (φ ⬝ᵥ a) - b₁ * (η ⬝ᵥ a)) := by
  have h1 (p q : Fin 3 → ℝ) : (p ⨯₃ q ⬝ᵥ v) * (a ⬝ᵥ a) - (v ⬝ᵥ a) * (p ⨯₃ q ⬝ᵥ a) =
      (p ⬝ᵥ a) * (q ⬝ᵥ (v ⨯₃ a)) - (p ⬝ᵥ (v ⨯₃ a)) * (q ⬝ᵥ a) := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
    ring
  have h2 := h1 τ φ
  have h3 := h1 τ η
  rw [hτ] at h2 h3
  rw [hη] at h3
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination k * h2 - b₂ * h3 + d * (a ⬝ᵥ a) * hv

/-- **One-forms in the complex time** have positive derivatives. -/
private theorem isPositiveAt_complexTime {v τ η φ : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hτ : ∀ a, τ ⬝ᵥ (v ⨯₃ a) = η ⬝ᵥ a) (hη : ∀ a, η ⬝ᵥ (v ⨯₃ a) = v ⬝ᵥ a - τ ⬝ᵥ a) {R : ℝ}
    (hR : 1 ≤ R) (hηR : η ⬝ᵥ η ≤ R ^ 2) (hφR : φ ⬝ᵥ φ ≤ R ^ 2) {b b₁ b₂ : ℝ} (hb : 0 ≤ b)
    (hb₂ : b ≤ b₂) (hb₁ : b₁ ^ 2 ≤ 2 * b * b₂) {δ c : ℝ} (hδ : 0 < δ) (hδR : 32 * R ^ 2 * δ ≤ 1)
    (hc : 32 * R ^ 3 * |c| ≤ δ) :
    let ξ := b₂ • τ + c • ((δ ^ 2 * b) • φ - b₁ • η)
    let ζ := (δ ^ 2 * b) • v + (δ ^ 2 * b₁) • (τ ⨯₃ φ) - b₂ • (τ ⨯₃ η)
    IsPositiveAt v ξ ζ ∧ (0 < b → IsStrictlyPositiveAt v ξ ζ) := by
  intro ξ ζ
  have h0 (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hcs {x y : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) (hx : x ⬝ᵥ x ≤ R ^ 2) (hy : y ⬝ᵥ y ≤ t ^ 2) :
      |x ⬝ᵥ y| ≤ R * t := by
    have h1 : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    refine abs_le_of_sq_le_sq (h1.trans ?_) (mul_nonneg hR0 ht)
    rw [mul_pow]
    exact mul_le_mul hx hy (h0 y) (sq_nonneg R)
  have key (a : Fin 3 → ℝ) : ∃ y, y ^ 2 = a ⬝ᵥ a - (v ⬝ᵥ a) ^ 2 ∧ |v ⬝ᵥ a - τ ⬝ᵥ a| ≤ R * y ∧
      (b₂ * ((τ ⬝ᵥ a) ^ 2 + (η ⬝ᵥ a) ^ 2) + δ ^ 2 * b * y ^ 2) / 2 ≤
        (v ⬝ᵥ a) * ((ξ - ζ) ⬝ᵥ a) + (ζ ⬝ᵥ v) * (a ⬝ᵥ a) := by
    have h1 : (v ⨯₃ a) ⬝ᵥ (v ⨯₃ a) = a ⬝ᵥ a - (v ⬝ᵥ a) ^ 2 := by
      rw [cross_dot_cross, hv, one_mul, dotProduct_comm a v, sq]
    obtain ⟨y, hy, h2⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = (v ⨯₃ a) ⬝ᵥ (v ⨯₃ a) :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (h0 _)⟩
    have h3 : |v ⬝ᵥ a - τ ⬝ᵥ a| ≤ R * y := hη a ▸ hcs hy hηR h2.ge
    refine ⟨y, h2.trans h1, h3, ?_⟩
    rw [complexTime_apply hv (hτ a) (hη a), ← h1, ← h2]
    refine half_le_of_le hR hy h3 (hcs hy hφR h2.ge) (hcs (by positivity) hφR ?_) hb hb₂ hb₁ hδ hδR
      hc
    rw [add_sq, sq_abs, h2, h1]
    linarith [mul_nonneg (abs_nonneg (v ⬝ᵥ a)) hy]
  refine ⟨isPositiveAt_iff.2 fun a => ?_, fun hb0 => isStrictlyPositiveAt_iff.2 fun a ha => ?_⟩
  · obtain ⟨y, -, -, h1⟩ := key a
    refine le_trans ?_ h1
    have := hb.trans hb₂
    positivity
  · obtain ⟨y, h1, h2, h3⟩ := key a
    refine lt_of_lt_of_le ?_ h3
    have h4 : 0 < b₂ := hb0.trans_le hb₂
    by_contra! h5
    have h6 : 0 ≤ b₂ * ((τ ⬝ᵥ a) ^ 2 + (η ⬝ᵥ a) ^ 2) := by positivity
    have h7 : 0 ≤ δ ^ 2 * b * y ^ 2 := by positivity
    have h8 : y = 0 := by
      have h9 : δ ^ 2 * b * y ^ 2 = 0 := by linarith
      simpa [hδ.ne', hb0.ne'] using h9
    have h9 : τ ⬝ᵥ a = 0 := by
      have h10 : b₂ * ((τ ⬝ᵥ a) ^ 2 + (η ⬝ᵥ a) ^ 2) = 0 := by linarith
      have h11 := (mul_eq_zero.1 h10).resolve_left h4.ne'
      nlinarith [sq_nonneg (τ ⬝ᵥ a), sq_nonneg (η ⬝ᵥ a)]
    rw [h8, mul_zero, h9, sub_zero, abs_nonpos_iff] at h2
    rw [h8, h2] at h1
    exact ha (dotProduct_self_eq_zero.1 (by linarith))


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  {φ β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {O : Set Y} {H : Y → ℂ}

/-- On the open set `O` the field `v` has length one and is the curl of the one-form `φ`, and the
function `s + H y` of the points `(s, y)` is holomorphic for the almost complex structure that is
the left multiplication by `v`. -/
structure IsComplexTime (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ)
    (φ : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (O : Set Y) (H : Y → ℂ) : Prop where
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ H O
  dotProduct_self (y : Y) (hy : y ∈ O) : v y ⬝ᵥ v y = 1
  curlField_eq (y : Y) (hy : y ∈ O) : curlField e φ y = v y
  frameDeriv_cross (y : Y) (hy : y ∈ O) (a : Fin 3 → ℝ) :
    ∑ k, (v y ⨯₃ a) k * frameDeriv e k H y = I * ∑ k, a k * frameDeriv e k H y + v y ⬝ᵥ a

/-- The derivative of the product of a function and a one-form. -/
private theorem curlField_smul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hβ : IsSmoothForm (𝓡 3) β) (y : Y) :
    curlField e (fun y => g y • β y) y =
      g y • curlField e β y + (fun k => frameDeriv e k g y) ⨯₃ formField e β y :=
  congrFun₂ (congrArg Prod.snd (ofOneForm_smul he (isSmoothFunctionFamily_const hg)
    (isSmoothFunctionFamily_const (contMDiff_const (c := (0 : ℝ))))
      (isSmoothFunctionFamily_const (contMDiff_formField he hβ)))) (0 : ℝ) y

/-- The derivative of a sum of products of functions and one-forms. -/
private theorem curlField_add_smul
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {p q : Y → ℝ}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hφ : IsSmoothForm (𝓡 3) φ) (hβ : IsSmoothForm (𝓡 3) β) (y : Y) :
    curlField e (fun y => q y • φ y + p y • β y) y =
      q y • curlField e φ y + (fun k => frameDeriv e k q y) ⨯₃ formField e φ y +
        (p y • curlField e β y + (fun k => frameDeriv e k p y) ⨯₃ formField e β y) := by
  rw [← curlField_smul he hq hφ, ← curlField_smul he hp hβ]
  have h := congrArg (fun β' => β' y) (extDeriv_add (hφ.fun_smul hq) (hβ.fun_smul hp))
  exact funext fun k => congrArg (fun β' => β' ![e (k + 1) y, e (k + 2) y]) h

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The product of a function with support in an open set and a function on this set. -/
private theorem contMDiff_mul (hO : IsOpen O) {χ f : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hχO : tsupport χ ⊆ O) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f O) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => χ y * f y :=
  contMDiff_of_tsupport fun y hy => (hχ y).mul
    (hf.contMDiffAt (hO.mem_nhds (hχO (tsupport_mul_subset_left hy))))

namespace IsComplexTime

/-- The one-forms in the complex time have positive derivatives. -/
private theorem isPositiveAt (h : IsComplexTime e v φ O H)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hφ : IsSmoothForm (𝓡 3) φ)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {p q r : Y → ℝ} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r) {y : Y} (hy : y ∈ O)
    {δ c R : ℝ} (hpy : p =ᶠ[𝓝 y] fun y => -deriv b (H y).im)
    (hqy : q =ᶠ[𝓝 y] fun y => δ ^ 2 * b (H y).im) (hry : r =ᶠ[𝓝 y] fun y => (H y).re)
    (hR : 1 ≤ R) (hδ : 0 < δ) (hδR : 32 * R ^ 2 * δ ≤ 1) (hc : 32 * R ^ 3 * |c| ≤ δ)
    (hrR : ∑ k, frameDeriv e k r y ^ 2 ≤ R ^ 2) (hφR : ∑ k, formField e φ y k ^ 2 ≤ R ^ 2)
    (hb0 : 0 ≤ b (H y).im) (hb1 : b (H y).im ≤ deriv (deriv b) (H y).im)
    (hb2 : deriv b (H y).im ^ 2 ≤ 2 * b (H y).im * deriv (deriv b) (H y).im) (t : ℝ) :
    let β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ := extDeriv (𝓡 3) fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0) (r y)
    let θ := PathForm.ofSlowForm e (fun _ => c) (fun _ => p) fun _ y => q y • φ y + p y • β y
    IsPositiveAt (v y) (θ.1 t y) (θ.2 t y) ∧
      (0 < b (H y).im → IsStrictlyPositiveAt (v y) (θ.1 t y) (θ.2 t y)) := by
  intro β θ
  have hr' : IsSmoothForm (𝓡 3) fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0) (r y) :=
    (isSmoothForm_constOfIsEmpty_iff r).2 hr
  have hβ : IsSmoothForm (𝓡 3) β := hr'.extDeriv
  have hβ0 : curlField e β = 0 := by
    ext y k
    change extDeriv (𝓡 3) β y _ = 0
    rw [show extDeriv (𝓡 3) β = 0 from extDeriv_extDeriv hr']
    rfl
  have hβr (y : Y) (k : Fin 3) : formField e β y k = frameDeriv e k r y := by
    refine Eq.trans ?_ (extDeriv_constOfIsEmpty_apply r y (hr.mdifferentiableAt (by simp)) (e k y))
    exact congrArg (β y) (Matrix.vec_single_eq_const _).symm
  have hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) H y :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (H y).im) y :=
    (imCLM.mdifferentiableAt (x := H y)).comp y hH
  let τ (k : Fin 3) : ℝ := (frameDeriv e k H y).im
  let η (k : Fin 3) : ℝ := (frameDeriv e k H y).re
  have hτ (a : Fin 3 → ℝ) : τ ⬝ᵥ a = (∑ k, a k * frameDeriv e k H y).im := by
    simp [τ, dotProduct, mul_comm]
  have hη (a : Fin 3 → ℝ) : η ⬝ᵥ a = (∑ k, a k * frameDeriv e k H y).re := by
    simp [η, dotProduct, mul_comm]
  have hchain {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (k : Fin 3) :
      frameDeriv e k (fun y => G (H y).im) y = deriv G (H y).im * τ k := by
    refine (FrameHodge.frameDeriv_comp_fderiv him ((hG.differentiable (by simp)) _) k).trans ?_
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    exact congrArg (_ * ·) (frameDeriv_clm_apply e k imCLM hH)
  have hb' : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.1 hb).2
  have h1 (k : Fin 3) : frameDeriv e k p y = -(deriv (deriv b) (H y).im * τ k) := by
    rw [frameDeriv_eq_of_eventuallyEq hpy, ← hchain hb']
    exact frameDeriv_clm_apply e k (-.id ℝ ℝ)
      (((hb'.differentiable (by simp)) _).mdifferentiableAt.comp y him)
  have h2 (k : Fin 3) : frameDeriv e k q y = δ ^ 2 * deriv b (H y).im * τ k := by
    rw [frameDeriv_eq_of_eventuallyEq hqy, mul_assoc, ← hchain hb]
    exact frameDeriv_clm_apply e k (δ ^ 2 • .id ℝ ℝ)
      (((hb.differentiable (by simp)) _).mdifferentiableAt.comp y him)
  have h3 (k : Fin 3) : frameDeriv e k r y = η k := by
    rw [frameDeriv_eq_of_eventuallyEq hry]
    exact frameDeriv_clm_apply e k reCLM hH
  have h4 := isPositiveAt_complexTime (h.dotProduct_self y hy) (τ := τ) (η := η)
    (φ := formField e φ y) (fun a => ?_) (fun a => ?_) hR ?_ ?_ hb0 hb1 hb2 hδ hδR hc
  · have h5 : θ.1 t y = deriv (deriv b) (H y).im • τ +
        c • ((δ ^ 2 * b (H y).im) • formField e φ y - deriv b (H y).im • η) := by
      ext k
      change deriv (fun _ => _) t - frameDeriv e k p y +
        c * (q y * formField e φ y k + p y * formField e β y k) = _
      rw [deriv_const, h1, hβr, h3, hpy.eq_of_nhds, hqy.eq_of_nhds]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have h6 : θ.2 t y = (δ ^ 2 * b (H y).im) • v y +
        (δ ^ 2 * deriv b (H y).im) • (τ ⨯₃ formField e φ y) -
          deriv (deriv b) (H y).im • (τ ⨯₃ η) := by
      have h7 : θ.2 t y = _ := (add_zero _).trans (curlField_add_smul he hp hq hφ hβ y)
      have h8 : formField e β y = η := funext fun k => (hβr y k).trans (h3 k)
      have h9 : (fun k => frameDeriv e k p y) = -(deriv (deriv b) (H y).im • τ) := funext h1
      have h10 : (fun k => frameDeriv e k q y) = (δ ^ 2 * deriv b (H y).im) • τ := funext h2
      rw [h7, hβ0, h8, h9, h10, h.curlField_eq y hy, hqy.eq_of_nhds, Pi.zero_apply, smul_zero,
        zero_add, map_neg, map_smul, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, ← sub_eq_add_neg]
    rw [h5, h6]
    exact h4
  · rw [hτ, hη, h.frameDeriv_cross y hy]
    simp
  · rw [hτ, hη, h.frameDeriv_cross y hy]
    simp
    ring
  · simpa [dotProduct, ← sq, h3] using hrR
  · simpa [dotProduct, ← sq] using hφR

end IsComplexTime

private theorem smul_dotProduct_smul_le {k : ℝ} (hk : k ∈ Icc 0 1) (x : Fin 3 → ℝ) :
    (k • x) ⬝ᵥ (k • x) ≤ x ⬝ᵥ x := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (mul_le_one₀ hk.2 hk.1 hk.2)

/-- **Smaller fields**: a positive current for the field `w` is one for the product of this field
and a function with values between zero and one. -/
theorem IsPositiveCurrent.smul {w : ℝ → Y → Fin 3 → ℝ} {T : PathForm Y →ₗ[ℝ] ℝ}
    (h : IsPositiveCurrent e w T) {k : Y → ℝ} (hk : ∀ y, k y ∈ Icc 0 1) :
    IsPositiveCurrent e (fun t y => k y • w t y) T := by
  have h1 (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 {θ : PathForm Y} {C : ℝ} (hθ : θ.IsBoundedBy (fun t y => k y • w t y) C) :
      θ.IsBoundedBy w |C| := fun t y =>
    (hθ t y).trans (mul_le_mul (le_abs_self C)
      (Real.sqrt_le_sqrt (smul_dotProduct_smul_le (hk y) _)) (Real.sqrt_nonneg _) (abs_nonneg C))
  refine ⟨fun f α hf hα h0 ⟨C, hC⟩ ⟨C', hC'⟩ => ?_, fun θ hθ ⟨C, hC⟩ h3 => ?_, ?_⟩
  · exact h.map_ofOneForm f α hf hα h0 ⟨|C|, fun t y => (hC t y).trans (mul_le_mul (le_abs_self C)
      (smul_dotProduct_smul_le (hk y) _) (h1 _) (abs_nonneg C))⟩ ⟨_, h2 hC'⟩
  · refine h.nonneg θ hθ ⟨_, h2 hC⟩ fun t y => ?_
    obtain h4 | h4 := (hk y).1.eq_or_lt
    · have h5 := hC t y
      simp only [← h4, zero_smul, zero_dotProduct, Real.sqrt_zero, mul_zero] at h5
      have h6 : θ.1 t y = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (θ.2 t y)])
      have h7 : θ.2 t y = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (θ.1 t y)])
      simp [IsPositiveAt, h6, h7]
    · have h5 := h3 t y
      rw [IsPositiveAt, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_smul, smul_eq_mul,
        smul_eq_mul, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self h4.le,
        mul_left_comm] at h5
      exact le_of_mul_le_mul_left h5 h4
  · obtain ⟨C, hC⟩ := h.exists_abs_le
    by_cases h3 : ∀ t y, k y • w t y = 0
    · refine ⟨0, fun s M θ hθ hM h0 => ?_⟩
      have h4 : θ = 0 := by
        have h4 (t : ℝ) (y : Y) : ‖θ.1 t y‖ + ‖θ.2 t y‖ ≤ 0 := by simpa [h3 t y] using hM t y
        refine Prod.ext ?_ ?_ <;> ext t y k
        · exact congrFun (norm_le_zero_iff.1 (by linarith [h4 t y, norm_nonneg (θ.2 t y)])) k
        · exact congrFun (norm_le_zero_iff.1 (by linarith [h4 t y, norm_nonneg (θ.1 t y)])) k
      rw [h4, map_zero, abs_zero, zero_mul]
    · push Not at h3
      obtain ⟨t, y, h3⟩ := h3
      refine ⟨C, fun s M θ hθ hM h0 => ?_⟩
      have h4 : 0 < √((k y • w t y) ⬝ᵥ (k y • w t y)) :=
        Real.sqrt_pos.2 ((h1 _).lt_of_ne fun h => h3 (dotProduct_self_eq_zero.1 h.symm))
      have h5 : 0 ≤ M := nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ _).trans (hM t y)) h4
      exact hC s M θ hθ (abs_of_nonneg h5 ▸ h2 hM) h0

/-- **A positive current vanishes in the closed set `C`** where the function `b` of the time is not
zero, if around this set the function is zero or the current vanishes. -/
theorem IsComplexTime.exists_vanishesOn [T2Space Y] [CompactSpace Y] (h : IsComplexTime e v φ O H)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hv : Continuous v)
    (hφ : IsSmoothForm (𝓡 3) φ) {w : ℝ → Y → Fin 3 → ℝ} {T : PathForm Y →ₗ[ℝ] ℝ}
    (hT : IsPositiveCurrent e w T) (hw : ∀ y ∈ O, ∀ t, w t y = v y) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ y ∈ O, let t := (H y).im
      0 ≤ b t ∧ b t ≤ deriv (deriv b) t ∧ deriv b t ^ 2 ≤ 2 * b t * deriv (deriv b) t)
    {C : Set Y} (hC : IsClosed C) (hCO : C ⊆ O) (h0 : ∀ y ∈ O \ C,
      b =ᶠ[𝓝 (H y).im] 0 ∨ ∃ V ∈ 𝓝 y, VanishesOn w T (univ ×ˢ V)) {y : Y} (hy : y ∈ C)
    (hby : b (H y).im ≠ 0) : ∃ V ∈ 𝓝 y, VanishesOn w T (univ ×ˢ V) := by
  -- cut-off functions
  have hcut {C : Set Y} (hC : IsClosed C) (hCO : C ⊆ O) : ∃ g : Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y ∈ C, g =ᶠ[𝓝 y] 1) ∧ tsupport g ⊆ O ∧
        ∀ y, g y ∈ Icc 0 1 := by
    obtain ⟨U, hU, hCU, hUO⟩ := normal_exists_closure_subset hC h.isOpen hCO
    obtain ⟨g, hg1, hg0, hgI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
      (n := (⊤ : ℕ∞)) hC (hU.interior_eq.symm ▸ hCU)
    refine ⟨g, g.contMDiff, fun y hy => hg1.filter_mono (nhds_le_nhdsSet hy),
      (closure_mono fun y hy => ?_).trans hUO, hgI⟩
    exact by_contra fun h => hy (hg0 y h)
  obtain ⟨g, hg, hg1, hgO, hgI⟩ := hcut hC hCO
  obtain ⟨χ, hχ, hχ1, hχO, -⟩ := hcut (isClosed_tsupport g) hgO
  obtain ⟨k, hk, hk1, hkO, hkI⟩ := hcut (isClosed_tsupport χ) hχO
  have hbd {F : Y → ℝ} (hF : Continuous F) : ∃ B ≥ 0, ∀ y, |F y| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact ⟨|B|, abs_nonneg B, fun y => (hB y trivial).trans (le_abs_self B)⟩
  -- the field, cut off
  have hw' : (fun (t : ℝ) y => k y • w t y) = fun _ y => k y • v y := by
    ext t y i
    by_cases hyO : y ∈ O
    · rw [hw y hyO]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hyO (hkO h), zero_smul, zero_smul]
  have hT' : IsPositiveCurrent e (fun _ y => k y • v y) T := hw' ▸ hT.smul hkI
  have hkv : Continuous fun y => k y • v y := hk.continuous.smul hv
  have hχk {y : Y} (hy : y ∈ tsupport χ) : k y • v y = v y ∧ v y ⬝ᵥ v y = 1 :=
    ⟨by rw [(hk1 y hy).eq_of_nhds, Pi.one_apply, one_smul], h.dotProduct_self y (hχO hy)⟩
  -- the one-form
  have hHi : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (H y).im) O :=
    imCLM.contMDiff.comp_contMDiffOn h.contMDiffOn
  have hHr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (H y).re) O :=
    reCLM.contMDiff.comp_contMDiffOn h.contMDiffOn
  have hb' : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.1 hb).2
  have hr := contMDiff_mul h.isOpen hχ hχO hHr
  have hp := contMDiff_mul h.isOpen hχ hχO (hb'.neg.contMDiff.comp_contMDiffOn hHi)
  obtain ⟨R, hR, hR1⟩ : ∃ R ≥ 1, ∀ y, ∑ i, frameDeriv e i (fun y => χ y * (H y).re) y ^ 2 ≤ R ^ 2 ∧
      ∑ i, formField e φ y i ^ 2 ≤ R ^ 2 := by
    have h1 : Continuous fun y => ∑ i, frameDeriv e i (fun y => χ y * (H y).re) y ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hr).continuous.pow 2
    have h2 : Continuous fun y => ∑ i, formField e φ y i ^ 2 := continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (contMDiff_formField he hφ).continuous).pow 2
    obtain ⟨B₁, hB₁, h3⟩ := hbd h1
    obtain ⟨B₂, hB₂, h4⟩ := hbd h2
    refine ⟨1 + B₁ + B₂, by linarith, fun y => ⟨?_, ?_⟩⟩
    · have := (le_abs_self _).trans (h3 y)
      nlinarith
    · have := (le_abs_self _).trans (h4 y)
      nlinarith
  let δ := (32 * R ^ 2)⁻¹
  let γ := δ / (64 * R ^ 3)
  have hq := contMDiff_mul h.isOpen hχ hχO
    ((contDiff_const (c := δ ^ 2).mul hb).contMDiff.comp_contMDiffOn hHi)
  let p (y : Y) : ℝ := χ y * -deriv b (H y).im
  let q (y : Y) : ℝ := χ y * (δ ^ 2 * b (H y).im)
  let r (y : Y) : ℝ := χ y * (H y).re
  let β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ := extDeriv (𝓡 3) fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0) (r y)
  have hβ : IsSmoothForm (𝓡 3) β := ((isSmoothForm_constOfIsEmpty_iff r).2 hr).extDeriv
  let α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ := fun y => q y • φ y + p y • β y
  have hα : IsSmoothForm (𝓡 3) α := (hφ.fun_smul hq).add (hβ.fun_smul hp)
  have hα' := contMDiff_formField he hα
  have hoff {y : Y} (hy : y ∉ tsupport χ) : p =ᶠ[𝓝 y] 0 ∧ q =ᶠ[𝓝 y] 0 :=
    ⟨(notMem_tsupport_iff_eventuallyEq.1 hy).mono fun z hz => by simp [p, hz],
      (notMem_tsupport_iff_eventuallyEq.1 hy).mono fun z hz => by simp [q, hz]⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hδ : 0 < δ := by positivity
  have hγ : 0 < γ := by positivity
  have hgχ {z : Y} (hz : g z ≠ 0) : χ =ᶠ[𝓝 z] 1 ∧ z ∈ tsupport χ := by
    have h1 := hχ1 z (subset_tsupport g hz)
    exact ⟨h1, subset_tsupport χ fun h2 => one_ne_zero (h1.eq_of_nhds.symm.trans h2)⟩
  have key := hT'.vanishesOn_of_slowForm (f := fun _ => p) (α := fun _ => α) (g := g) (γ := γ)
    (X := {x | b (H x.2).im = 0}) he (hkv.comp continuous_snd) ?_ (isSmoothFunctionFamily_const hp)
    (isSmoothFunctionFamily_const hα') ?_ ?_ hg (fun y => (hgI y).1) hγ (fun c hc t y hgy => ?_)
    fun u hu hu0 => ?_
  · have h1 : {z | z ∈ O ∧ b (H z).im ≠ 0 ∧ g z ≠ 0} ∈ 𝓝 y := by
      have h2 : ContinuousAt (fun z => b (H z).im) y := hb.continuous.continuousAt.comp
        (hHi.continuousOn.continuousAt (h.isOpen.mem_nhds (hCO hy)))
      filter_upwards [h.isOpen.mem_nhds (hCO hy), h2.eventually_ne hby, hg1 y hy] with z h3 h4 h5
      exact ⟨h3, h4, by rw [h5, Pi.one_apply]; exact one_ne_zero⟩
    refine ⟨_, h1, fun θ hθ hs _ => key θ hθ (fun x hx => ⟨⟨trivial, (hs hx).2.2.2⟩, (hs hx).2.2.1⟩)
      ⟨1, one_pos, fun t z hz =>
        PathForm.eq_zero_of_notMem_closedSupport (p := (t, z)) fun hx => ?_⟩⟩
    have h3 : k z • v z = v z ∧ v z ⬝ᵥ v z = 1 := hχk (hgχ (hs hx).2.2.2).2
    change (k z • v z) ⬝ᵥ (k z • v z) < 1 at hz
    rw [h3.1, h3.2] at hz
    exact hz.false
  · obtain ⟨B, -, hB⟩ := hbd (hkv.dotProduct hkv)
    exact ⟨B, fun _ y => (le_abs_self _).trans (hB y)⟩
  · obtain ⟨B, hB0, hB⟩ := hbd (hp.continuous.abs.add hα'.continuous.norm)
    refine ⟨B, fun _ y => ?_⟩
    by_cases hy : y ∈ tsupport χ
    · rw [(hχk hy).1, (hχk hy).2, mul_one]
      exact (le_abs_self _).trans (hB y)
    · have h1 : formField e α y = 0 := by
        ext i
        change (q y • φ y + p y • β y) _ = 0
        rw [(hoff hy).1.eq_of_nhds, (hoff hy).2.eq_of_nhds]
        simp
      have h2 : p y = 0 := (hoff hy).1.eq_of_nhds
      rw [h1, h2, abs_zero, norm_zero, add_zero]
      exact mul_nonneg hB0 (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · have h1 : Continuous fun y => ‖fun i => frameDeriv e i p y‖ + ‖curlField e α y‖ :=
      (continuous_pi fun i => (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i))
        hp).continuous).norm.add (contMDiff_curlField he hα).continuous.norm
    obtain ⟨B, hB0, hB⟩ := hbd h1
    refine ⟨B, fun t y => ?_⟩
    have h2 : (PathForm.ofOneForm e (fun _ => p) fun _ => α).1 t y =
        -fun i => frameDeriv e i p y := by
      ext i
      exact (congrArg (· - _) (deriv_const t _)).trans (zero_sub _)
    rw [h2, norm_neg]
    by_cases hy : y ∈ tsupport χ
    · have h3 : k y • v y = v y ∧ v y ⬝ᵥ v y = 1 := hχk hy
      change _ ≤ B * √((k y • v y) ⬝ᵥ (k y • v y))
      rw [h3.1, h3.2, Real.sqrt_one, mul_one]
      exact (le_abs_self _).trans (hB y)
    · have h3 {f : Y → ℝ} (hf : f =ᶠ[𝓝 y] 0) : (fun i => frameDeriv e i f y) = 0 := funext fun i =>
        (frameDeriv_eq_of_eventuallyEq hf i).trans (frameDeriv_fun_const e i 0 y)
      have h4 : curlField e α y = 0 := by
        refine (curlField_add_smul (p := p) (q := q) he hp hq hφ hβ y).trans ?_
        rw [h3 (hoff hy).1, h3 (hoff hy).2, show p y = 0 from (hoff hy).1.eq_of_nhds,
          show q y = 0 from (hoff hy).2.eq_of_nhds]
        simp
      rw [h3 (hoff hy).1]
      change ‖(0 : Fin 3 → ℝ)‖ + ‖curlField e α y‖ ≤ _
      rw [h4, norm_zero, add_zero]
      exact mul_nonneg hB0 (Real.sqrt_nonneg _)
  · have h1 := hgχ hgy
    have h2 : k y • v y = v y := (hχk h1.2).1
    have h3 := hb0 y (hχO h1.2)
    have h4 := h.isPositiveAt he hφ hb hp hq hr (hχO h1.2) (δ := δ) (c := c) (R := R)
      (h1.1.mono fun z hz => by simp [hz]) (h1.1.mono fun z hz => by simp [hz])
      (h1.1.mono fun z hz => by simp [hz]) hR hδ (mul_inv_cancel₀ (by positivity)).le (by
        refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
        simp only [γ]
        field_simp
        norm_num) (hR1 y).1 (hR1 y).2 h3.1 h3.2.1 h3.2.2 t
    change IsPositiveAt (k y • v y) _ _ ∧ (_ → IsStrictlyPositiveAt (k y • v y) _ _)
    rw [h2]
    exact ⟨h4.1, fun h5 => h4.2 (h3.1.lt_of_ne' h5)⟩
  · let O' : Set Y := {y | ∃ V ∈ 𝓝 y, VanishesOn w T (univ ×ˢ V)}
    have hO' : VanishesOn w T (univ ×ˢ O') := vanishesOn_of_forall fun x hx => by
      obtain ⟨V, hV, hVT⟩ := hx.2
      exact ⟨univ ×ˢ V, prod_mem_nhds univ_mem hV, hVT.mono inter_subset_right⟩
    have h1 {f : Y → ℝ} {y : Y} {a : ℝ} (hf : f =ᶠ[𝓝 y] fun _ => a) :
        ∀ᶠ z in 𝓝 y, (fun i => frameDeriv e i f z) = 0 :=
      (eventually_eventually_nhds.2 hf).mono fun z hz => funext fun i =>
        (frameDeriv_eq_of_eventuallyEq hz i).trans (frameDeriv_fun_const e i a z)
    have h2 {y : Y} (hy : y ∉ O) : ∀ᶠ z in 𝓝 y, (fun i => frameDeriv e i g z) = 0 :=
      h1 (a := 0) (notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hgO h))
    have h3 {y : Y} (hy : y ∉ O') : ∀ᶠ z in 𝓝 y, (fun i => frameDeriv e i g z) = 0 ∨
        p z = 0 ∧ formField e α z = 0 := by
      by_cases hyO : y ∈ O
      · by_cases hyC : y ∈ C
        · exact (h1 (a := 1) (hg1 y hyC)).mono fun z hz => .inl hz
        · have h4 := (h0 y ⟨hyO, hyC⟩).resolve_right hy
          have h5 : ContinuousAt (fun z => (H z).im) y :=
            hHi.continuousOn.continuousAt (h.isOpen.mem_nhds hyO)
          filter_upwards [h5.eventually h4, h5.eventually h4.deriv] with z hz hz'
          have h6 : p z = 0 := by simp [p, hz']
          have h7 : q z = 0 := by simp [q, hz]
          refine .inr ⟨h6, funext fun i => ?_⟩
          change (q z • φ z + p z • β z) _ = 0
          simp [h6, h7]
      · exact (h2 hyO).mono fun z hz => .inl hz
    have h4 {t : ℝ} {z : Y}
        (hz : (fun i => frameDeriv e i g z) = 0 ∨ p z = 0 ∧ formField e α z = 0) :
        let θ := (fun (t : ℝ) (_ : Y) => u t) • PathForm.gradientWedge e g (fun _ => p) fun _ => α
        θ.1 t z = 0 ∧ θ.2 t z = 0 := by
      constructor
      · ext i
        change u t * -(p z * frameDeriv e i g z) = 0
        obtain h5 | h5 := hz
        · rw [show frameDeriv e i g z = 0 from congrFun h5 i, mul_zero, neg_zero, mul_zero]
        · rw [h5.1, zero_mul, neg_zero, mul_zero]
      · change u t • ((fun i => frameDeriv e i g z) ⨯₃ formField e α z) = 0
        obtain h5 | h5 := hz <;> simp [h5]
    obtain ⟨R₀, -, hR₀⟩ := hu0.exists_pos_le_norm
    have h5 (i : Fin 3) := contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hg
    have h6 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun x : ℝ × Y => u x.1 :=
      hu.contMDiff.comp contMDiff_fst
    refine hO' _ ⟨?_, ?_, R₀, fun t ht => ?_⟩ (fun x hx => ⟨trivial, by_contra fun hxO => ?_⟩)
      ⟨1, one_pos, fun t z hz => h4 (.inl ?_)⟩
    · exact contMDiff_pi_space.2 fun i =>
        h6.mul ((hp.comp contMDiff_snd).mul ((h5 i).comp contMDiff_snd)).neg
    · exact h6.smul (isSmoothFunctionFamily_bilin (crossProduct (R := ℝ)).toContinuousBilinearMap
        (isSmoothFunctionFamily_const (contMDiff_pi_space.2 h5)) (isSmoothFunctionFamily_const hα'))
    · have h7 : u t = 0 := hR₀ t ht
      constructor <;> ext z i
      · exact mul_eq_zero_of_left h7 _
      · exact mul_eq_zero_of_left h7 _
    · exact notMem_tsupport_iff_eventuallyEq.2 ((continuousAt_snd.eventually (h3 hxO)).mono
        fun z hz => Prod.ext (h4 hz).1 (h4 hz).2) hx
    · refine (h2 fun hzO => ?_).self_of_nhds
      rw [hw z hzO, h.dotProduct_self z hzO] at hz
      exact hz.false

end SeibergWitten.MovingPath
