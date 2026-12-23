/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.GatedGerm
import Canon.Lemmas.Skein.RelKauffman.GatedRadius
import Canon.Lemmas.Skein.RelKauffman.Frame
import Canon.Lemmas.Skein.Kauffman.Plateau
import Canon.Lemmas.Skein.RelKauffman.PlateauCutoff

/-!
# A plateau at a crossing of a gated family

At a crossing of the regular projection of a gated family of bands, straightened by a
diffeomorphism of the plane, the bands are moved, without changing the isotopy class of the cut
nor the projection of the cores, so that near the crossing they are thin flat horizontal strips
along the two axes at two constant heights.

## Main definitions

* `Skein.RelKauffmanCylinder.IsStraightCrossing`: a crossing straightened by a diffeomorphism of
  the plane.
* `Skein.RelKauffmanCylinder.IsPlateauCrossing`: a family of bands with a plateau at a crossing.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.not_inWindow_of_crossing`: crossings lie off the windows.
* `Skein.RelKauffmanCylinder.exists_isPlateauCrossing`: the plateau.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The crossing of the plane diagram `D` at the parameter points `(i₁, θ₁)`, `(i₂, θ₂)` is
*straightened* by the diffeomorphism `g` of the plane: for `|ϑ| ≤ ρ` the image of the first
branch is `x₀ + (v₁ ϑ, 0)` and the image of the second is `x₀ + (0, σ' v₂ ϑ)`, with speeds
`v₁, v₂ > 0` and a sign `σ'`, and every parameter point whose image lies in the closed square
of half-side `r₀ ≤ v₁ ρ, v₂ ρ` about `x₀` lies, up to the period, in one of the two windows. -/
structure IsStraightCrossing {k : ℕ} (D : PlaneDiagram k)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : Fin k) (θ₁ θ₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (ρ v₁ v₂ σ' r₀ : ℝ) : Prop where
  /-- The window, the speeds and the square are positive. -/
  pos : 0 < ρ ∧ 0 < v₁ ∧ 0 < v₂ ∧ 0 < r₀
  /-- The sign of the second branch. -/
  sign : |σ'| = 1
  /-- The square lies under the windows. -/
  le : r₀ ≤ v₁ * ρ ∧ r₀ ≤ v₂ * ρ
  /-- The first branch runs along the first axis. -/
  fst : ∀ ϑ, |ϑ| ≤ ρ → g (D i₁ (θ₁ + ϑ)) = x₀ + !₂[v₁ * ϑ, 0]
  /-- The second branch runs along the second axis. -/
  snd : ∀ ϑ, |ϑ| ≤ ρ → g (D i₂ (θ₂ + ϑ)) = x₀ + !₂[0, σ' * v₂ * ϑ]
  /-- Nothing else comes near the crossing. -/
  sep : ∀ i ϑ', |g (D i ϑ') 0 - x₀ 0| ≤ r₀ → |g (D i ϑ') 1 - x₀ 1| ≤ r₀ →
    ∃ (ϑ : ℝ) (m : ℤ), |ϑ| ≤ ρ ∧ ((i = i₁ ∧ ϑ' = θ₁ + ϑ + m * (2 * Real.pi)) ∨
      (i = i₂ ∧ ϑ' = θ₂ + ϑ + m * (2 * Real.pi)))

/-- The family of bands `Ψ` has a *plateau* at the crossing of the two parameter points
`(i₁, θ₁)`, `(i₂, θ₂)`, seen through the lift of the diffeomorphism `g` of the plane: for
`|ϑ| ≤ ρ'` the band `i₁` is the flat strip of half-width `w'` along the first axis at the
height `z₀ + η₀`, the band `i₂` is the flat strip of half-width `w'` along the second axis, in
the direction of the sign `σ'`, at the height `z₀ - η₀`, both with their left side at `t = 1`;
the strips reach beyond the square of half-side `16 w'` about the crossing, no other point of
the bands lies over that square, and the column over it between the heights `z₀ - 3 η₀` and
`z₀ + 3 η₀` is carried back by the lift into the arena, over the disc of radius `5/8`. -/
structure IsPlateauCrossing {k : ℕ} (Ψ : Fin k → ℝ × ℝ → E3)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : Fin k) (θ₁ θ₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (v₁ v₂ σ' ρ' w' z₀ η₀ : ℝ) :
    Prop where
  /-- The half-width, the half-distance of the heights and the window are positive. -/
  pos : 0 < w' ∧ 0 < η₀ ∧ 0 < ρ'
  /-- The strips reach beyond the square of half-side `16 w'`. -/
  le : 16 * w' ≤ v₁ * ρ' ∧ 16 * w' ≤ v₂ * ρ'
  /-- The upper strip. -/
  over : ∀ ϑ t, |ϑ| ≤ ρ' → |t| ≤ 1 →
    liftPlane g (Ψ i₁ ((θ₁ + ϑ) / (2 * Real.pi), t)) =
      !₂[x₀ 0 + v₁ * ϑ, x₀ 1 + w' * t, z₀ + η₀]
  /-- The lower strip. -/
  under : ∀ ϑ t, |ϑ| ≤ ρ' → |t| ≤ 1 →
    liftPlane g (Ψ i₂ ((θ₂ + ϑ) / (2 * Real.pi), t)) =
      !₂[x₀ 0 - σ' * w' * t, x₀ 1 + σ' * v₂ * ϑ, z₀ - η₀]
  /-- No other point of the bands lies over the square. -/
  sep : ∀ i s t, |t| ≤ 1 → |liftPlane g (Ψ i (s, t)) 0 - x₀ 0| ≤ 16 * w' →
    |liftPlane g (Ψ i (s, t)) 1 - x₀ 1| ≤ 16 * w' →
    ∃ (ϑ : ℝ) (m : ℤ), |ϑ| ≤ ρ' ∧ ((i = i₁ ∧ s = (θ₁ + ϑ) / (2 * Real.pi) + m) ∨
      (i = i₂ ∧ s = (θ₂ + ϑ) / (2 * Real.pi) + m))
  /-- The column over the square lies, seen in the cylinder, in the arena over the small disc. -/
  room : ∀ p : E3, |p 0 - x₀ 0| ≤ 16 * w' → |p 1 - x₀ 1| ≤ 16 * w' → |p 2 - z₀| ≤ 3 * η₀ →
    liftPlane g.symm p ∈ arena ∧
      liftPlane g.symm p 0 ^ 2 + liftPlane g.symm p 1 ^ 2 < (5 / 8) ^ 2

/-- **The crossings of the projection of a gated family lie off the windows**: a
parameter point of a crossing lies in no extended window.

The core at a parameter of an extended window projects to a point of the core of the strip or
of its collar, at radius at least `5/8`; the other branch of the crossing then also lies in an
extended window (`core`), on the same strip at the same strip parameter (the cores of the
strips and collars are embedded and pairwise disjoint in the plane: `inj`, `start`, `finish`,
`outside`, `IsStdAngles`), so it is the same parameter point up to the period. -/
theorem IsGated.not_inWindow_of_crossing (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ hg.band)) {i j : Fin k} {s t : ℝ}
    (hst : D i s = D j t) (hne : ¬ SameParam i j s t) :
    ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i (s / (2 * Real.pi)) := by
  intro hin
  have hcore : ∀ (i' : Fin k) (s' : ℝ), D i' s' = vertProj (Ψ i' (s' / (2 * Real.pi), 0)) :=
    fun i' s' => hD.1 i' s'
  by_cases hw : InWindow iW tW cW (-(1 / 8)) (9 / 8) j (t / (2 * Real.pi))
  · -- both branches run over the core of a strip: the same point of the same strip
    obtain ⟨l, m, x, hl, hx, hx', hs⟩ := hin
    obtain ⟨l', m', x', hl', hy, hy', ht⟩ := hw
    have hper := hg.band.2.1
    have h1 : D i s = vertProj (σ l (x, 0)) := by
      rw [hcore, hs, ← hl, apply_add_int_of_periodic (hper (iW l)) m]
      exact hg.vertProj_core l hx hx'
    have h2 : D j t = vertProj (σ l' (x', 0)) := by
      rw [hcore, ht, ← hl', apply_add_int_of_periodic (hper (iW l')) m']
      exact hg.vertProj_core l' hy hy'
    obtain ⟨rfl, rfl⟩ := hσ.core_injective hθ hx hx' hy hy' (by rw [← h1, ← h2, hst])
    refine hne ⟨hl.symm.trans hl', m - m', ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have h3 : s / (2 * Real.pi) - t / (2 * Real.pi) = m - m' := by
      rw [hs, ht]
      ring
    rw [Int.cast_sub, ← h3]
    field_simp
  · -- otherwise the second branch lies over the open disc of radius `5/8`, the first does not
    have h2 := hg.core j _ hw
    have h3 := hg.le_radius_of_inWindow hσ hin
    rw [sq_add_sq_eq_of_vertProj_eq ((hcore i s).symm.trans (hst.trans (hcore j t)))] at h3
    linarith

/-! ### The straightened crossing -/

/-- A larger piece of the windows contains a smaller one. -/
theorem InWindow.mono {k : ℕ} {iW : Fin n → Fin k} {tW cW : Fin n → ℝ} {a b a' b' : ℝ}
    {i : Fin k} {s : ℝ} (h : InWindow iW tW cW a b i s) (ha : a' ≤ a) (hb : b ≤ b') :
    InWindow iW tW cW a' b' i s := by
  obtain ⟨l, m, x, hl, hax, hxb, hs⟩ := h
  exact ⟨l, m, x, hl, ha.trans hax, hxb.trans hb, hs⟩

namespace IsStraightCrossing

variable {k : ℕ} {D : PlaneDiagram k}
  {g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
  {i₁ i₂ : Fin k} {θ₁ θ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ v₁ v₂ σ' r₀ : ℝ}

/-- The sign of the second branch is not zero. -/
theorem sign_ne_zero (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀) : σ' ≠ 0 := by
  rintro rfl
  have := hs.sign
  simp at this

/-- The image of the first branch, at the parameters of its window up to the period. -/
theorem apply_fst (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀) {ϑ : ℝ}
    (hϑ : |ϑ| ≤ ρ) (m : ℤ) :
    g (D i₁ (θ₁ + ϑ + m * (2 * Real.pi))) = x₀ + !₂[v₁ * ϑ, 0] := by
  rw [(D.periodic i₁).int_mul m]
  exact hs.fst ϑ hϑ

/-- The image of the second branch, at the parameters of its window up to the period. -/
theorem apply_snd (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀) {ϑ : ℝ}
    (hϑ : |ϑ| ≤ ρ) (m : ℤ) :
    g (D i₂ (θ₂ + ϑ + m * (2 * Real.pi))) = x₀ + !₂[0, σ' * v₂ * ϑ] := by
  rw [(D.periodic i₂).int_mul m]
  exact hs.snd ϑ hϑ

/-- The two centres are a double point of the diagram. -/
theorem cross (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀) :
    D i₁ θ₁ = D i₂ θ₂ := by
  have h1 := hs.fst 0 (by simpa using hs.pos.1.le)
  have h2 := hs.snd 0 (by simpa using hs.pos.1.le)
  simp only [add_zero, mul_zero] at h1 h2
  exact g.injective (h1.trans h2.symm)

/-- The two windows are disjoint when the two centres are different parameter points. -/
theorem not_inCross_both (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀)
    (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) {i : Fin k} {t : ℝ} (h₁ : InCross i₁ θ₁ ρ i t)
    (h₂ : InCross i₂ θ₂ ρ i t) : False := by
  obtain ⟨hi₁, ϑ, m, hϑ, ht⟩ := h₁
  obtain ⟨hi₂, ϑ', m', hϑ', ht'⟩ := h₂
  have e1 := hs.apply_fst hϑ m
  have e2 := hs.apply_snd hϑ' m'
  rw [← ht, ← hi₁] at e1
  rw [← ht', ← hi₂] at e2
  obtain ⟨ha, hb⟩ := KauffmanSphere.eq_zero_of_axes_eq (e1.symm.trans e2)
  have h0 : ϑ = 0 := (mul_eq_zero.1 ha).resolve_left hs.pos.2.1.ne'
  have h0' : ϑ' = 0 :=
    (mul_eq_zero.1 hb).resolve_left (mul_ne_zero hs.sign_ne_zero hs.pos.2.2.1.ne')
  refine hne ⟨hi₁.symm.trans hi₂, m' - m, ?_⟩
  have : θ₁ + ϑ + m * (2 * Real.pi) = θ₂ + ϑ' + m' * (2 * Real.pi) := ht.symm.trans ht'
  rw [h0, h0'] at this
  push_cast
  linarith

/-- **A double point in the first window is the crossing.**  If a parameter point of the window
of radius `r` of the first branch has the same image as another parameter point, it is the
centre of the first branch and the other one is the centre of the second. -/
theorem sameParam_of_double_fst (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀)
    {r : ℝ} (hr : r ≤ ρ) (hr₀ : v₁ * r ≤ r₀) {i j : Fin k} {t t' : ℝ} (h : D i t = D j t')
    (hne : ¬ SameParam i j t t') (hc : InCross i₁ θ₁ r i t) :
    SameParam i i₁ t θ₁ ∧ SameParam j i₂ t' θ₂ := by
  obtain ⟨hi, ϑ, m, hϑ, ht⟩ := hc
  have e1 := hs.apply_fst (hϑ.trans hr) m
  rw [← ht, ← hi, h] at e1
  have hv₁ := hs.pos.2.1
  have hsq0 : |g (D j t') 0 - x₀ 0| ≤ r₀ := by
    rw [e1]
    have : |v₁ * ϑ| ≤ v₁ * r := by
      rw [abs_mul, abs_of_pos hv₁]
      exact mul_le_mul_of_nonneg_left hϑ hv₁.le
    simpa using this.trans hr₀
  have hsq1 : |g (D j t') 1 - x₀ 1| ≤ r₀ := by
    rw [e1]
    simpa using hs.pos.2.2.2.le
  obtain ⟨ϑ', m', hϑ', hcase⟩ := hs.sep j t' hsq0 hsq1
  rcases hcase with ⟨hj, ht'⟩ | ⟨hj, ht'⟩
  · exfalso
    have e2 := hs.apply_fst hϑ' m'
    rw [← ht', ← hj, e1] at e2
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (add_left_cancel e2)
    simp only [Matrix.cons_val_zero] at h0
    have hϑϑ : ϑ = ϑ' := mul_left_cancel₀ hv₁.ne' h0
    refine hne ⟨hi.trans hj.symm, m - m', ?_⟩
    rw [ht, ht', hϑϑ]
    push_cast
    ring
  · have e2 := hs.apply_snd hϑ' m'
    rw [← ht', ← hj, e1] at e2
    obtain ⟨ha, hb⟩ := KauffmanSphere.eq_zero_of_axes_eq e2
    have h0 : ϑ = 0 := (mul_eq_zero.1 ha).resolve_left hv₁.ne'
    have h0' : ϑ' = 0 :=
      (mul_eq_zero.1 hb).resolve_left (mul_ne_zero hs.sign_ne_zero hs.pos.2.2.1.ne')
    exact ⟨⟨hi, m, by rw [ht, h0]; ring⟩, ⟨hj, m', by rw [ht', h0']; ring⟩⟩

/-- **A double point in the second window is the crossing.** -/
theorem sameParam_of_double_snd (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀)
    {r : ℝ} (hr : r ≤ ρ) (hr₀ : v₂ * r ≤ r₀) {i j : Fin k} {t t' : ℝ} (h : D i t = D j t')
    (hne : ¬ SameParam i j t t') (hc : InCross i₂ θ₂ r i t) :
    SameParam i i₂ t θ₂ ∧ SameParam j i₁ t' θ₁ := by
  obtain ⟨hi, ϑ, m, hϑ, ht⟩ := hc
  have e1 := hs.apply_snd (hϑ.trans hr) m
  rw [← ht, ← hi, h] at e1
  have hv₂ := hs.pos.2.2.1
  have hσ := hs.sign_ne_zero
  have hsq0 : |g (D j t') 0 - x₀ 0| ≤ r₀ := by
    rw [e1]
    simpa using hs.pos.2.2.2.le
  have hsq1 : |g (D j t') 1 - x₀ 1| ≤ r₀ := by
    rw [e1]
    have : |σ' * v₂ * ϑ| ≤ v₂ * r := by
      rw [abs_mul, abs_mul, hs.sign, one_mul, abs_of_pos hv₂]
      exact mul_le_mul_of_nonneg_left hϑ hv₂.le
    simpa using this.trans hr₀
  obtain ⟨ϑ', m', hϑ', hcase⟩ := hs.sep j t' hsq0 hsq1
  rcases hcase with ⟨hj, ht'⟩ | ⟨hj, ht'⟩
  · have e2 := hs.apply_fst hϑ' m'
    rw [← ht', ← hj, e1] at e2
    obtain ⟨ha, hb⟩ := KauffmanSphere.eq_zero_of_axes_eq e2.symm
    have h0' : ϑ' = 0 := (mul_eq_zero.1 ha).resolve_left hs.pos.2.1.ne'
    have h0 : ϑ = 0 := (mul_eq_zero.1 hb).resolve_left (mul_ne_zero hσ hv₂.ne')
    exact ⟨⟨hi, m, by rw [ht, h0]; ring⟩, ⟨hj, m', by rw [ht', h0']; ring⟩⟩
  · exfalso
    have e2 := hs.apply_snd hϑ' m'
    rw [← ht', ← hj, e1] at e2
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) (add_left_cancel e2)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hϑϑ : ϑ = ϑ' := mul_left_cancel₀ (mul_ne_zero hσ hv₂.ne') h1
    refine hne ⟨hi.trans hj.symm, m - m', ?_⟩
    rw [ht, ht', hϑϑ]
    push_cast
    ring

/-- The image of a point of a window of the first branch, relative to the crossing point. -/
theorem sub_fst (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀) {ϑ : ℝ}
    (hϑ : |ϑ| ≤ ρ) (m : ℤ) :
    g (D i₁ (θ₁ + ϑ + m * (2 * Real.pi))) 0 - x₀ 0 = v₁ * ϑ ∧
      g (D i₁ (θ₁ + ϑ + m * (2 * Real.pi))) 1 - x₀ 1 = 0 := by
  rw [hs.apply_fst hϑ m]
  simp

/-- The image of a point of a window of the second branch, relative to the crossing point. -/
theorem sub_snd (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀) {ϑ : ℝ}
    (hϑ : |ϑ| ≤ ρ) (m : ℤ) :
    g (D i₂ (θ₂ + ϑ + m * (2 * Real.pi))) 0 - x₀ 0 = 0 ∧
      g (D i₂ (θ₂ + ϑ + m * (2 * Real.pi))) 1 - x₀ 1 = σ' * v₂ * ϑ := by
  rw [hs.apply_snd hϑ m]
  simp

/-- The image of a window of the first branch lies in a square about the crossing point. -/
theorem abs_sub_le_of_inCross_fst (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀)
    {r c : ℝ} (hr : r ≤ ρ) (hc : v₁ * r ≤ c) {i : Fin k} {t : ℝ} (h : InCross i₁ θ₁ r i t) :
    |g (D i t) 0 - x₀ 0| ≤ c ∧ |g (D i t) 1 - x₀ 1| ≤ c := by
  obtain ⟨hi, ϑ, m, hϑ, ht⟩ := h
  obtain ⟨e0, e1⟩ := hs.sub_fst (hϑ.trans hr) m
  have hv₁ := hs.pos.2.1
  have hc0 : 0 ≤ c := (mul_nonneg hv₁.le ((abs_nonneg ϑ).trans hϑ)).trans hc
  rw [hi, ht, e0, e1, abs_mul, abs_of_pos hv₁, abs_zero]
  exact ⟨(mul_le_mul_of_nonneg_left hϑ hv₁.le).trans hc, hc0⟩

/-- The image of a window of the second branch lies in a square about the crossing point. -/
theorem abs_sub_le_of_inCross_snd (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀)
    {r c : ℝ} (hr : r ≤ ρ) (hc : v₂ * r ≤ c) {i : Fin k} {t : ℝ} (h : InCross i₂ θ₂ r i t) :
    |g (D i t) 0 - x₀ 0| ≤ c ∧ |g (D i t) 1 - x₀ 1| ≤ c := by
  obtain ⟨hi, ϑ, m, hϑ, ht⟩ := h
  obtain ⟨e0, e1⟩ := hs.sub_snd (hϑ.trans hr) m
  have hv₂ := hs.pos.2.2.1
  have hc0 : 0 ≤ c := (mul_nonneg hv₂.le ((abs_nonneg ϑ).trans hϑ)).trans hc
  rw [hi, ht, e0, e1, abs_mul, abs_mul, hs.sign, one_mul, abs_of_pos hv₂, abs_zero]
  exact ⟨hc0, (mul_le_mul_of_nonneg_left hϑ hv₂.le).trans hc⟩

end IsStraightCrossing

/-! ### The heights at the crossings -/

/-- **The order of the heights at the crossings is kept.**  Let the heights `h` of the cores be
changed near the two centres of a straightened crossing: by the fraction `lam * b` of the way to
`ζ₁` near the first centre, and to `ζ₂` near the second, with cut-offs `b` of the two branches.
If the first centre is the higher one and `ζ₂ < ζ₁`, then at every double point of the diagram
the changed heights are in the order of the heights. -/
theorem lt_iff_lt_of_branch_heights {k : ℕ} {D : PlaneDiagram k}
    {g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
    {i₁ i₂ : Fin k} {θ₁ θ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ v₁ v₂ σ' r₀ : ℝ}
    (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀)
    (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ ρ) (hr₁ : v₁ * r ≤ r₀)
    (hr₂ : v₂ * r ≤ r₀) {d₁ d₂ : Fin k → BranchData} (h₁ : IsBranchCutoff i₁ θ₁ r d₁)
    (h₂ : IsBranchCutoff i₂ θ₂ r d₂) {h : Fin k → ℝ → ℝ}
    (hper : ∀ i s (m : ℤ), h i (s + m) = h i s) {ζ₁ ζ₂ lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hz : h i₂ (θ₂ / (2 * Real.pi)) < h i₁ (θ₁ / (2 * Real.pi)))
    (hζ : ζ₂ < ζ₁) {i j : Fin k} {t t' : ℝ} (hst : D i t = D j t')
    (hnp : ¬ SameParam i j t t') :
    (h j (t' / (2 * Real.pi)) +
        (lam * (d₁ j).b (t' / (2 * Real.pi)) * (ζ₁ - h j (t' / (2 * Real.pi))) +
          lam * (d₂ j).b (t' / (2 * Real.pi)) * (ζ₂ - h j (t' / (2 * Real.pi)))) <
      h i (t / (2 * Real.pi)) +
        (lam * (d₁ i).b (t / (2 * Real.pi)) * (ζ₁ - h i (t / (2 * Real.pi))) +
          lam * (d₂ i).b (t / (2 * Real.pi)) * (ζ₂ - h i (t / (2 * Real.pi))))) ↔
      h j (t' / (2 * Real.pi)) < h i (t / (2 * Real.pi)) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hv₁ := hs.pos.2.1
  have hv₂ := hs.pos.2.2.1
  have hr2 : r / 2 ≤ ρ := by linarith
  have hr₁' : v₁ * (r / 2) ≤ r₀ := by nlinarith
  have hr₂' : v₂ * (r / 2) ≤ r₀ := by nlinarith
  -- the height at a parameter point which is a centre
  have hcentre : ∀ {i i₀ : Fin k} {t θ₀ : ℝ}, SameParam i i₀ t θ₀ →
      h i (t / (2 * Real.pi)) = h i₀ (θ₀ / (2 * Real.pi)) := by
    rintro i i₀ t θ₀ ⟨hi, m, hm⟩
    have e : t / (2 * Real.pi) = θ₀ / (2 * Real.pi) + m := by
      field_simp
      linarith
    rw [e, hper, hi]
  -- the cut-offs at the two centres
  have hfst : ∀ {i : Fin k} {t : ℝ}, SameParam i i₁ t θ₁ →
      (d₁ i).b (t / (2 * Real.pi)) = 1 ∧ (d₂ i).b (t / (2 * Real.pi)) = 0 := by
    intro i t hsp
    refine ⟨(h₁.eq_one_of_sameParam hr0.le hsp).2, ?_⟩
    by_contra hb
    have c₂ := h₂.b_supp i _ hb
    rw [two_pi_mul_div_two_pi] at c₂
    exact hs.not_inCross_both hne (inCross_of_sameParam hsp hs.pos.1.le) (c₂.mono hr2)
  have hsnd : ∀ {i : Fin k} {t : ℝ}, SameParam i i₂ t θ₂ →
      (d₂ i).b (t / (2 * Real.pi)) = 1 ∧ (d₁ i).b (t / (2 * Real.pi)) = 0 := by
    intro i t hsp
    refine ⟨(h₂.eq_one_of_sameParam hr0.le hsp).2, ?_⟩
    by_contra hb
    have c₁ := h₁.b_supp i _ hb
    rw [two_pi_mul_div_two_pi] at c₁
    exact hs.not_inCross_both hne (c₁.mono hr2) (inCross_of_sameParam hsp hs.pos.1.le)
  -- the changed heights at the centres are in the same order
  have hkey : h i₂ (θ₂ / (2 * Real.pi)) + lam * (ζ₂ - h i₂ (θ₂ / (2 * Real.pi))) <
      h i₁ (θ₁ / (2 * Real.pi)) + lam * (ζ₁ - h i₁ (θ₁ / (2 * Real.pi))) := by
    rcases le_or_gt lam (1 / 2) with hl | hl
    · nlinarith [mul_pos (sub_pos.2 hz) (by linarith : (0 : ℝ) < 1 - lam),
        mul_nonneg hlam0 (sub_nonneg.2 hζ.le)]
    · nlinarith [mul_pos (sub_pos.2 hζ) (by linarith : (0 : ℝ) < lam),
        mul_nonneg (sub_nonneg.2 hlam1) (sub_nonneg.2 hz.le)]
  have case1 : SameParam i i₁ t θ₁ → SameParam j i₂ t' θ₂ →
      ((h j (t' / (2 * Real.pi)) +
        (lam * (d₁ j).b (t' / (2 * Real.pi)) * (ζ₁ - h j (t' / (2 * Real.pi))) +
          lam * (d₂ j).b (t' / (2 * Real.pi)) * (ζ₂ - h j (t' / (2 * Real.pi)))) <
      h i (t / (2 * Real.pi)) +
        (lam * (d₁ i).b (t / (2 * Real.pi)) * (ζ₁ - h i (t / (2 * Real.pi))) +
          lam * (d₂ i).b (t / (2 * Real.pi)) * (ζ₂ - h i (t / (2 * Real.pi))))) ↔
      h j (t' / (2 * Real.pi)) < h i (t / (2 * Real.pi))) := by
    intro hi hj
    obtain ⟨a1, a2⟩ := hfst hi
    obtain ⟨b1, b2⟩ := hsnd hj
    rw [a1, a2, b1, b2, hcentre hi, hcentre hj]
    constructor
    · intro _
      exact hz
    · intro _
      linarith
  have case2 : SameParam i i₂ t θ₂ → SameParam j i₁ t' θ₁ →
      ((h j (t' / (2 * Real.pi)) +
        (lam * (d₁ j).b (t' / (2 * Real.pi)) * (ζ₁ - h j (t' / (2 * Real.pi))) +
          lam * (d₂ j).b (t' / (2 * Real.pi)) * (ζ₂ - h j (t' / (2 * Real.pi)))) <
      h i (t / (2 * Real.pi)) +
        (lam * (d₁ i).b (t / (2 * Real.pi)) * (ζ₁ - h i (t / (2 * Real.pi))) +
          lam * (d₂ i).b (t / (2 * Real.pi)) * (ζ₂ - h i (t / (2 * Real.pi))))) ↔
      h j (t' / (2 * Real.pi)) < h i (t / (2 * Real.pi))) := by
    intro hi hj
    obtain ⟨a1, a2⟩ := hsnd hi
    obtain ⟨b1, b2⟩ := hfst hj
    rw [a1, a2, b1, b2, hcentre hi, hcentre hj]
    constructor
    · intro hlt
      exfalso
      linarith
    · intro hlt
      exfalso
      linarith
  have hnp' : ¬ SameParam j i t' t := fun hh => hnp hh.symm
  by_cases A₁ : (d₁ i).b (t / (2 * Real.pi)) = 0
  swap
  · have c := h₁.b_supp i _ A₁
    rw [two_pi_mul_div_two_pi] at c
    obtain ⟨hi, hj⟩ := hs.sameParam_of_double_fst hr2 hr₁' hst hnp c
    exact case1 hi hj
  by_cases A₂ : (d₂ i).b (t / (2 * Real.pi)) = 0
  swap
  · have c := h₂.b_supp i _ A₂
    rw [two_pi_mul_div_two_pi] at c
    obtain ⟨hi, hj⟩ := hs.sameParam_of_double_snd hr2 hr₂' hst hnp c
    exact case2 hi hj
  by_cases B₁ : (d₁ j).b (t' / (2 * Real.pi)) = 0
  swap
  · have c := h₁.b_supp j _ B₁
    rw [two_pi_mul_div_two_pi] at c
    obtain ⟨hj, hi⟩ := hs.sameParam_of_double_fst hr2 hr₁' hst.symm hnp' c
    exact case2 hi hj
  by_cases B₂ : (d₂ j).b (t' / (2 * Real.pi)) = 0
  swap
  · have c := h₂.b_supp j _ B₂
    rw [two_pi_mul_div_two_pi] at c
    obtain ⟨hj, hi⟩ := hs.sameParam_of_double_snd hr2 hr₂' hst.symm hnp' c
    exact case1 hi hj
  rw [A₁, A₂, B₁, B₂]
  simp

/-! ### The plateau -/

/-- **A plateau at a straightened crossing.**  Let `Ψ` be a gated family whose cores
project onto the plane diagram `D`, and let the crossing of `D` at `(i₁, θ₁)`, `(i₂, θ₂)`, with
the first branch above, be straightened by the diffeomorphism `g` of the plane.  Then there is a
gated family `Ψ₁` with the same window data, the same isotopy class of the cut and the same
projection `D` of the cores, which has a plateau at the crossing.

The proof works in the frame `F i = liftPlane g ∘ Ψ i`, where the two branches of the cores are
straight.  The heights of the two cores at the crossing are `z₁ > z₂`, and
`z₀ = (z₁ + z₂) / 2`, `η₀ = (z₁ - z₂) / 6`.  The germs `F i` are changed along the two branches
by `Skein.RelKauffmanCylinder.plateauGerm`, with cut-offs around the two parameter points whose
windows lie over the disc of radius `5/8`, off the extended windows of the strips: first the
field goes straight to a vertical field and the part of the germ beyond its first order is
removed, then the heights go straight to `z₀ ± η₀` and the field to the horizontal normal of
the branch.  The projections of the cores do not move and at every crossing the heights stay in
the same order, so the cores stay embedded; the germs stay immersed at the cores by
`Skein.RelKauffmanCylinder.injective_fderiv_plateauGerm_of_cutoff`.  Carried back by the lift of
the inverse of `g`, the family satisfies the hypotheses of
`Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_germ_family`, which gives thin gated
bands along the last germs with the class of the cut of `Ψ`.  For a small half-width these are
the flat strips near the crossing, the points of the thin bands over the square of half-side
`16 w'` have their core point in the square of the straightened crossing, and the column over
that square is carried into the arena. -/
theorem exists_isPlateauCrossing (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ hg.band))
    {g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
    {i₁ i₂ : Fin k} {θ₁ θ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ v₁ v₂ σ' r₀ : ℝ}
    (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) (hov : D.IsOver i₁ θ₁)
    (hs : IsStraightCrossing D g i₁ i₂ θ₁ θ₂ x₀ ρ v₁ v₂ σ' r₀) :
    ∃ (Ψ₁ : Fin k → ℝ × ℝ → E3) (hg₁ : IsGated σ Ψ₁ iW tW cW eW) (ρ' w' z₀ η₀ : ℝ),
      hg.cutClass hσ = hg₁.cutClass hσ ∧ D.IsProjectionOf (coreLink Ψ₁ hg₁.band) ∧
      IsPlateauCrossing Ψ₁ g i₁ i₂ θ₁ θ₂ x₀ v₁ v₂ σ' ρ' w' z₀ η₀ := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨hρ, hv₁, hv₂, hr₀⟩ := hs.pos
  -- the bands and their cores
  have hband := hg.band
  have hΨsm : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => contMDiff_iff_contDiff.1 (hband.1 i)
  have hΨper : ∀ i s τ, Ψ i (s + 1, τ) = Ψ i (s, τ) := hband.2.1
  have hproj : ∀ i t, D i t = vertProj (Ψ i (t / (2 * Real.pi), 0)) := hD.1
  have hprojs : ∀ i s, vertProj (Ψ i (s, 0)) = D i (2 * Real.pi * s) := by
    intro i s
    rw [hproj, mul_div_cancel_left₀ s hπ.ne']
  -- the frame
  have hL : ContDiff ℝ ∞ (liftPlane g) := KauffmanSphere.contDiff_liftPlane g.contDiff
  have hLs : ContDiff ℝ ∞ (liftPlane g.symm) :=
    KauffmanSphere.contDiff_liftPlane g.symm.contDiff
  have hLd : Differentiable ℝ (liftPlane g) := hL.differentiable (by simp)
  have hLsd : Differentiable ℝ (liftPlane g.symm) := hLs.differentiable (by simp)
  obtain ⟨F, hFdef⟩ : ∃ F : Fin k → ℝ × ℝ → E3, ∀ i p, F i p = liftPlane g (Ψ i p) :=
    ⟨fun i p => liftPlane g (Ψ i p), fun _ _ => rfl⟩
  have hFfun : ∀ i, F i = fun p => liftPlane g (Ψ i p) := fun i => funext (hFdef i)
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => by
    rw [hFfun]
    exact hL.comp (hΨsm i)
  have hFper : ∀ i s τ, F i (s + 1, τ) = F i (s, τ) := fun i s τ => by
    rw [hFdef, hFdef, hΨper]
  have hFimm : ∀ i s, Function.Injective (fderiv ℝ (F i) (s, 0)) := by
    intro i s
    have h1 := hband.2.2.1 i s 0 (by simp)
    rw [mfderiv_eq_fderiv] at h1
    rw [hFfun]
    exact injective_fderiv_comp_of_leftInverse hLsd hLd
      (KauffmanSphere.liftPlane_symm_liftPlane g) ((hΨsm i).differentiable (by simp) _) h1
  have hF2 : ∀ i p, F i p 2 = Ψ i p 2 := fun i p => by
    rw [hFdef]
    exact liftPlane_apply_two _ _
  have hF0 : ∀ i s, F i (s, 0) 0 = g (D i (2 * Real.pi * s)) 0 := fun i s => by
    rw [hFdef, ← hprojs]
    exact liftPlane_apply_zero _ _
  have hF1 : ∀ i s, F i (s, 0) 1 = g (D i (2 * Real.pi * s)) 1 := fun i s => by
    rw [hFdef, ← hprojs]
    exact liftPlane_apply_one _ _
  -- the crossing
  have hcross : D i₁ θ₁ = D i₂ θ₂ := hs.cross
  have hne' : ¬ SameParam i₂ i₁ θ₂ θ₁ := fun h => hne h.symm
  have hoff₁ : ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i₁ (θ₁ / (2 * Real.pi)) :=
    hg.not_inWindow_of_crossing hθ hσ hD hcross hne
  have hoff₂ : ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i₂ (θ₂ / (2 * Real.pi)) :=
    hg.not_inWindow_of_crossing hθ hσ hD hcross.symm hne'
  have har₁ : Ψ i₁ (θ₁ / (2 * Real.pi), 0) ∈ arena := hg.inner i₁ _ 0 (by simp)
    fun h => hoff₁ (h.mono (by norm_num) (by norm_num))
  have har₂ : Ψ i₂ (θ₂ / (2 * Real.pi), 0) ∈ arena := hg.inner i₂ _ 0 (by simp)
    fun h => hoff₂ (h.mono (by norm_num) (by norm_num))
  -- the heights
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℝ, z₁ = Ψ i₁ (θ₁ / (2 * Real.pi), 0) 2 := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ℝ, z₂ = Ψ i₂ (θ₂ / (2 * Real.pi), 0) 2 := ⟨_, rfl⟩
  have hz : z₂ < z₁ := by
    rw [hz₁, hz₂]
    exact (hD.2 i₁ i₂ θ₁ θ₂ hcross hne).1 hov
  have hz₁b : |z₁ - 1 / 2| < 3 / 8 := by
    rw [hz₁]
    exact har₁.2
  have hz₂b : |z₂ - 1 / 2| < 3 / 8 := by
    rw [hz₂]
    exact har₂.2
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ, z₀ = (z₁ + z₂) / 2 := ⟨_, rfl⟩
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ℝ, η₀ = (z₁ - z₂) / 6 := ⟨_, rfl⟩
  have hη₀pos : 0 < η₀ := by
    rw [hη₀]
    linarith
  have hζ : z₀ - η₀ < z₀ + η₀ := by linarith
  have hζ₁b : |z₀ + η₀ - 1 / 2| < 3 / 8 := by
    rw [abs_lt] at hz₁b hz₂b ⊢
    constructor <;> linarith
  have hζ₂b : |z₀ - η₀ - 1 / 2| < 3 / 8 := by
    rw [abs_lt] at hz₁b hz₂b ⊢
    constructor <;> linarith
  -- a square about the crossing under the small disc
  have hgx : g (D i₁ θ₁) = x₀ := by
    have h := hs.fst 0 (by simpa using hρ.le)
    rw [add_zero, mul_zero] at h
    rw [h]
    ext j
    fin_cases j <;> simp
  have hsymm0 : g.symm x₀ = D i₁ θ₁ := by
    rw [← hgx]
    exact g.symm_apply_apply _
  obtain ⟨r₁, hr₁, hdisc⟩ := exists_square_sq_radius_lt (f := g.symm) g.symm.continuous
    (x₀ := x₀) (c := (5 / 8) ^ 2) (by
      rw [hsymm0, hproj, PlaneDiagram.vertProj_apply_zero, PlaneDiagram.vertProj_apply_one]
      exact hg.core i₁ _ hoff₁)
  have hdiscΨ : ∀ i s, |g (D i (2 * Real.pi * s)) 0 - x₀ 0| ≤ r₁ →
      |g (D i (2 * Real.pi * s)) 1 - x₀ 1| ≤ r₁ →
      Ψ i (s, 0) 0 ^ 2 + Ψ i (s, 0) 1 ^ 2 < (5 / 8) ^ 2 := by
    intro i s h0 h1
    have := hdisc _ h0 h1
    rw [g.symm_apply_apply, ← hprojs, PlaneDiagram.vertProj_apply_zero,
      PlaneDiagram.vertProj_apply_one] at this
    exact this
  -- the straight cores in the frame
  have hq₁ : ∀ ϑ, |ϑ| ≤ ρ → F i₁ ((θ₁ + ϑ) / (2 * Real.pi), 0) 0 = x₀ 0 + v₁ * ϑ := by
    intro ϑ hϑ
    rw [hF0, two_pi_mul_div_two_pi, hs.fst ϑ hϑ]
    simp
  have hp₁ : ∀ ϑ, |ϑ| ≤ ρ → F i₁ ((θ₁ + ϑ) / (2 * Real.pi), 0) 1 = x₀ 1 := by
    intro ϑ hϑ
    rw [hF1, two_pi_mul_div_two_pi, hs.fst ϑ hϑ]
    simp
  have hq₂ : ∀ ϑ, |ϑ| ≤ ρ →
      F i₂ ((θ₂ + ϑ) / (2 * Real.pi), 0) 1 = x₀ 1 + σ' * v₂ * ϑ := by
    intro ϑ hϑ
    rw [hF1, two_pi_mul_div_two_pi, hs.snd ϑ hϑ]
    simp
  have hp₂ : ∀ ϑ, |ϑ| ≤ ρ → F i₂ ((θ₂ + ϑ) / (2 * Real.pi), 0) 0 = x₀ 0 := by
    intro ϑ hϑ
    rw [hF0, two_pi_mul_div_two_pi, hs.snd ϑ hϑ]
    simp
  obtain ⟨κ₁, hκ₁, e₁, he₁, hwin₁⟩ := exists_branch_window (hF i₁) (hFper i₁) (hFimm i₁)
    (ip := 1) (iq := 0) (fun i => by fin_cases i <;> simp) hρ hv₁.ne' hq₁ hp₁
  obtain ⟨κ₂, hκ₂, e₂, he₂, hwin₂⟩ := exists_branch_window (hF i₂) (hFper i₂) (hFimm i₂)
    (ip := 0) (iq := 1) (fun i => by fin_cases i <;> simp) hρ
    (mul_ne_zero hs.sign_ne_zero hv₂.ne') hq₂ hp₂
  -- the radius of the windows
  obtain ⟨rm, hrm, hrm₁, hrm₀⟩ : ∃ rm : ℝ, 0 < rm ∧ rm ≤ r₁ ∧ rm ≤ r₀ :=
    ⟨min r₁ r₀, lt_min hr₁ hr₀, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hρ₁π, hρ₁e₁, hρ₁e₂, hvρ₁, hvρ₂⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧
      ρ₁ < Real.pi ∧ ρ₁ ≤ e₁ ∧ ρ₁ ≤ e₂ ∧ v₁ * ρ₁ ≤ rm ∧ v₂ * ρ₁ ≤ rm := by
    refine ⟨min (min ρ (Real.pi / 2)) (min (min e₁ e₂) (min (rm / v₁) (rm / v₂))), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hρ (by positivity))
        (lt_min (lt_min he₁ he₂) (lt_min (div_pos hrm hv₁) (div_pos hrm hv₂)))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
        (half_lt_self Real.pi_pos)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (le_div_iff₀' hv₁).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (le_div_iff₀' hv₂).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the cut-offs
  obtain ⟨d₁, hc₁, hd₁⟩ := exists_isBranchCutoff (k := k) i₁ θ₁ hρ₁ hρ₁π κ₁ (z₀ + η₀)
    !₂[0, 1, 0]
  obtain ⟨d₂, hc₂, hd₂⟩ := exists_isBranchCutoff (k := k) i₂ θ₂ hρ₁ hρ₁π κ₂ (z₀ - η₀)
    !₂[-σ', 0, 0]
  have hdisj : ∀ i t, InCross i₁ θ₁ ρ₁ i t → InCross i₂ θ₂ ρ₁ i t → False := fun i t c₁ c₂ =>
    hs.not_inCross_both hne (c₁.mono hρ₁ρ) (c₂.mono hρ₁ρ)
  have hb₁ : ∀ i s, InCross i₁ θ₁ ρ₁ i (2 * Real.pi * s) → IsBranchAt (F i) (d₁ i) 1 0 s := by
    rintro i s ⟨hi, ϑ, m, hϑ, ht⟩
    rw [hi]
    obtain ⟨a1, a2, a3⟩ := hwin₁ s ϑ m (hϑ.trans hρ₁e₁) ht
    obtain ⟨b1, -, b3⟩ := hd₁ i₁
    refine ⟨a1, a2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b1]
      exact hκ₁
    · rw [b3]
      simp
    · rw [b3]
      simp
    · rw [b3]
      simp
    · rw [b1]
      exact a3
  have hb₂ : ∀ i s, InCross i₂ θ₂ ρ₁ i (2 * Real.pi * s) → IsBranchAt (F i) (d₂ i) 0 1 s := by
    rintro i s ⟨hi, ϑ, m, hϑ, ht⟩
    rw [hi]
    obtain ⟨a1, a2, a3⟩ := hwin₂ s ϑ m (hϑ.trans hρ₁e₂) ht
    obtain ⟨b1, -, b3⟩ := hd₂ i₂
    refine ⟨a1, a2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b1]
      exact hκ₂
    · rw [b3]
      simpa using hs.sign_ne_zero
    · rw [b3]
      simp
    · rw [b3]
      simp
    · rw [b1]
      exact a3
  -- the family of germs
  have hdP : ∀ u i, Differentiable ℝ
      (plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u)) := fun u i =>
    differentiable_plateauGerm (hF i) (hc₁.contDiff_a i) (hc₁.contDiff_b i) (hc₂.contDiff_a i)
      (hc₂.contDiff_b i) _ _
  have hperP : ∀ u i s a, plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u) (s + 1, a) =
      plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u) (s, a) := fun u i s a =>
    plateauGerm_add_one (hFper i) (hc₁.periodic_a i) (hc₁.periodic_b i) (hc₂.periodic_a i)
      (hc₂.periodic_b i) _ _ s a
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → Fin k → ℝ × ℝ → E3, ∀ u i p, Φ u i p =
      liftPlane g.symm (plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u) p) :=
    ⟨fun u i p => liftPlane g.symm (plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u) p),
      fun _ _ _ => rfl⟩
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2 := by
    intro i
    have h1 := contDiff_plateauGerm (hF i) (hc₁.contDiff_a i) (hc₁.contDiff_b i)
      (hc₂.contDiff_a i) (hc₂.contDiff_b i)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (stageA q.1, stageB q.1, q.2) :=
      (contDiff_stageA.comp contDiff_fst).prodMk
        ((contDiff_stageB.comp contDiff_fst).prodMk contDiff_snd)
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        plateauGerm (F i) (d₁ i) (d₂ i) (stageA q.1) (stageB q.1) q.2 := h1.comp h2
    have h4 : (fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2) = fun q : ℝ × ℝ × ℝ => liftPlane g.symm
        (plateauGerm (F i) (d₁ i) (d₂ i) (stageA q.1) (stageB q.1) q.2) :=
      funext fun q => hΦdef _ _ _
    rw [h4]
    exact hLs.comp h3
  have hperΦ : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a) := fun u i s a => by
    rw [hΦdef, hΦdef, hperP]
  -- the cores of the family
  have hcoreΦ : ∀ u i s, Φ u i (s, 0) = Ψ i (s, 0) +
      (stageB u * (d₁ i).b s * (z₀ + η₀ - Ψ i (s, 0) 2) +
        stageB u * (d₂ i).b s * (z₀ - η₀ - Ψ i (s, 0) 2)) • upVec := by
    intro u i s
    rw [hΦdef, plateauGerm_core, (hd₁ i).2.1, (hd₂ i).2.1, hF2, hFdef]
    exact liftPlane_symm_liftPlane_add g _ _
  have hvertΦ : ∀ u i s, vertProj (Φ u i (s, 0)) = D i (2 * Real.pi * s) := fun u i s => by
    rw [hcoreΦ, vertProj_add_smul_upVec, hprojs]
  have hΦ0 : ∀ u i s, Φ u i (s, 0) 0 = Ψ i (s, 0) 0 := fun u i s => by
    rw [hcoreΦ, add_smul_upVec_apply_of_ne _ _ (by decide)]
  have hΦ1 : ∀ u i s, Φ u i (s, 0) 1 = Ψ i (s, 0) 1 := fun u i s => by
    rw [hcoreΦ, add_smul_upVec_apply_of_ne _ _ (by decide)]
  have hheight : ∀ u i s, Φ u i (s, 0) 2 = Ψ i (s, 0) 2 +
      (stageB u * (d₁ i).b s * (z₀ + η₀ - Ψ i (s, 0) 2) +
        stageB u * (d₂ i).b s * (z₀ - η₀ - Ψ i (s, 0) 2)) := fun u i s => by
    rw [hcoreΦ, add_smul_upVec_apply_two]
  -- the windows of the crossing lie over the small disc, off the windows of the strips
  have hoff : ∀ i s, InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      ¬ InCross i₁ θ₁ ρ₁ i (2 * Real.pi * s) ∧ ¬ InCross i₂ θ₂ ρ₁ i (2 * Real.pi * s) := by
    intro i s hw
    have hrad := hg.le_radius_of_inWindow hσ hw
    refine ⟨fun c => ?_, fun c => ?_⟩
    · obtain ⟨h0, h1⟩ := hs.abs_sub_le_of_inCross_fst hρ₁ρ (hvρ₁.trans hrm₁) c
      exact absurd (hdiscΨ i s h0 h1) (not_lt.2 hrad)
    · obtain ⟨h0, h1⟩ := hs.abs_sub_le_of_inCross_snd hρ₁ρ (hvρ₂.trans hrm₁) c
      exact absurd (hdiscΨ i s h0 h1) (not_lt.2 hrad)
  have hzero : ∀ i s, InWindow iW tW cW (-(1 / 8)) (9 / 8) i s → ∀ u a,
      plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u) (s, a) = F i (s, a) := by
    intro i s hw u a
    obtain ⟨n₁, n₂⟩ := hoff i s hw
    obtain ⟨a1, b1, -⟩ := hc₁.eq_zero_of_not_inCross hρ₁.le n₁
    obtain ⟨a2, b2, -⟩ := hc₂.eq_zero_of_not_inCross hρ₁.le n₂
    exact plateauGerm_of_eq_zero _ _ _ _ _ a1 b1 a2 b2 a
  have hwinΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a) := by
    intro u _ l x a hx hx' _
    have hw : InWindow iW tW cW (-(1 / 8)) (9 / 8) (iW l) (tW l + cW l * x) :=
      ⟨l, 0, x, rfl, by linarith, by linarith, by simp⟩
    rw [hΦdef, hzero _ _ hw, hFdef]
    exact KauffmanSphere.liftPlane_symm_liftPlane g _
  have himmΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Function.Injective (fderiv ℝ (Φ u i) (s, 0)) := by
    intro u _ i s
    have h1 := injective_fderiv_plateauGerm_of_cutoff hF hFimm hρ₁.le hc₁ hc₂ hdisj
      (by decide) (by decide) (by decide) (by decide) hb₁ hb₂ u i s
    have h2 : Φ u i = fun p => liftPlane g.symm
        (plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u) p) := funext (hΦdef u i)
    rw [h2]
    exact injective_fderiv_comp_of_leftInverse hLd hLsd
      (KauffmanSphere.liftPlane_liftPlane_symm g) (hdP u i _) h1
  have horder : ∀ u, ∀ i j t t', D i t = D j t' → ¬ SameParam i j t t' →
      (D.IsOver i t ↔
        Φ u j (t' / (2 * Real.pi), 0) 2 < Φ u i (t / (2 * Real.pi), 0) 2) := by
    intro u i j t t' hst hnp
    rw [hheight, hheight]
    have hh := lt_iff_lt_of_branch_heights hs hne hρ₁ hρ₁ρ (hvρ₁.trans hrm₀)
      (hvρ₂.trans hrm₀) hc₁ hc₂ (h := fun i s => Ψ i (s, 0) 2)
      (fun i s m => by rw [apply_add_int_of_periodic (hΨper i)]) (stageB_mem u).1
      (stageB_mem u).2 (by rw [← hz₁, ← hz₂]; exact hz) hζ hst hnp
    exact (hD.2 i j t t' hst hnp).trans hh.symm
  have hinjΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', Φ u i (s, 0) = Φ u j (s', 0) →
      i = j ∧ ∃ m : ℤ, s' = s + m := by
    intro u _ i j s s' heq
    have hv : D i (2 * Real.pi * s) = D j (2 * Real.pi * s') := by
      rw [← hvertΦ u i s, ← hvertΦ u j s', heq]
    by_cases hsp : SameParam i j (2 * Real.pi * s) (2 * Real.pi * s')
    · obtain ⟨hij, m, hm⟩ := hsp
      refine ⟨hij, -m, ?_⟩
      have h2 : 2 * Real.pi * (s - s') = 2 * Real.pi * m := by linarith
      have h3 : s - s' = m := mul_left_cancel₀ hπ.ne' h2
      push_cast
      linarith
    · exfalso
      have o1 := horder u i j _ _ hv hsp
      have o2 := horder u j i _ _ hv.symm (fun h => hsp h.symm)
      rw [mul_div_cancel_left₀ _ hπ.ne', mul_div_cancel_left₀ _ hπ.ne'] at o1 o2
      rw [heq] at o1 o2
      have n1 : ¬ D.IsOver i (2 * Real.pi * s) := fun h => lt_irrefl _ (o1.1 h)
      have n2 : ¬ D.IsOver j (2 * Real.pi * s') := fun h => lt_irrefl _ (o2.1 h)
      exact n1 ((D.isOver_xor hv hsp).2 n2)
  have htrΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)) := by
    intro u _ l x hx
    rw [hcoreΦ, vertProj_add_smul_upVec]
    exact hg.transit l x hx
  have harenaΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s →
      Φ u i (s, 0) ∈ arena := by
    intro u _ i s hw
    have hin := hg.inner i s 0 (by simp) hw
    obtain ⟨hl0, hl1⟩ := stageB_mem u
    have hb : (d₁ i).b s = 0 ∨ (d₂ i).b s = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      exact hdisj i _ ((hc₁.b_supp i s hcon.1).mono (by linarith))
        ((hc₂.b_supp i s hcon.2).mono (by linarith))
    refine ⟨?_, ?_⟩
    · rw [hΦ0, hΦ1]
      exact hin.1
    · rw [hheight]
      rcases hb with hb | hb
      · rw [hb, mul_zero, zero_mul, zero_add]
        exact abs_sub_lt_of_convex hin.2 hζ₂b (mul_nonneg hl0 (hc₂.b_mem i s).1)
          (mul_le_one₀ hl1 (hc₂.b_mem i s).1 (hc₂.b_mem i s).2)
      · rw [hb, mul_zero, zero_mul, add_zero]
        exact abs_sub_lt_of_convex hin.2 hζ₁b (mul_nonneg hl0 (hc₁.b_mem i s).1)
          (mul_le_one₀ hl1 (hc₁.b_mem i s).1 (hc₁.b_mem i s).2)
  have hdiskΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2 := by
    intro u _ i s hw
    rw [hΦ0, hΦ1]
    exact hg.core i s hw
  have h0Φ : ∀ i s a, |a| ≤ 1 → Φ 0 i (s, a) = Ψ i (s, a) := by
    intro i s a _
    rw [hΦdef, stageA_zero, stageB_zero, plateauGerm_zero_zero, hFdef]
    exact KauffmanSphere.liftPlane_symm_liftPlane g _
  obtain ⟨w₀, hw₀, hmaster⟩ := hg.exists_cutClass_eq_of_germ_family hθ hσ hΦ hperΦ hwinΦ
    himmΦ hinjΦ htrΦ harenaΦ hdiskΦ h0Φ
  -- the thin bands: the choice of the half-width
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = ρ₁ / 4 := ⟨_, rfl⟩
  have hρ'pos : 0 < ρ' := by
    rw [hρ']
    linarith
  obtain ⟨ε₁, hε₁, hε₁r, hε₁v₁, hε₁v₂⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ 2 * ε₁ ≤ r₀ ∧
      2 * ε₁ ≤ v₁ * ρ' ∧ 2 * ε₁ ≤ v₂ * ρ' := by
    have h1 : 0 < v₁ * ρ' := mul_pos hv₁ hρ'pos
    have h2 : 0 < v₂ * ρ' := mul_pos hv₂ hρ'pos
    refine ⟨min r₀ (min (v₁ * ρ') (v₂ * ρ')) / 2, half_pos (lt_min hr₀ (lt_min h1 h2)), ?_, ?_,
      ?_⟩
    · linarith [min_le_left r₀ (min (v₁ * ρ') (v₂ * ρ'))]
    · linarith [(min_le_right r₀ (min (v₁ * ρ') (v₂ * ρ'))).trans (min_le_left _ _)]
    · linarith [(min_le_right r₀ (min (v₁ * ρ') (v₂ * ρ'))).trans (min_le_right _ _)]
  obtain ⟨w₁, hw₁, huc⟩ := exists_forall_norm_sub_core_le
    (P := fun p : ℝ × ℝ => fun i => plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) p)
    (continuous_pi fun i => (hdP 1 i).continuous) (fun s τ => funext fun i => hperP 1 i s τ)
    hε₁
  have huc' : ∀ i s a, |a| ≤ w₁ →
      ‖plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, a) -
        plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, 0)‖ ≤ ε₁ := fun i s a ha =>
    (norm_le_pi_norm (fun i => plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, a) -
      plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, 0)) i).trans (huc s a ha)
  obtain ⟨w', hw', hw'w₀, hw'w₁, hw'ε, hw'r⟩ : ∃ w' : ℝ, 0 < w' ∧ w' ≤ w₀ ∧ w' ≤ w₁ ∧
      16 * w' ≤ ε₁ ∧ 16 * w' ≤ r₁ := by
    refine ⟨min (min w₀ w₁) (min (ε₁ / 16) (r₁ / 16)),
      lt_min (lt_min hw₀ hw₁) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ?_, ?_⟩
    · linarith [(min_le_right (min w₀ w₁) (min (ε₁ / 16) (r₁ / 16))).trans (min_le_left _ _)]
    · linarith [(min_le_right (min w₀ w₁) (min (ε₁ / 16) (r₁ / 16))).trans (min_le_right _ _)]
  obtain ⟨π, -, -, hπmem, -, hπoff, hg₁, hclass⟩ := hmaster w' hw' hw'w₀
  have hπpos : ∀ i s, 0 < π i s := fun i s => hw'.trans_le (hπmem i s).1
  -- the points of the thin bands, in the frame
  have hpt : ∀ i s t, liftPlane g (Φ 1 i (s, π i s * t)) =
      plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, π i s * t) := fun i s t => by
    rw [hΦdef]
    exact KauffmanSphere.liftPlane_liftPlane_symm g _
  have hPcore : ∀ i s (j : Fin 3), j ≠ 2 →
      plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, 0) j = F i (s, 0) j :=
    fun i s j hj => by
      rw [plateauGerm_core, add_smul_upVec_apply_of_ne _ _ hj]
  refine ⟨fun i p => Φ 1 i (p.1, π i p.1 * p.2), hg₁, ρ', w', z₀, η₀, hclass, ⟨?_, ?_⟩, ?_⟩
  · -- the projection of the cores
    intro i t
    show D i t = vertProj (Φ 1 i (t / (2 * Real.pi), π i (t / (2 * Real.pi)) * 0))
    rw [mul_zero, hvertΦ, two_pi_mul_div_two_pi]
  · -- the crossings
    intro i j s t hst hnp
    show D.IsOver i s ↔ Φ 1 j (t / (2 * Real.pi), π j (t / (2 * Real.pi)) * 0) 2 <
      Φ 1 i (s / (2 * Real.pi), π i (s / (2 * Real.pi)) * 0) 2
    rw [mul_zero, mul_zero]
    exact horder 1 i j s t hst hnp
  · -- the plateau
    have hsm : ∀ (s ϑ θ₀ : ℝ) (m : ℤ), 2 * Real.pi * s = θ₀ + ϑ + m * (2 * Real.pi) →
        s = (θ₀ + ϑ) / (2 * Real.pi) + m := by
      intro s ϑ θ₀ m h
      field_simp
      linarith
    refine ⟨⟨hw', hη₀pos, hρ'pos⟩, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
    · -- the upper strip
      intro ϑ t hϑ _
      have hϑρ : |ϑ| ≤ ρ := by linarith
      have hc : InCross i₁ θ₁ (ρ₁ / 4) i₁ (2 * Real.pi * ((θ₁ + ϑ) / (2 * Real.pi))) :=
        ⟨rfl, ϑ, 0, by rwa [← hρ'], by rw [two_pi_mul_div_two_pi]; simp⟩
      have ha1 := hc₁.a_one _ _ (hc.mono (by linarith))
      have hb1 := hc₁.b_one _ _ hc
      obtain ⟨ha2, hb2, -⟩ := hc₂.eq_zero_of_not_inCross hρ₁.le
        (fun c => hdisj _ _ (hc.mono (by linarith)) c)
      have hπs : π i₁ ((θ₁ + ϑ) / (2 * Real.pi)) = w' := hπoff i₁ _ fun hw =>
        (hoff i₁ _ (hw.mono (by norm_num) (by norm_num))).1 (hc.mono (by linarith))
      show liftPlane g (Φ 1 i₁ ((θ₁ + ϑ) / (2 * Real.pi),
        π i₁ ((θ₁ + ϑ) / (2 * Real.pi)) * t)) = _
      rw [hpt, stageA_one, stageB_one, plateauGerm_one_one _ _ _ ha1 hb1 ha2 hb2, hπs,
        (hd₁ i₁).2.1, (hd₁ i₁).2.2]
      refine KauffmanSphere.ext3 ?_ ?_ ?_
      · simp [upVec_apply_of_ne, hq₁ ϑ hϑρ]
      · simp [upVec_apply_of_ne, hp₁ ϑ hϑρ]
      · simp [upVec_apply_two]
    · -- the lower strip
      intro ϑ t hϑ _
      have hϑρ : |ϑ| ≤ ρ := by linarith
      have hc : InCross i₂ θ₂ (ρ₁ / 4) i₂ (2 * Real.pi * ((θ₂ + ϑ) / (2 * Real.pi))) :=
        ⟨rfl, ϑ, 0, by rwa [← hρ'], by rw [two_pi_mul_div_two_pi]; simp⟩
      have ha1 := hc₂.a_one _ _ (hc.mono (by linarith))
      have hb1 := hc₂.b_one _ _ hc
      obtain ⟨ha2, hb2, -⟩ := hc₁.eq_zero_of_not_inCross hρ₁.le
        (fun c => hdisj _ _ c (hc.mono (by linarith)))
      have hπs : π i₂ ((θ₂ + ϑ) / (2 * Real.pi)) = w' := hπoff i₂ _ fun hw =>
        (hoff i₂ _ (hw.mono (by norm_num) (by norm_num))).2 (hc.mono (by linarith))
      show liftPlane g (Φ 1 i₂ ((θ₂ + ϑ) / (2 * Real.pi),
        π i₂ ((θ₂ + ϑ) / (2 * Real.pi)) * t)) = _
      rw [hpt, stageA_one, stageB_one, plateauGerm_comm,
        plateauGerm_one_one _ _ _ ha1 hb1 ha2 hb2, hπs, (hd₂ i₂).2.1, (hd₂ i₂).2.2]
      refine KauffmanSphere.ext3 ?_ ?_ ?_
      · simp [upVec_apply_of_ne, hp₂ ϑ hϑρ]
        ring
      · simp [upVec_apply_of_ne, hq₂ ϑ hϑρ]
      · simp [upVec_apply_two]
    · -- nothing else over the square
      intro i s t ht h0 h1
      change |liftPlane g (Φ 1 i (s, π i s * t)) 0 - x₀ 0| ≤ 16 * w' at h0
      change |liftPlane g (Φ 1 i (s, π i s * t)) 1 - x₀ 1| ≤ 16 * w' at h1
      rw [hpt] at h0 h1
      have hat : |π i s * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos (hπpos i s)]
        exact mul_le_one₀ (hπmem i s).2 (abs_nonneg t) ht
      by_cases hw : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s
      · exfalso
        have hw8 : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s :=
          hw.mono (by norm_num) (by norm_num)
        rw [hzero i s hw8, hFdef] at h0 h1
        rw [liftPlane_apply_zero] at h0
        rw [liftPlane_apply_one] at h1
        have hrad := hg.le_radius_of_inWindow_band hσ hw hat
        have hd := hdisc _ (h0.trans hw'r) (h1.trans hw'r)
        rw [g.symm_apply_apply, PlaneDiagram.vertProj_apply_zero,
          PlaneDiagram.vertProj_apply_one] at hd
        exact absurd hd (not_lt.2 hrad)
      · rw [hπoff i s hw] at h0 h1
        have hat' : |w' * t| ≤ w₁ := by
          rw [abs_mul, abs_of_pos hw']
          exact (mul_le_of_le_one_right hw'.le ht).trans hw'w₁
        have hn := huc' i s (w' * t) hat'
        have hn0 := (PiLp.norm_apply_le
          (plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, w' * t) -
            plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, 0)) 0).trans hn
        have hn1 := (PiLp.norm_apply_le
          (plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, w' * t) -
            plateauGerm (F i) (d₁ i) (d₂ i) (stageA 1) (stageB 1) (s, 0)) 1).trans hn
        rw [Real.norm_eq_abs, PiLp.sub_apply, hPcore i s 0 (by decide), hF0] at hn0
        rw [Real.norm_eq_abs, PiLp.sub_apply, hPcore i s 1 (by decide), hF1] at hn1
        -- the core point lies in the square of half-side `16 w' + ε₁`
        have hc0 : |g (D i (2 * Real.pi * s)) 0 - x₀ 0| ≤ 16 * w' + ε₁ := by
          rw [abs_le] at h0 hn0 ⊢
          constructor <;> linarith [h0.1, h0.2, hn0.1, hn0.2]
        have hc1 : |g (D i (2 * Real.pi * s)) 1 - x₀ 1| ≤ 16 * w' + ε₁ := by
          rw [abs_le] at h1 hn1 ⊢
          constructor <;> linarith [h1.1, h1.2, hn1.1, hn1.2]
        obtain ⟨ϑ, m, hϑ, hcase⟩ := hs.sep i (2 * Real.pi * s) (by linarith) (by linarith)
        rcases hcase with ⟨hi, ht'⟩ | ⟨hi, ht'⟩
        · obtain ⟨e0, -⟩ := hs.sub_fst hϑ m
          rw [← ht', ← hi] at e0
          have hϑ' : |ϑ| ≤ ρ' := by
            rw [e0, abs_mul, abs_of_pos hv₁] at hc0
            exact le_of_mul_le_mul_left (by linarith) hv₁
          exact ⟨ϑ, m, hϑ', Or.inl ⟨hi, hsm s ϑ θ₁ m ht'⟩⟩
        · obtain ⟨-, e1⟩ := hs.sub_snd hϑ m
          rw [← ht', ← hi] at e1
          have hϑ' : |ϑ| ≤ ρ' := by
            rw [e1, abs_mul, abs_mul, hs.sign, one_mul, abs_of_pos hv₂] at hc1
            exact le_of_mul_le_mul_left (by linarith) hv₂
          exact ⟨ϑ, m, hϑ', Or.inr ⟨hi, hsm s ϑ θ₂ m ht'⟩⟩
    · -- the column over the square
      intro p h0 h1 h2
      have hd := hdisc (vertProj p)
        (by rw [PlaneDiagram.vertProj_apply_zero]; exact h0.trans hw'r)
        (by rw [PlaneDiagram.vertProj_apply_one]; exact h1.trans hw'r)
      rw [← liftPlane_apply_zero, ← liftPlane_apply_one] at hd
      refine ⟨⟨?_, ?_⟩, hd⟩
      · have : ((5 : ℝ) / 8) ^ 2 ≤ (7 / 8) ^ 2 := by norm_num
        linarith
      · rw [liftPlane_apply_two]
        rw [abs_lt] at hz₁b hz₂b ⊢
        rw [abs_le] at h2
        constructor <;> linarith [h2.1, h2.2]

end RelKauffmanCylinder

end Skein
