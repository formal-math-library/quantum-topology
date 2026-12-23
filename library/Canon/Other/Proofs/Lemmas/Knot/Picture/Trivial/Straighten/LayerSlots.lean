import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableLayers

/-!
# Layers and sides of numbered ends

Ends carried along the rim of a window keep their layers, and keep their sides of a line that
misses the rim there. A line separates the ends round a circle into two runs.

## Main results

* `LinkCobordism.layer_eq_of_continuousOn`, `LinkCobordism.IsRimMotion.layer_eq`;
* `LinkCobordism.IsRimMotion.side_iff`;
* `Link.IsRimList.not_alternating`.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace Canon

namespace LinkCobordism

/-- Along a path that avoids the levels the layer stays. -/
theorem layer_eq_of_continuousOn {ℓ : Finset ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (hℓ : ∀ x ∈ s, f x 2 ∉ ℓ) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : layer ℓ (f x 2) = layer ℓ (f y 2) := by
  refine hs.constant (f := fun x => layer ℓ (f x 2)) (fun z hz => ?_) hx hy
  have hz2 : ContinuousWithinAt (fun x => f x 2) s z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
      (hf z hz)
  have hc : ContinuousAt (layer ℓ) (f z 2) :=
    continuousAt_const.congr ((eventually_layer_eq (hℓ z hz)).mono fun _ h => h.symm)
  exact ContinuousAt.comp_continuousWithinAt (f := fun x => f x 2) hc hz2

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {n : ℕ}
  {e e' : Fin n → PictureEnd} {ℓ : Finset ℝ}

private theorem mem_columnPiece_of_rim {ξ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hτ : τ ∈ Icc a b)
    (h : (ξ τ, τ) ∈ T.carrier ∧ (ξ τ 0 - c.1) ^ 2 + (ξ τ 1 - c.2) ^ 2 = r ^ 2) :
    (ξ τ, τ) ∈ T.columnPiece c r a b :=
  ⟨h.1, le_of_eq h.2, hτ⟩

/-- Ends carried along the rim keep their layers. -/
theorem IsRimMotion.layer_eq (h : T.IsRimMotion c r a b e e') (hab : a ≤ b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) (j : Fin n) :
    layer ℓ ((e j).1 2) = layer ℓ ((e' j).1 2) := by
  obtain ⟨-, ξ, hξ, hs, ht, hm⟩ := h j
  rw [← hs, ← ht]
  exact layer_eq_of_continuousOn isPreconnected_Icc hξ
    (fun τ hτ => hℓ _ (mem_columnPiece_of_rim hτ (hm τ hτ))) (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)

/-- Ends carried along the rim in a layer in which a line misses it keep their sides of it. -/
theorem IsRimMotion.side_iff (h : T.IsRimMotion c r a b e e') (hab : a ≤ b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) {k : ℕ} {v : ℝ × ℝ →L[ℝ] ℝ} {y : ℝ}
    (hline : ∀ q ∈ T.columnPiece c r a b, ((q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 = r ^ 2) →
      layer ℓ (q.1 2) = k → v (shadowPoint q) ≠ y)
    {j : Fin n} (hk : layer ℓ ((e j).1 2) = k) :
    y < v ((e j).1 0, (e j).1 1) ↔ y < v ((e' j).1 0, (e' j).1 1) := by
  obtain ⟨-, ξ, hξ, hs, ht, hm⟩ := h j
  have hne : ∀ τ ∈ Icc a b, v (ξ τ 0, ξ τ 1) ≠ y := fun τ hτ =>
    hline _ (mem_columnPiece_of_rim hτ (hm τ hτ)) (hm τ hτ).2
      ((layer_eq_of_continuousOn isPreconnected_Icc hξ
        (fun σ hσ => hℓ _ (mem_columnPiece_of_rim hσ (hm σ hσ))) hτ
        (left_mem_Icc.2 hab)).trans (by rw [hs]; exact hk))
  have hc : ContinuousOn (fun τ => v (ξ τ 0, ξ τ 1)) (Icc a b) :=
    v.continuous.comp_continuousOn
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hξ).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hξ))
  rw [← hs, ← ht]
  constructor <;> intro g <;> refine lt_of_not_ge fun g' => ?_
  · obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc' hab hc ⟨g', g.le⟩
    exact hne τ hτ e
  · obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc hab hc ⟨g', g.le⟩
    exact hne τ hτ e

end LinkCobordism

/-- Three increasing angles within a turn give a triangle of positive area. -/
private theorem triangle_pos {x y z : ℝ} (h : x < y) (h' : y < z) (hz : z < x + 2 * π) :
    0 < sin (z - y) + sin (y - x) - sin (z - x) := by
  have ha := sin_pos_of_pos_of_lt_pi (x := (y - x) / 2) (by linarith) (by linarith)
  have hb := sin_pos_of_pos_of_lt_pi (x := (z - y) / 2) (by linarith) (by linarith)
  have hc := sin_pos_of_pos_of_lt_pi (x := (z - x) / 2) (by linarith) (by linarith)
  have key : sin (z - y) + sin (y - x) - sin (z - x) =
      4 * (sin ((y - x) / 2) * sin ((z - y) / 2) * sin ((z - x) / 2)) := by
    rw [show z - x = 2 * ((y - x) / 2 + (z - y) / 2) by ring,
      show (2 : ℝ) * ((y - x) / 2 + (z - y) / 2) / 2 = (y - x) / 2 + (z - y) / 2 by ring,
      show z - y = 2 * ((z - y) / 2) by ring, show y - x = 2 * ((y - x) / 2) by ring,
      sin_two_mul, sin_two_mul, sin_two_mul, sin_add, cos_add,
      show 2 * ((z - y) / 2) / 2 = (z - y) / 2 by ring,
      show 2 * ((y - x) / 2) / 2 = (y - x) / 2 by ring]
    linear_combination
      (-2 * sin ((y - x) / 2) * cos ((y - x) / 2)) * sin_sq_add_cos_sq ((z - y) / 2) +
      (-2 * sin ((z - y) / 2) * cos ((z - y) / 2)) * sin_sq_add_cos_sq ((y - x) / 2)
  rw [key]
  positivity

/-- Four ends round a circle, none on a line, do not alternate between its sides. -/
theorem Link.IsRimList.not_alternating {L : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ}
    {e : Fin k → PictureEnd} (he : L.IsRimList c r e) (v : ℝ × ℝ →L[ℝ] ℝ) (y : ℝ)
    {ι : Fin 4 → Fin k} (hι : StrictMono ι)
    (hne : ∀ i, v ((e (ι i)).1 0, (e (ι i)).1 1) ≠ y) {s : Fin 4 → Bool}
    (hs : ∀ i, s i = true ↔ y < v ((e (ι i)).1 0, (e (ι i)).1 1)) :
    ¬ (s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 2 ≠ s 3) := by
  obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
  set φ : Fin 4 → ℝ := θ ∘ ι
  set f : Fin 4 → ℝ := fun i => v ((e (ι i)).1 0, (e (ι i)).1 1) - y
  have hf : ∀ i, f i = r * v (1, 0) * cos (φ i) + r * v (0, 1) * sin (φ i) + (v c - y) :=
    fun i => by
      have hsplit : ((e (ι i)).1 0, (e (ι i)).1 1) =
          c + (r * cos (φ i)) • ((1 : ℝ), (0 : ℝ)) + (r * sin (φ i)) • ((0 : ℝ), (1 : ℝ)) := by
        rw [hθ]
        ext <;> simp [φ]
      simp only [f, hsplit, map_add, map_smul, smul_eq_mul]
      ring
  rintro ⟨h₀, h₁, h₂⟩
  have e₁ : φ 0 < φ 1 := hmono (hι (by decide))
  have e₂ : φ 1 < φ 2 := hmono (hι (by decide))
  have e₃ : φ 2 < φ 3 := hmono (hι (by decide))
  have hwide : φ 3 < φ 0 + 2 * π := hspan _ _
  have w₀ := triangle_pos e₂ e₃ (by linarith)
  have w₁ := triangle_pos (e₁.trans e₂) e₃ hwide
  have w₂ := triangle_pos e₁ (e₂.trans e₃) hwide
  have w₃ := triangle_pos e₁ e₂ (by linarith)
  have key : (sin (φ 3 - φ 2) + sin (φ 2 - φ 1) - sin (φ 3 - φ 1)) * f 0
      - (sin (φ 3 - φ 2) + sin (φ 2 - φ 0) - sin (φ 3 - φ 0)) * f 1
      + (sin (φ 3 - φ 1) + sin (φ 1 - φ 0) - sin (φ 3 - φ 0)) * f 2
      - (sin (φ 2 - φ 1) + sin (φ 1 - φ 0) - sin (φ 2 - φ 0)) * f 3 = 0 := by
    simp only [hf, sin_sub]
    ring
  have hlt : ∀ i, s i = false → f i < 0 := fun i hi => sub_neg.2 (lt_of_le_of_ne
    (not_lt.1 fun h => by simp [(hs i).2 h] at hi) (hne i))
  have hgt : ∀ i, s i = true → 0 < f i := fun i hi => sub_pos.2 ((hs i).1 hi)
  cases hb : s 0 <;> cases hb' : s 1 <;> cases hb'' : s 2 <;> cases hb''' : s 3 <;>
    simp only [hb, hb', hb'', hb''', ne_eq, not_true_eq_false] at h₀ h₁ h₂
  · nlinarith [mul_neg_of_pos_of_neg w₀ (hlt 0 hb), mul_pos w₁ (hgt 1 hb'),
      mul_neg_of_pos_of_neg w₂ (hlt 2 hb''), mul_pos w₃ (hgt 3 hb''')]
  · nlinarith [mul_pos w₀ (hgt 0 hb), mul_neg_of_pos_of_neg w₁ (hlt 1 hb'),
      mul_pos w₂ (hgt 2 hb''), mul_neg_of_pos_of_neg w₃ (hlt 3 hb''')]

end Canon

end
