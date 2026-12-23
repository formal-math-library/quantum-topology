import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Lift
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Torus.LineFamily
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Strip

/-!
# Families of parallel graphs on the torus

The graphs `v = β u + 2πk/N`, for a `β` that gains `2π r` in each turn, are the images of
parallel curves of slope `r` under a shear that is isotopic to the identity.

## Main results

* `Canon.ConnectedSumSurface.isRepresentedBy_lineTrace`
* `Canon.ConnectedSumSurface.natCard_connectedComponents_lineTrace`
-/

noncomputable section

open Set Topology
open scoped Real
open Canon.TorusExamples (expPair)

namespace Canon.ConnectedSumSurface

variable {β : ℝ → ℝ} {r : ℚ} {N : ℕ}

/-- The graphs are a sheared level set of a character of the torus. -/
theorem exists_lineTrace_eq (hβ : Continuous β)
    (hβp : ∀ u, β (u + 2 * π) = β u + 2 * π * r) (hN : 0 < N) (hr : r.den ∣ N) :
    ∃ (g : ℕ) (h : Torus ≃ₜ Torus), 0 < g ∧ N = r.den * g ∧ AreIsotopic (Homeomorph.refl Torus) h ∧
      {z | ∃ w : ℝ × ℝ, expPair w = z ∧ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / N)} =
        h '' TorusLineFamily.level (g * r.num) (g * -(r.den : ℤ)) 1 := by
  obtain ⟨g, rfl⟩ := hr
  obtain ⟨φ, hφ⟩ := exists_circle_lift (d := fun u => β u - r * u) (by fun_prop)
    fun u => by simp only [hβp]; ring
  obtain ⟨h, hiso, hh⟩ := exists_fibreRotation φ
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hN).ne'
  have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
  have hrn : (r : ℝ) * r.den = r.num := by
    exact_mod_cast r.mul_den_eq_num
  have hlevel : ∀ u s : ℝ, expPair (u, s) ∈
      TorusLineFamily.level (g * r.num) (g * -(r.den : ℤ)) 1 ↔
        ∃ k : ℤ, s = r * u + k * (2 * π / (r.den * g : ℕ)) := fun u s => by
    show Circle.exp u ^ _ * Circle.exp s ^ _ = 1 ↔ _
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, Circle.exp_eq_one]
    simp only [zsmul_eq_mul]
    push_cast
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      push_cast
      field_simp
      linear_combination -hk - (g : ℝ) * u * hrn
    · rintro ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      push_cast
      field_simp
      linear_combination -(g : ℝ) * u * hrn
  refine ⟨g, h, Nat.pos_of_mul_pos_left hN, rfl, hiso, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨u, v⟩, rfl, k, hk⟩
    obtain rfl : v = β u + k * (2 * π / (r.den * g : ℕ)) := hk
    refine ⟨expPair (u, r * u + k * (2 * π / (r.den * g : ℕ))), (hlevel u _).2 ⟨k, rfl⟩, ?_⟩
    rw [hh]
    refine Prod.ext rfl ?_
    show Circle.exp _ * Circle.exp (φ (Circle.exp u)) = Circle.exp _
    rw [hφ, ← Circle.exp_add]
    congr 1
    ring
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu⟩ := Circle.exp_surjective y.1
    obtain ⟨s, hs⟩ := Circle.exp_surjective y.2
    obtain rfl : y = expPair (u, s) := Prod.ext hu.symm hs.symm
    obtain ⟨k, rfl⟩ := (hlevel u s).1 hy
    refine ⟨(u, β u + k * (2 * π / (r.den * g : ℕ))), ?_, k, rfl⟩
    rw [hh]
    refine Prod.ext rfl ?_
    show Circle.exp _ = Circle.exp _ * Circle.exp (φ (Circle.exp u))
    rw [hφ, ← Circle.exp_add]
    congr 1
    ring

/-- Each component of the family of graphs has slope `r`. -/
theorem isRepresentedBy_lineTrace (hβ : Continuous β)
    (hβp : ∀ u, β (u + 2 * π) = β u + 2 * π * r) (hN : 0 < N) (hr : r.den ∣ N) {z : Torus}
    (hz : z ∈ {z | ∃ w : ℝ × ℝ, expPair w = z ∧ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / N)}) :
    (Slope.ofRat r).IsRepresentedBy (connectedComponentIn
      {z | ∃ w : ℝ × ℝ, expPair w = z ∧ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / N)} z) := by
  obtain ⟨g, h, hg, -, hiso, hZ⟩ := exists_lineTrace_eq hβ hβp hN hr
  rw [hZ] at hz ⊢
  obtain ⟨y, hy, rfl⟩ := hz
  rw [← h.image_connectedComponentIn hy]
  refine Slope.IsRepresentedBy.image ?_ hiso
  have := TorusLineFamily.isRepresentedBy_component
    (A := r.num) (B := -(r.den : ℤ)) (v := 1) (Rat.isCoprime_num_den r).neg_right hg hy
  simp only [neg_neg] at this
  exact this

/-- The number of components times the denominator of the slope is the number of graphs in a turn
of the meridian. -/
theorem natCard_connectedComponents_lineTrace (hβ : Continuous β)
    (hβp : ∀ u, β (u + 2 * π) = β u + 2 * π * r) (hN : 0 < N) (hr : r.den ∣ N) :
    r.den * Nat.card (ConnectedComponents
      {z | ∃ w : ℝ × ℝ, expPair w = z ∧ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / N)}) = N := by
  obtain ⟨g, h, hg, hNg, -, hZ⟩ := exists_lineTrace_eq hβ hβp hN hr
  rw [hZ, ← natCard_connectedComponents_congr (h.image _),
    TorusLineFamily.natCard_connectedComponents (Rat.isCoprime_num_den r).neg_right hg, hNg]

end Canon.ConnectedSumSurface

end
