/-
Vertical bands over the slope curves of the torus are framed links.
-/
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Torus.SlopeParam
import Canon.Skein.Torus

/-!
# Vertical bands over the slope curves of the torus

For coprime integers `p` and `q` the slope-`(p, q)` curve `Skein.torusCurve p q` of the torus
`Circle × Circle` is a smoothly embedded circle, so its product with a segment of heights is a
band in the thickened torus `(Circle × Circle) × ℝ`.  This file proves that such products, and
finite unions of them at pairwise disjoint segments of heights, are swept out by families of
bands in the sense of `Skein.IsBandFamily`: they are framed links.

## Main results

* `Skein.exists_isBandFamily_iUnion_torusCurve_prod_Icc`: a union of products of coprime slope
  curves with pairwise disjoint segments of heights is swept out by a family of bands.
* `Skein.exists_isBandFamily_torusCurve_prod_Icc`: the case of one curve.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- The slope-`(p, q)` curve of the torus is the image of the periodic curve
`Torus.slopeParam p q`. -/
theorem range_slopeParam_eq_torusCurve (p q : ℤ) :
    range (Torus.slopeParam p q) = torusCurve p q :=
  Torus.range_slopeParam p q

/-- Finitely many coprime slope curves of the torus, each taken at its own segment of heights,
the segments being pairwise disjoint: the union of the products is swept out by a family of
bands of the thickened torus. -/
theorem exists_isBandFamily_iUnion_torusCurve_prod_Icc {n : ℕ} (v : Fin n → ℤ × ℤ)
    (hv : ∀ i, IsCoprime (v i).1 (v i).2) {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) :
    ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → (Circle × Circle) × ℝ),
      IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) β ∧
        (⋃ i, torusCurve (v i).1 (v i).2 ×ˢ Icc (a i) (b i)) = bandSet β := by
  have hne : ∀ i, (v i).1 ≠ 0 ∨ (v i).2 ≠ 0 := by
    intro i
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h := hv i
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc
    (I := (𝓡 1).prod (𝓡 1)) (γ := fun i => Torus.slopeParam (v i).1 (v i).2) hab
    (fun i => Torus.contMDiff_slopeParam _ _) (fun i => Torus.periodic_slopeParam _ _)
    (fun i t => Torus.mfderiv_slopeParam_ne_zero (hne i) t)
    (fun i t t' e => (Torus.slopeParam_eq_iff (hv i)).1 e)
    (fun i j hij _ => hsep i j hij)
    (fun i t => BoundarylessManifold.isInteriorPoint)
  refine ⟨k, β, hβ, ?_⟩
  rw [← hset]
  simp only [range_slopeParam_eq_torusCurve]

/-- For coprime `p` and `q`, the product of the slope-`(p, q)` curve of the torus with a segment
of heights is swept out by a family of bands of the thickened torus: it is a framed link. -/
theorem exists_isBandFamily_torusCurve_prod_Icc {p q : ℤ} (h : IsCoprime p q) {a b : ℝ}
    (hab : a < b) :
    ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → (Circle × Circle) × ℝ),
      IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) β ∧
        torusCurve p q ×ˢ Icc a b = bandSet β := by
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_torusCurve_prod_Icc
    (fun _ : Fin 1 => (p, q)) (fun _ => h) (a := fun _ => a) (b := fun _ => b) (fun _ => hab)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  refine ⟨k, β, hβ, ?_⟩
  rw [← hset]
  exact (iUnion_const _).symm

end Skein
