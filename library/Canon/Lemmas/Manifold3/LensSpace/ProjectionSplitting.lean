/-
The standard splitting of genus one of the target of a projection onto a lens space.
-/
import Canon.Manifold3.Heegaard
import Canon.Manifold3.SolidTorusCore
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus

/-!
# The two solid tori of a projection onto a lens space

Let `π` be the projection of the sphere `S³` of `ℂ²` onto a smooth manifold `M` presented as the
lens space `L(p, q)`, `p ≥ 1` (`Manifold3.IsLensSpaceProjection`).  The images of the two solid
tori `|w| ≤ |z|` and `|z| ≤ |w|` of the sphere form a Heegaard splitting of genus one of `M`, and
the images of the circles `w = 0` and `z = 0` are cores of the first and of the second solid
torus.

## Main results

* `Manifold3.ComplexSphere.exists_homeomorph_solidTorus_swap_core`: in a cyclic quotient of the
  sphere, the image of the circle `w = 0` is a core of the image of `|w| ≤ |z|`.
* `Manifold3.IsLensSpaceProjection.isHeegaardSplitting`,
  `Manifold3.IsLensSpaceProjection.isSolidTorusCore`,
  `Manifold3.IsLensSpaceProjection.isSolidTorusCore_snd`.
-/

open Metric Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3

namespace ComplexSphere

variable {X : Type*} [TopologicalSpace X] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {ζ : Circle} {n : ℕ} {m : ℤ}

/-- In a cyclic quotient of the unit sphere of `ℂ²`, the image of the circle `w = 0` is a core
circle of the solid torus formed by the image of the piece `‖w‖ ≤ ‖z‖`: some homeomorphism of
this image onto `closedBall (0 : ℂ) 1 × Circle` carries it onto the circle `{0} × Circle`.
Hypotheses as in `exists_homeomorph_solidTorus`. -/
theorem exists_homeomorph_solidTorus_swap_core (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      f '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} =
        Subtype.val '' (e ⁻¹' {p | (p.1 : ℂ) = 0}) := by
  obtain ⟨e, he⟩ := exists_homeomorph_solidTorus_swap hf hζ hn hm hfib
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  refine ⟨e, ?_⟩
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := hx
    have hle : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
      rw [hx1, norm_zero]
      exact norm_nonneg _
    refine ⟨⟨f x, mem_image_of_mem f hle⟩, ?_, rfl⟩
    have h := he x hle
    rw [hx1, norm_zero, mul_zero, norm_eq_zero] at h
    exact h
  · rintro ⟨⟨_, x, hx, rfl⟩, hP, rfl⟩
    have h := he x hx
    have hP' : ((e ⟨f x, mem_image_of_mem f hx⟩).1 : ℂ) = 0 := hP
    rw [hP', norm_zero] at h
    refine ⟨x, ?_, rfl⟩
    have h3 : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 0 := by
      rcases mul_eq_zero.mp h.symm with h4 | h4
      · exact absurd h4 h2
      · exact h4
    exact norm_eq_zero.mp h3

end ComplexSphere

namespace IsLensSpaceProjection

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p : ℕ} {q : ℤ} {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- The images of the two solid tori `|w| ≤ |z|` and `|z| ≤ |w|` of the sphere under a projection
onto a lens space `L(p, q)`, `p ≥ 1`, form a Heegaard splitting of genus one. -/
theorem isHeegaardSplitting [T2Space M] (h : IsLensSpaceProjection I p q π) (hp : 0 < p) :
    IsHeegaardSplitting 1
      (π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖})
      (π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) := by
  have hq := h.isQuotientMap
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  have hpq := h.isCoprime hp
  have hfib := h.eq_iff_exists_zpow
  obtain ⟨f, hf⟩ := exists_homeomorph_handlebody_one
  obtain ⟨e₁, he₁⟩ := ComplexSphere.exists_homeomorph_solidTorus_frontier hq hζ hp.ne' hpq hfib
  obtain ⟨e₂, he₂⟩ := ComplexSphere.exists_homeomorph_solidTorus_swap_frontier hq hζ hp.ne' hpq
    hfib
  refine ⟨?_,
    ⟨e₂.trans f.symm, fun P => by rw [he₂ P, Homeomorph.trans_apply, hf, f.apply_symm_apply]⟩,
    ⟨e₁.trans f.symm, fun P => by rw [he₁ P, Homeomorph.trans_apply, hf, f.apply_symm_apply]⟩⟩
  rw [union_comm]
  exact ComplexSphere.image_union_image_eq_univ hq.surjective

/-- The image of the circle `w = 0` of the sphere under a projection onto a lens space `L(p, q)`,
`p ≥ 1`, is a core of the solid torus formed by the image of `|w| ≤ |z|`. -/
theorem isSolidTorusCore (h : IsLensSpaceProjection I p q π) (hp : 0 < p) :
    IsSolidTorusCore
      (π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖})
      (π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0}) :=
  ComplexSphere.exists_homeomorph_solidTorus_swap_core h.isQuotientMap
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp.ne' (h.isCoprime hp) h.eq_iff_exists_zpow

/-- The image of the circle `z = 0` of the sphere under a projection onto a lens space `L(p, q)`,
`p ≥ 1`, is a core of the solid torus formed by the image of `|z| ≤ |w|`. -/
theorem isSolidTorusCore_snd (h : IsLensSpaceProjection I p q π) (hp : 0 < p) :
    IsSolidTorusCore
      (π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖})
      (π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0}) :=
  ComplexSphere.exists_homeomorph_solidTorus_core h.isQuotientMap
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp.ne' (h.isCoprime hp) h.eq_iff_exists_zpow

end IsLensSpaceProjection

end Manifold3
