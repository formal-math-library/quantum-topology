/-
The three-sphere as a Seifert manifold with fibres of multiplicity 2 and 3.
-/
import Canon.Lemmas.Links3.Seifert.LinearGluing
import Canon.Lemmas.Manifold3.DehnFillingAnnulus
import Canon.Manifold.Orientation.Sphere

/-!
# The three-sphere from an annulus times the circle

The three-sphere is made from the product of an annulus and the circle by gluing two solid tori with
the slopes `1/2` and `-1/3`.

## Main result

* `Published3.exists_threeSphere_pieces`: the pieces, with linear gluing maps that have any given
  longitudes, and an orientation of the sphere that the product preserves.
-/

open Metric Set Topology Manifold3
open scoped Manifold

namespace Published3

/-- The three-sphere is a Dehn filling of the annulus times the circle with the slopes `1/2`,
`-1/3`. -/
theorem exists_isDehnFillingVia_threeSphere :
    ∃ j : holedAnnulus 0 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsDehnFillingVia j (boundaryTorus 0) fun i u =>
        (boundaryCircle 0 i (u ^ (![2, 3] i : ℤ)), u ^ (![1, -1] i : ℤ)) := by
  have h0 : holedAnnulus 0 = closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4) := by simp [holedAnnulus]
  have hn : ∀ {r : ℝ}, 0 ≤ r → ∀ u : Circle, ‖((r : ℝ) : ℂ) * u‖ = r := fun hr u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  refine ((isDehnFilling_annulus_pair_sphere_iff
    ((Homeomorph.setCongr h0).prodCongr (Homeomorph.refl Circle)) 1 2 (-1) (-3) ?_ ?_ ?_ ?_).2
      (Or.inr (by norm_num))).2.2
  · ext x
    constructor
    · rintro ⟨u, hu⟩
      show ‖(x.1 : ℂ)‖ = 2
      rw [← hu]
      exact hn zero_le_two u
    · intro hx
      obtain ⟨u, hu⟩ := FurtherProofs.GraphManifold.exists_circle_mul (x.1 : ℂ)
      refine ⟨u, Subtype.ext ?_⟩
      show ((2 : ℝ) : ℂ) * u = x.1
      rw [hu, show ‖(x.1 : ℂ)‖ = 2 from hx]
  · ext x
    constructor
    · rintro ⟨u, hu⟩
      show ‖(x.1 : ℂ)‖ = 1 / 4
      rw [← hu]
      exact hn (by norm_num) u⁻¹
    · intro hx
      obtain ⟨u, hu⟩ := FurtherProofs.GraphManifold.exists_circle_mul (x.1 : ℂ)
      refine ⟨u⁻¹, Subtype.ext ?_⟩
      show ((1 / 4 : ℝ) : ℂ) * (u⁻¹⁻¹ : Circle) = x.1
      rw [inv_inv, hu, show ‖(x.1 : ℂ)‖ = 1 / 4 from hx]
  · intro t
    refine ⟨?_, rfl⟩
    show ((2 : ℝ) : ℂ) * ((t ^ (2 : ℤ) : Circle) : ℂ) = 2 * ((t ^ (2 : ℤ) : Circle) : ℂ)
    norm_num
  · intro t
    refine ⟨?_, rfl⟩
    show ((1 / 4 : ℝ) : ℂ) * (((t ^ (3 : ℤ))⁻¹ : Circle) : ℂ) =
      1 / 4 * ((t ^ (-3 : ℤ) : Circle) : ℂ)
    rw [zpow_neg]
    norm_num

/-- The three-sphere, with one of its orientations, is made of the annulus times the circle and two
solid tori with the slopes `1/2` and `-1/3`, which are glued by linear maps with given
longitudes. -/
theorem exists_threeSphere_pieces {a b : Fin 2 → ℤ}
    (hdet : ∀ i, IsUnit (![1, -1] i * b i - ![2, 3] i * a i)) :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (j : holedAnnulus 0 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (g : Fin 2 → closedBall (0 : ℂ) 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsDehnFillingGluing j g (boundaryTorus 0)
        (fun i u => (boundaryCircle 0 i (u ^ (![2, 3] i : ℤ)), u ^ (![1, -1] i : ℤ))) ∧
      (∀ i u w, g i (torusToSolidTorus (u, w)) =
        j (boundaryCircle 0 i (u ^ (![2, 3] i : ℤ) * w ^ b i), u ^ (![1, -1] i : ℤ) * w ^ a i)) ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∀ y h, f y = j (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2))) ∧
          ∀ y, ⟨y 0, y 1⟩ ∈ interior (holedAnnulus 0) → o.HasLocalSign f y 1 := by
  obtain ⟨j, hj⟩ := exists_isDehnFillingVia_threeSphere
  obtain ⟨g, hg, hb⟩ := exists_linear_tubes hdet hj
  obtain ⟨f, hf, hs | hs⟩ := exists_positive_bundle (Manifold.sphereOrientation 3) hg.1.continuous
    hg.1.injective
  exacts [⟨_, j, g, hg, hb, f, hf, hs⟩, ⟨_, j, g, hg, hb, f, hf, hs⟩]

end Published3
