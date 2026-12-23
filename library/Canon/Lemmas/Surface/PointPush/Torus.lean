/-
On the torus, dragging a point around a loop by an isotopy gives a diffeomorphism that is
isotopic to the identity relative to the point.
-/
import Canon.Surface.MappingClassGroup
import Canon.Surface.Torus
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.PointPush.Basic

/-!
# Point pushes on the torus are trivial

The torus `Circle × Circle` is a group, and its translations are orientation-preserving
diffeomorphisms.

* `Torus.mulLeft_mem_diffeoGroup`: the translations belong to `Surface.diffeoGroup`.
* `Torus.smoothIsotopicThrough_one_of_isotopy`: if a smooth isotopy `F` of the torus through
  orientation-preserving diffeomorphisms starts at the identity and ends at a map fixing the
  point `x₀`, then its end is smoothly isotopic to the identity through diffeomorphisms fixing
  `x₀`: composing each stage with the translation that brings `F t x₀` back to `x₀` gives such an
  isotopy.
-/

open scoped Manifold ContDiff

namespace Torus

open Surface

/-- Every translation of the torus is an orientation-preserving diffeomorphism. -/
theorem mulLeft_mem_diffeoGroup (c : Circle × Circle) :
    Homeomorph.mulLeft c ∈ diffeoGroup torusOrientation (∅ : Set (Circle × Circle)) := by
  refine ⟨⟨⟨contMDiff_mul_left, contMDiff_mul_left (a := c⁻¹), ?_⟩, ?_⟩, Set.image_empty _⟩
  · exact Manifold.Orientation.Preserves.prodMap
      (Surface.preserves_circleOrientation_mul_left c.1)
      (Surface.preserves_circleOrientation_mul_left c.2)
      ((contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiable one_ne_zero)
      ((contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiable one_ne_zero)
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)

/-- On the torus, the end of a smooth isotopy from the identity that brings the point `x₀` back
to itself is smoothly isotopic to the identity through diffeomorphisms fixing `x₀`. -/
theorem smoothIsotopicThrough_one_of_isotopy {F : ℝ → Circle × Circle ≃ₜ Circle × Circle}
    (hF : ∀ t, F t ∈ diffeoGroup torusOrientation ∅)
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      (fun q : ℝ × (Circle × Circle) => F q.1 q.2))
    (hF0 : F 0 = 1) {x₀ : Circle × Circle} (hx : F 1 x₀ = x₀) :
    SmoothIsotopicThrough ((𝓡 1).prod (𝓡 1)) (diffeoGroup torusOrientation {x₀}) (F 1) 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ → Circle × Circle ≃ₜ Circle × Circle,
      ∀ t, K t = Homeomorph.mulLeft (x₀ * (F t x₀)⁻¹) * F t := ⟨_, fun _ => rfl⟩
  have hKapp : ∀ t x, K t x = x₀ * (F t x₀)⁻¹ * F t x := by
    intro t x
    rw [hK]
    rfl
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      (fun q : ℝ × (Circle × Circle) => K q.1 q.2) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
        (fun q : ℝ × (Circle × Circle) => F q.1 x₀) :=
      hFs.comp (contMDiff_fst.prodMk contMDiff_const)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
        (fun q : ℝ × (Circle × Circle) => x₀ * (F q.1 x₀)⁻¹ * F q.1 q.2) :=
      (contMDiff_const.mul h1.inv).mul hFs
    have h3 : (fun q : ℝ × (Circle × Circle) => K q.1 q.2) =
        fun q : ℝ × (Circle × Circle) => x₀ * (F q.1 x₀)⁻¹ * F q.1 q.2 :=
      funext fun q => hKapp q.1 q.2
    rw [h3]
    exact h2
  refine SmoothIsotopicThrough.symm ⟨K, fun t => ?_, hKs, ?_, ?_⟩
  · rw [mem_diffeoGroup_singleton_iff]
    refine ⟨?_, ?_⟩
    · rw [hK]
      exact mul_mem (mulLeft_mem_diffeoGroup _) (hF t)
    · rw [hKapp, inv_mul_cancel_right]
  · apply Homeomorph.ext
    intro x
    rw [hKapp, hF0]
    show x₀ * x₀⁻¹ * x = x
    rw [mul_inv_cancel, one_mul]
  · apply Homeomorph.ext
    intro x
    rw [hKapp, hx, mul_inv_cancel, one_mul]

end Torus
