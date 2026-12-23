/-
Lemmas on the torus for the filtration of a skein algebra by intersection numbers.
-/
import Canon.Lemmas.Skein.TorusEvenSign
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.IntersectionMeridians

/-!
# Simple diagrams of the torus meeting the meridian an even number of times

The sign character of the skein algebra of the torus for the coordinate of the second factor
(`Skein.SkeinAlgebra.sqrtSignChar`, at a parameter with `A + A⁻¹ = 1`) is `1` on the class of
every simple diagram whose geometric intersection number with the meridian `Circle × {1}` is
even, and `-1` on the class of the longitude `{1} × Circle`.  So the class of the longitude is
not a combination of classes of such diagrams when `2 ≠ 0`.

## Main results

* `Skein.TorusEven.sqrtSign_eq_one_of_even_geometricIntersection`: the vertical link over a
  simple diagram of the torus which has an even intersection number with the meridian has sign
  `1` for the coordinate of the second factor.
* `Skein.TorusEven.sqrtSignChar_eq_of_mem_span_even`, `Skein.TorusEven.sqrtSignChar_longitude_ne`:
  the two sign characters agree on the span of the classes of these diagrams and differ on the
  class of the longitude.
* `Skein.TorusEven.curveClass_longitude_notMem_span_of_even`: the class of the longitude is not
  in the span of the classes of the simple diagrams which have an even intersection number with
  the meridian, when `A + A⁻¹ = 1` and `2 ≠ 0`.
* `Skein.TorusEven.skeinAlgebra_one_ne_zero`: the skein algebra of the torus is not zero when
  `A + A⁻¹ = 1` over a non-zero ring.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace TorusEven

/-- **Diagrams meeting the meridian an even number of times have sign `1`.**  A framed link of
the thickened torus whose underlying set is the product of the segment of heights `[-1, 1]` with
a simple diagram which has an even geometric intersection number with the meridian
`Circle × {1}` has sign `1` for the coordinate of the second factor: an even number of its
components wind an odd number of times around the second factor. -/
theorem sqrtSign_eq_one_of_even_geometricIntersection {α : Set (Circle × Circle)}
    (hα : Surface.IsMulticurve α) {m : ℕ} (hm : Even m)
    (hgi : Surface.geometricIntersection α {p : Circle × Circle | p.2 = 1} = m)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
    (hL : (L : Set ((Circle × Circle) × ℝ)) = α ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => ((p.1.2 : Circle) : ℂ)) = 1 := by
  obtain ⟨n, c, hc, hdisj, rfl⟩ := hα
  choose γ₀ hγ₀ using fun i => (hc i).1
  let γ : Fin n → C(Circle, Circle × Circle) := fun i => ⟨γ₀ i, (hγ₀ i).1.continuous⟩
  have hr : ∀ i, range (γ i) = c i := fun i => (hγ₀ i).2
  have hinj : ∀ i, Injective (γ i) := fun i => (hγ₀ i).1.injective
  have hdisj' : Pairwise (onFun Disjoint fun i => range (γ i)) := fun i j hij => by
    show Disjoint (range (γ i)) (range (γ j))
    rw [hr i, hr j]
    exact hdisj hij
  have hU : (⋃ i, range (γ i)) = ⋃ i, c i := iUnion_congr hr
  rw [← hU] at hgi hL
  have hsum := Surface.TorusEven.even_sum_degree_of_even_geometricIntersection hinj hdisj' hm hgi
  rw [FramedLink.sqrtSign_eq_prod_range (fun p : Circle × Circle => ((p.2 : Circle) : ℂ))
    hdisj' L hL, prod_sign_eq_one_of_even_sum Finset.univ
      (fun i => Circle.degree (ContinuousMap.snd.comp (γ i))) _
      fun i _ => pieceSign_range (γ i) (hinj i), if_pos hsum]

/-- **The two sign characters on the diagrams which meet the meridian evenly.**  Let
`A + A⁻¹ = 1`.  The sign character of the skein algebra of the torus for the coordinate of the
second factor and the sign character for the constant function `1` agree on every linear
combination of classes of simple diagrams which have an even geometric intersection number
with the meridian `Circle × {1}`. -/
theorem sqrtSignChar_eq_of_mem_span_even {R : Type*} [CommRing R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    {x : SkeinAlgebra Surface.torusOrientation R A}
    (hx : x ∈ Submodule.span R (curveClass Surface.torusOrientation R A ''
        {α | Surface.IsMulticurve α ∧ ∃ m : ℕ, Even m ∧
          Surface.geometricIntersection α {p : Circle × Circle | p.2 = 1} = m})) :
    SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
        (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) continuous_snd_coe
        (fun p => Circle.coe_ne_zero p.2) hA x =
      SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
        (fun _ : Circle × Circle => (1 : ℂ)) continuous_const (fun _ => one_ne_zero) hA x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨α, ⟨hα, m, hm, hgi⟩, rfl⟩
    rw [curveClass_of_boundaryless]
    rw [SkeinAlgebra.sqrtSignChar_mk, SkeinAlgebra.sqrtSignChar_mk, FramedLink.sqrtSign_one]
    congr 1
    by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ),
        IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ α ×ˢ Icc (-1 : ℝ) 1 = bandSet b
    · exact sqrtSign_eq_one_of_even_geometricIntersection hα hm hgi _ (FramedLink.coe_ofSet h)
    · have e : FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (α ×ˢ Icc (-1 : ℝ) 1) =
          ∅ := by
        unfold FramedLink.ofSet
        rw [dif_neg h]
      rw [e, FramedLink.sqrtSign_empty]
  · rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro r x _ hx
    rw [map_smul, map_smul, hx]

/-- **The two sign characters on the longitude.**  Let `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients.  The sign character of the skein algebra of the torus for the coordinate of the
second factor and the sign character for the constant function `1` differ on the class of the
longitude `{1} × Circle`: the first is `-1` there and the second is `1`. -/
theorem sqrtSignChar_longitude_ne {R : Type*} [CommRing R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
        (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) continuous_snd_coe
        (fun p => Circle.coe_ne_zero p.2) hA
        (curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1}) ≠
      SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
        (fun _ : Circle × Circle => (1 : ℂ)) continuous_const (fun _ => one_ne_zero) hA
        (curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1}) := by
  intro h
  have hcurve : torusCurve 0 1 = {p : Circle × Circle | p.1 = 1} := by
    rw [setOf_fst_eq_one]
    unfold torusCurve
    simp
  have hcoe := coe_ofSet_torusCurve_prod_Icc (p := 0) (q := 1) isCoprime_one_right
    (by norm_num : (-1 : ℝ) < 1)
  rw [hcurve, setOf_fst_eq_one] at hcoe
  rw [curveClass_of_boundaryless] at h
  rw [setOf_fst_eq_one, SkeinAlgebra.sqrtSignChar_mk, SkeinAlgebra.sqrtSignChar_mk,
    FramedLink.sqrtSign_one, sqrtSign_eq_neg_one_of_coe_eq_range_one _ hcoe] at h
  apply h2
  push_cast at h
  linear_combination -h

/-- **The longitude against the diagrams which meet the meridian evenly.**  Let `A + A⁻¹ = 1`
and `2 ≠ 0` in the ring of coefficients.  The class of the longitude `{1} × Circle` in the skein
algebra of the torus is not a linear combination of classes of simple diagrams which have an
even geometric intersection number with the meridian `Circle × {1}`: the sign character for the
coordinate of the second factor and the sign character for the constant function `1` agree on
the class of every such diagram, and they differ on the class of the longitude. -/
theorem curveClass_longitude_notMem_span_of_even {R : Type*} [CommRing R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} ∉
      Submodule.span R (curveClass Surface.torusOrientation R A ''
        {α | Surface.IsMulticurve α ∧ ∃ m : ℕ, Even m ∧
          Surface.geometricIntersection α {p : Circle × Circle | p.2 = 1} = m}) := fun hmem =>
  sqrtSignChar_longitude_ne A hA h2 (sqrtSignChar_eq_of_mem_span_even A hA hmem)

/-- When `A + A⁻¹ = 1` over a ring which is not zero, the skein algebra of the torus is not
zero: a sign character sends its unit to `1`. -/
theorem skeinAlgebra_one_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    (1 : SkeinAlgebra Surface.torusOrientation R A) ≠ 0 := by
  intro h
  have h1 := map_one (SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
    (fun _ : Circle × Circle => (1 : ℂ)) continuous_const (fun _ => one_ne_zero) hA)
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end TorusEven

end Skein
