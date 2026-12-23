/-
The spin structures of the circle.
-/
import Canon.Manifold.SpinStructure
import Canon.Lemmas.Manifold.CircleTangentLoop
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop

/-!
# The spin structures of the circle

The oriented frame bundle of the unit circle `S¹` of the plane is homotopy equivalent to the
circle: a positive frame at a point is a positive multiple of the unit tangent vector there, and
the segment from the frame to the unit tangent vector is a deformation onto the image of the
tangent loop.  So the fundamental group of the frame bundle is infinite cyclic, and as there is
no rotation loop in dimension one, the spin structures of the circle are the homomorphisms from
an infinite cyclic group to `{1, -1}`: there are exactly two.

## Main statements

* `Manifold.circleFrameHomotopyEquiv`: the homotopy equivalence from the oriented frame bundle
  of the circle to the circle.
* `Manifold.circleFrameGroupEquiv_circleClass`: the class of the tangent loop generates the
  fundamental group of the frame bundle.
* `Manifold.SpinStructureB.natCard_circle`: the circle has exactly two spin structures at every
  base frame.
* `Manifold.SpinStructureB.eq_of_apply_circleClass_eq`: a spin structure of the circle is
  determined by its value on the class of the tangent loop.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

/-- The complex number `a + b i` of absolute value one given by a point `(a, b)` of the unit
circle of the plane. -/
def circleOfPoint : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) where
  toFun x := ⟨⟨(x : EuclideanSpace ℝ (Fin 2)) 0, (x : EuclideanSpace ℝ (Fin 2)) 1⟩, by
    have hx := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hx
    simp only [Real.norm_eq_abs, sq_abs] at hx
    have h2 : ‖(⟨(x : EuclideanSpace ℝ (Fin 2)) 0, (x : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ)‖ ^ 2
        = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith [hx]
    refine mem_sphere_zero_iff_norm.2 ?_
    nlinarith [norm_nonneg (⟨(x : EuclideanSpace ℝ (Fin 2)) 0,
      (x : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (x : EuclideanSpace ℝ (Fin 2)) 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (x : EuclideanSpace ℝ (Fin 2)) 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)

/-- The point of the plane given by the complex number of a point of the unit circle is that
point. -/
theorem circlePoint_circleOfPoint (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circlePoint (circleOfPoint x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> rfl

/-- The complex number of the point of the plane given by a complex number of absolute value one
is that number. -/
theorem circleOfPoint_circlePoint (z : Circle) : circleOfPoint (circlePoint z) = z := by
  apply Circle.ext
  apply Complex.ext <;> rfl

/-- The map from the oriented frame bundle of the circle to the circle of complex numbers that
sends a frame to the complex number of its base point. -/
def circleFrameProj : C(OrientedFrameBundle (sphereOrientation 1), Circle) :=
  circleOfPoint.comp OrientedFrameBundle.proj

/-- The frame of the tangent loop at `z` lies over `z`. -/
theorem circleFrameProj_circleTangentLoop (z : Circle) :
    circleFrameProj (circleTangentLoop z) = z :=
  circleOfPoint_circlePoint z

/-- The oriented frame bundle of the circle is homotopy equivalent to the circle: the base point
map has the tangent loop as a homotopy inverse, since a positive frame is joined to the unit
tangent vector at its base point by a segment of positive frames. -/
def circleFrameHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (OrientedFrameBundle (sphereOrientation 1)) Circle where
  toFun := circleFrameProj
  invFun := circleTangentLoop
  left_inv := by
    have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    refine OrientedFrameBundle.homotopic_of_eq_off _ _ ⟨0, by rw [h1]; norm_num⟩
      (fun p => circlePoint_circleOfPoint p.1.1) fun p i hi => ?_
    exact absurd (Fin.ext (by have := i.2; omega)) hi
  right_inv := by
    have h : circleFrameProj.comp circleTangentLoop = ContinuousMap.id Circle :=
      ContinuousMap.ext circleFrameProj_circleTangentLoop
    rw [h]

/-- The fundamental group of the oriented frame bundle of the circle is infinite cyclic. -/
def circleFrameGroupEquiv (p₀ : OrientedFrameBundle (sphereOrientation 1)) :
    FundamentalGroup (OrientedFrameBundle (sphereOrientation 1)) p₀ ≃* Multiplicative ℤ :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv circleFrameHomotopyEquiv p₀).trans
    (Circle.fundamentalGroupEquiv _)

/-- Under the isomorphism of the fundamental group of the oriented frame bundle of the circle
with the integers, the class of the tangent loop corresponds to `1`: it is a generator. -/
theorem circleFrameGroupEquiv_circleClass :
    circleFrameGroupEquiv (circleTangentLoop 1)
      (FundamentalGroup.circleClass circleTangentLoop) = Multiplicative.ofAdd 1 := by
  have key : ∀ f : C(Circle, Circle), f = ContinuousMap.id Circle →
      Circle.fundamentalGroupEquiv (f 1) (FundamentalGroup.circleClass f) =
        Multiplicative.ofAdd 1 := by
    rintro f rfl
    exact Circle.fundamentalGroupEquiv_circleClass_id
  exact key (circleFrameProj.comp circleTangentLoop)
    (ContinuousMap.ext circleFrameProj_circleTangentLoop)

namespace SpinStructureB

attribute [local instance] connectedSpace_sphere

/-- The spin structures of the circle at a base frame correspond to the elements of `{1, -1}`:
in dimension one every homomorphism from the fundamental group of the frame bundle, an infinite
cyclic group, is a spin structure, and a homomorphism is given by its value on a generator. -/
def circleEquiv (p₀ : OrientedFrameBundle (sphereOrientation 1)) :
    SpinStructureB (sphereOrientation 1) p₀ ≃ ℤˣ :=
  ((Equiv.subtypeUnivEquiv fun ξ p i j h _ _ => absurd (Fin.ext (by
      have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
      have := i.2
      have := j.2
      omega)) h).trans
    (MulEquiv.monoidHomCongrLeftEquiv (circleFrameGroupEquiv p₀))).trans
    (zpowersHom ℤˣ).symm

/-- The circle has exactly two spin structures at every base frame. -/
theorem natCard_circle (p₀ : OrientedFrameBundle (sphereOrientation 1)) :
    Nat.card (SpinStructureB (sphereOrientation 1) p₀) = 2 := by
  rw [Nat.card_congr (circleEquiv p₀), Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The element of `{1, -1}` that corresponds to a spin structure of the circle, at the base
frame of the tangent loop, is its value on the class of the tangent loop. -/
theorem circleEquiv_apply (σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1)) :
    circleEquiv (circleTangentLoop 1) σ =
      σ.1 (FundamentalGroup.circleClass circleTangentLoop) := by
  have h : (circleFrameGroupEquiv (circleTangentLoop 1)).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.circleClass circleTangentLoop :=
    (MulEquiv.symm_apply_eq _).2 circleFrameGroupEquiv_circleClass.symm
  change σ.1 ((circleFrameGroupEquiv (circleTangentLoop 1)).symm (Multiplicative.ofAdd 1)) = _
  rw [h]

/-- A spin structure of the circle is determined by its value on the class of the tangent
loop. -/
theorem eq_of_apply_circleClass_eq
    {σ σ' : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1)}
    (h : σ.1 (FundamentalGroup.circleClass circleTangentLoop) =
      σ'.1 (FundamentalGroup.circleClass circleTangentLoop)) : σ = σ' :=
  (circleEquiv (circleTangentLoop 1)).injective
    ((circleEquiv_apply σ).trans (h.trans (circleEquiv_apply σ').symm))

end SpinStructureB

end Manifold
