/-
Graded vector spaces in the matrix model for the 3-cocycle of a frame of a 2-cocycle with
values in hermitian lines.
-/
import Canon.Lemmas.GroupCohomology.CarryCocycle
import Canon.Lemmas.GroupCohomology.HermitianLineIso
import Canon.Lemmas.GroupCohomology.SignCocycle
import Canon.Lemmas.TensorCat.CubeTwist
import Canon.Lemmas.TensorCat.VecG.Cohomologous

/-!
# The category `Vec_G^ω` of the 3-cocycle of a frame

For a 2-cocycle `τ` on a group `G` with values in hermitian lines, the values of `θ` on a
frame `k` of `τ` are a 3-cocycle `τ.frameValue k` with values in the units of `ℂ`. This file
is about the categories `Vec_G^ω` of the inverses of these 3-cocycles.

* `TensorCat.VecG.isTensorEquivalent_inv_of_eq_mul_coboundary`: 3-cocycles that differ by the
  coboundary of a 2-cochain with values in the circle have tensor equivalent categories.
* `TensorCat.VecG.isTensorEquivalent_frameValue_inv`: two frames give tensor equivalent
  categories, and `TensorCat.VecG.isTensorEquivalent_frameValue_inv_of_iso`: so do frames of
  isomorphic 2-cocycles.
* `TensorCat.VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃`: for the 2-cocycle with
  trivial lines of a 3-cocycle `ω` with values in the circle, every frame gives a category
  tensor equivalent to that of the inverse of `ω`.
* `TensorCat.VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃_one`: for the trivial
  2-cocycle every frame gives a category tensor equivalent to that of the trivial 3-cocycle.
* `TensorCat.VecG.not_isTensorEquivalent_signCocycle_inv`: on the group with two elements,
  the categories of the sign cocycle and of the trivial cocycle are not tensor equivalent.
* `TensorCat.VecG.not_isTensorEquivalent_carryCocycle_inv`: on the group with three elements,
  the categories of the inverse of the carry cocycle and of the carry cocycle are not tensor
  equivalent.
* `TensorCat.VecG.isTensorEquivalent_frameValue` and
  `TensorCat.VecG.isTensorEquivalent_frameValue_ofMulCocycle₃`: the same statements on frames
  for the 3-cocycles themselves in place of their inverses.
-/

namespace TensorCat

namespace VecG

open groupCohomology HermitianLineCocycle

universe v

/-- If a 3-cocycle `ω'` with values in the units of `ℂ` is the product of a 3-cocycle `ω` and
the coboundary of a 2-cochain with values in the circle, then the categories `Vec_G` of the
inverses of `ω` and `ω'` are tensor equivalent. -/
theorem isTensorEquivalent_inv_of_eq_mul_coboundary {G : Type v} [Group G]
    {ω ω' : mulCocycles₃ G ℂˣ} (c : G → G → Circle)
    (h : ∀ x y z, ω'.1 x y z = ω.1 x y z *
      Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹)) :
    IsTensorEquivalent ℂ (VecG ℂ ω⁻¹) (VecG ℂ ω'⁻¹) := by
  refine isTensorEquivalent_of_cohomologous (fun x y => Circle.toUnits (c x y)) fun x y z => ?_
  change (ω'.1 x y z)⁻¹ * Circle.toUnits (c y z) * Circle.toUnits (c x (y * z)) =
    (ω.1 x y z)⁻¹ * Circle.toUnits (c x y) * Circle.toUnits (c (x * y) z)
  rw [h x y z]
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  have h1 := (Circle.toUnits (c y z)).ne_zero
  have h2 := (Circle.toUnits (c x (y * z))).ne_zero
  have h3 := (Circle.toUnits (c x y)).ne_zero
  have h4 := (Circle.toUnits (c (x * y) z)).ne_zero
  have h5 := (ω.1 x y z).ne_zero
  field_simp

/-- If a 3-cocycle `ω'` with values in the units of `ℂ` is the product of a 3-cocycle `ω` and
the coboundary of a 2-cochain with values in the circle, then the categories `Vec_G` of `ω`
and `ω'` are tensor equivalent. -/
theorem isTensorEquivalent_of_eq_mul_coboundary {G : Type v} [Group G]
    {ω ω' : mulCocycles₃ G ℂˣ} (c : G → G → Circle)
    (h : ∀ x y z, ω'.1 x y z = ω.1 x y z *
      Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹)) :
    IsTensorEquivalent ℂ (VecG ℂ ω) (VecG ℂ ω') := by
  refine isTensorEquivalent_of_cohomologous (fun x y => Circle.toUnits (c x y)⁻¹) fun x y z => ?_
  rw [h x y z]
  simp only [map_mul, map_inv]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  have h1 := (Circle.toUnits (c y z)).ne_zero
  have h2 := (Circle.toUnits (c x (y * z))).ne_zero
  have h3 := (Circle.toUnits (c x y)).ne_zero
  have h4 := (Circle.toUnits (c (x * y) z)).ne_zero
  field_simp

/-- The categories `Vec_G^ω` of the inverses of the 3-cocycles of two frames of a 2-cocycle
with values in hermitian lines are tensor equivalent. -/
theorem isTensorEquivalent_frameValue_inv {G : Type v} [Group G] (τ : HermitianLineCocycle G)
    (k k' : τ.Frame) :
    IsTensorEquivalent ℂ
      (VecG ℂ (⟨τ.frameValue k, τ.isMulCocycle₃_frameValue k⟩ : mulCocycles₃ G ℂˣ)⁻¹)
      (VecG ℂ (⟨τ.frameValue k', τ.isMulCocycle₃_frameValue k'⟩ : mulCocycles₃ G ℂˣ)⁻¹) := by
  obtain ⟨c, -, hc⟩ := τ.exists_frameValue_eq_mul k k'
  exact isTensorEquivalent_inv_of_eq_mul_coboundary c hc

/-- The categories `Vec_G^ω` of the inverses of the 3-cocycles of frames of two isomorphic
2-cocycles with values in hermitian lines are tensor equivalent. -/
theorem isTensorEquivalent_frameValue_inv_of_iso {G : Type v} [Group G]
    {τ τ' : HermitianLineCocycle G} (e : τ.Iso τ') (k : τ.Frame) (k' : τ'.Frame) :
    IsTensorEquivalent ℂ
      (VecG ℂ (⟨τ.frameValue k, τ.isMulCocycle₃_frameValue k⟩ : mulCocycles₃ G ℂˣ)⁻¹)
      (VecG ℂ (⟨τ'.frameValue k', τ'.isMulCocycle₃_frameValue k'⟩ : mulCocycles₃ G ℂˣ)⁻¹) := by
  obtain ⟨c, hc⟩ := e.exists_frameValue_eq_mul k k'
  exact isTensorEquivalent_inv_of_eq_mul_coboundary c hc

/-- For the 2-cocycle with trivial lines of a 3-cocycle `ω` with values in the circle, the
category of the inverse of the 3-cocycle of any frame is tensor equivalent to the category
of the inverse of `ω`. -/
theorem isTensorEquivalent_frameValue_inv_ofMulCocycle₃ {G : Type v} [Group G]
    (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) (k : (ofMulCocycle₃ ω hω).Frame) :
    IsTensorEquivalent ℂ
      (VecG ℂ (⟨(ofMulCocycle₃ ω hω).frameValue k,
        (ofMulCocycle₃ ω hω).isMulCocycle₃_frameValue k⟩ : mulCocycles₃ G ℂˣ)⁻¹)
      (VecG ℂ (mulCocycles₃.ofCircle ω hω)⁻¹) := by
  have h := isTensorEquivalent_frameValue_inv (ofMulCocycle₃ ω hω) k (oneFrame ω hω)
  have e : (⟨(ofMulCocycle₃ ω hω).frameValue (oneFrame ω hω),
      (ofMulCocycle₃ ω hω).isMulCocycle₃_frameValue (oneFrame ω hω)⟩ : mulCocycles₃ G ℂˣ) =
      mulCocycles₃.ofCircle ω hω :=
    Subtype.ext (funext fun x => funext fun y => funext fun z =>
      frameValue_ofMulCocycle₃ ω hω x y z)
  rwa [e] at h

/-- For the 2-cocycle with trivial lines of the trivial 3-cocycle, the category of the
inverse of the 3-cocycle of any frame is tensor equivalent to the category `Vec_G` of the
trivial 3-cocycle. -/
theorem isTensorEquivalent_frameValue_inv_ofMulCocycle₃_one {G : Type v} [Group G]
    (k : (ofMulCocycle₃ (1 : G → G → G → Circle) isMulCocycle₃_one).Frame) :
    IsTensorEquivalent ℂ
      (VecG ℂ (⟨(ofMulCocycle₃ (1 : G → G → G → Circle) isMulCocycle₃_one).frameValue k,
        (ofMulCocycle₃ (1 : G → G → G → Circle) isMulCocycle₃_one).isMulCocycle₃_frameValue
          k⟩ : mulCocycles₃ G ℂˣ)⁻¹)
      (VecG ℂ (1 : mulCocycles₃ G ℂˣ)) := by
  have h := isTensorEquivalent_frameValue_inv_ofMulCocycle₃ (1 : G → G → G → Circle)
    isMulCocycle₃_one k
  have e : (mulCocycles₃.ofCircle (1 : G → G → G → Circle) isMulCocycle₃_one)⁻¹ = 1 := by
    rw [inv_eq_one]
    exact Subtype.ext (funext fun x => funext fun y => funext fun z => map_one Circle.toUnits)
  rwa [e] at h

/-- On the group with two elements, the category of graded vector spaces twisted by the
inverse of the sign cocycle is not tensor equivalent to the one twisted by the trivial
cocycle: the twist of the object of the generator is `-1`. -/
theorem not_isTensorEquivalent_signCocycle_inv :
    ¬ IsTensorEquivalent ℂ
      (VecG ℂ (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)⁻¹)
      (VecG ℂ (mulCocycles₃.ofCircle (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
        Multiplicative (ZMod 2) → Circle) isMulCocycle₃_one)⁻¹) := by
  refine not_isTensorEquivalent_of_selfInverseTwist (Multiplicative.ofAdd 1) (by decide) ?_
    (fun y => ?_)
  · intro h
    have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) h
    simp only [Units.val_mul, Subgroup.coe_inv, Pi.inv_apply, Units.val_inv_eq_inv_val,
      mulCocycles₃.coe_ofCircle_apply, signCocycle_gen, signCocycle_one_mid,
      Circle.coe_neg, Circle.coe_one, Units.val_one] at h1
    norm_num at h1
  · apply Units.ext
    simp only [Units.val_mul, Subgroup.coe_inv, Pi.inv_apply, Units.val_inv_eq_inv_val,
      mulCocycles₃.coe_ofCircle_apply, Pi.one_apply, Circle.coe_one, inv_one, mul_one,
      Units.val_one]

/-- On the group with three elements, the category of graded vector spaces twisted by the
inverse of the carry cocycle is not tensor equivalent to the one twisted by the carry cocycle:
the twist of the object of a generator, whose tensor cube is the unit object, is a primitive
third root of unity in the first and its inverse in the second. -/
theorem not_isTensorEquivalent_carryCocycle_inv :
    ¬ IsTensorEquivalent ℂ
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)⁻¹)
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) := by
  refine not_isTensorEquivalent_of_cubeTwist (Multiplicative.ofAdd 1) (by decide) fun y hy => ?_
  have h1 : Circle.toUnits (carryCocycleB y 1 1 * carryCocycleB y (y * y) y * carryCocycleB y y y *
      carryCocycleB 1 1 y) =
      Circle.toUnits (carryCocycleB (Multiplicative.ofAdd 1) 1 1 *
        carryCocycleB (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1)
          (Multiplicative.ofAdd 1) *
        carryCocycleB (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) *
        carryCocycleB 1 1 (Multiplicative.ofAdd 1))⁻¹ := by
    simp only [map_mul, map_inv, mul_inv]
    exact hy
  have h2 : Function.Injective Circle.toUnits := fun a b hab =>
    Circle.ext (congrArg (fun u : ℂˣ => (u : ℂ)) hab)
  have h3 := h2 h1
  have hg := carryCocycle_cube (Multiplicative.ofAdd 1)
  rw [if_neg (by decide)] at hg
  rw [carryCocycle_cube y, hg] at h3
  split_ifs at h3
  · exact cubeRoot_ne_one (inv_eq_one.1 h3.symm)
  · exact cubeRoot_ne_inv h3

/-- The categories `Vec_G^ω` of the 3-cocycles of two frames of a 2-cocycle with values in
hermitian lines are tensor equivalent. -/
theorem isTensorEquivalent_frameValue {G : Type v} [Group G] (τ : HermitianLineCocycle G)
    (k k' : τ.Frame) :
    IsTensorEquivalent ℂ
      (VecG ℂ (⟨τ.frameValue k, τ.isMulCocycle₃_frameValue k⟩ : mulCocycles₃ G ℂˣ))
      (VecG ℂ (⟨τ.frameValue k', τ.isMulCocycle₃_frameValue k'⟩ : mulCocycles₃ G ℂˣ)) := by
  obtain ⟨c, -, hc⟩ := τ.exists_frameValue_eq_mul k k'
  exact isTensorEquivalent_of_eq_mul_coboundary c hc

/-- For the 2-cocycle with trivial lines of a 3-cocycle `ω` with values in the circle, the
category of the 3-cocycle of any frame is tensor equivalent to the category of `ω`. -/
theorem isTensorEquivalent_frameValue_ofMulCocycle₃ {G : Type v} [Group G]
    (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) (k : (ofMulCocycle₃ ω hω).Frame) :
    IsTensorEquivalent ℂ
      (VecG ℂ (⟨(ofMulCocycle₃ ω hω).frameValue k,
        (ofMulCocycle₃ ω hω).isMulCocycle₃_frameValue k⟩ : mulCocycles₃ G ℂˣ))
      (VecG ℂ (mulCocycles₃.ofCircle ω hω)) := by
  have h := isTensorEquivalent_frameValue (ofMulCocycle₃ ω hω) k (oneFrame ω hω)
  have e : (⟨(ofMulCocycle₃ ω hω).frameValue (oneFrame ω hω),
      (ofMulCocycle₃ ω hω).isMulCocycle₃_frameValue (oneFrame ω hω)⟩ : mulCocycles₃ G ℂˣ) =
      mulCocycles₃.ofCircle ω hω :=
    Subtype.ext (funext fun x => funext fun y => funext fun z =>
      frameValue_ofMulCocycle₃ ω hω x y z)
  rwa [e] at h

end VecG

end TensorCat
