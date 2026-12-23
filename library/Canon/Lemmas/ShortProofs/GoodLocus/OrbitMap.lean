/-
Orbit maps of comodule algebras at their points.
-/
import Canon.CharacterStack.Points
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.Lemmas.InvariantTheory.Restriction.Image

/-!
# Orbit maps of comodule algebras

For a comodule algebra `A` over a commutative Hopf algebra `H` the points of `H` act on `A` by
algebra maps, multiplicatively, and the orbit map of a point `x` of `A` is the comorphism
`A → H` whose value at a point `g` is the translate of `x` by `g`.

## Main definitions

* `ShortProofs.GoodLocus.orbitMap`: the orbit map of a point.

## Main results

* `ShortProofs.GoodLocus.point_mul`, `ShortProofs.GoodLocus.point_one`: points act.
* `ShortProofs.GoodLocus.apply_orbitMap`: the defining property.
* `ShortProofs.GoodLocus.isEquivariant_orbitMap`: orbit maps are equivariant.
-/

noncomputable section

open Coalgebra TensorProduct AffineGroup

namespace ShortProofs.GoodLocus

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The unit point acts trivially. -/
theorem point_one (hP : P.IsAlgebraCoaction) :
    hP.point (1 : Points k H k).hom = AlgHom.id k A := by
  refine AlgHom.ext fun a => ?_
  have h1 : ((1 : Points k H k).hom).toLinearMap = Coalgebra.counit := LinearMap.ext fun h => by
    simp
  rw [RightComodule.IsAlgebraCoaction.point_apply, RightComodule.reynolds_apply, h1,
    P.rid_lTensor_counit_coact]
  rfl

/-- A product of points acts as the composite. -/
theorem point_mul (hP : P.IsAlgebraCoaction) (f g : Points k H k) :
    hP.point (f * g).hom = (hP.point f.hom).comp (hP.point g.hom) := by
  refine AlgHom.ext fun a => ?_
  simp only [AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.point_apply,
    RightComodule.reynolds_apply]
  rw [← RightComodule.rid_lTensor_rTensor P.coact g.hom.toLinearMap (P.coact a),
    RightComodule.rid_lTensor_tensor, P.assoc_rTensor_coact]
  generalize P.coact a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul m h =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
      Points.mul_hom, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    generalize comul (R := k) h = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, add_smul, hu, hv]
    | tmul u v => simp [mul_comm]

/-- The orbit map of the point `x`, `a ↦ (g ↦ (x g) a)`. -/
def orbitMap (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) : A →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map x (AlgHom.id k H)).comp hP.algHom)

/-- A functional on the orbit map is its twisted Reynolds operator at the point. -/
theorem apply_orbitMap_linear (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) (φ : H →ₗ[k] k) (a : A) :
    φ (orbitMap hP x a) = x (P.reynolds φ a) := by
  simp only [orbitMap, AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.algHom_apply,
    AlgEquiv.coe_toAlgHom, RightComodule.reynolds_apply]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul m h => simp [mul_comm]

/-- The value of the orbit map at a point is the translated point. -/
theorem apply_orbitMap (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) (g : Points k H k) (a : A) :
    g.hom (orbitMap hP x a) = x (hP.point g.hom a) := by
  rw [RightComodule.IsAlgebraCoaction.point_apply]
  exact apply_orbitMap_linear hP x g.hom.toLinearMap a

/-- The orbit map is equivariant for the right translation of `H`. -/
theorem isEquivariant_orbitMap (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) :
    P.IsEquivariant (RightComodule.self k H) (orbitMap hP x).toLinearMap := by
  refine LinearMap.ext fun a => ?_
  let xL : A ⊗[k] H →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ x.toLinearMap.rTensor H
  have hx : (orbitMap hP x).toLinearMap = xL ∘ₗ P.coact := LinearMap.ext fun b => by
    simp only [orbitMap, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      RightComodule.IsAlgebraCoaction.algHom_apply, AlgEquiv.coe_toAlgHom, xL, LinearMap.comp_apply]
    induction P.coact b using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul m h => simp
  simp only [LinearMap.comp_apply, hx, LinearMap.rTensor_comp_apply]
  have h2 := P.assoc_rTensor_coact a
  generalize P.coact.rTensor H (P.coact a) = w at h2 ⊢
  rw [← (TensorProduct.assoc k A H H).symm_apply_apply w, h2]
  change _ = comul (R := k) (xL (P.coact a))
  generalize P.coact a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul m h =>
    simp only [xL, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul, AlgHom.toLinearMap_apply]
    generalize comul (R := k) h = v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [smul_add, tmul_add, map_add, hu, hv]
    | tmul u v => simp [smul_tmul']

/-- The orbit map of a translated vector is the translated orbit map. -/
theorem apply_orbitMap_point (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) (g h : Points k H k)
    (a : A) : g.hom (orbitMap hP x (hP.point h.hom a)) = (g * h).hom (orbitMap hP x a) := by
  rw [apply_orbitMap, apply_orbitMap, point_mul, AlgHom.comp_apply]

/-- Right translation of a function, at a point. -/
theorem apply_reynolds_self (g h : Points k H k) (a : H) :
    g.hom ((RightComodule.self k H).reynolds h.hom.toLinearMap a) = (g * h).hom a := by
  rw [RightComodule.reynolds_apply, Points.mul_hom]
  change g.hom (TensorProduct.rid k H (h.hom.toLinearMap.lTensor H (comul a))) = _
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  generalize comul (R := k) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [mul_comm]

end ShortProofs.GoodLocus

end
