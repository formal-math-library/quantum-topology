/-
Tensor products of balanced monomials over a finite family, and the edge form of a labelling of
triangles as the sum of the edge forms of its faces.
-/
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.EdgeForm
import Canon.Surface.IdealTriangulation.EdgeForm
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Logic.Function.Basic

/-!
# Balanced monomials and tensor products over the faces

A finite family of homomorphisms of the group of balanced weights of a labelling of triangles
into that of another labelling, such that the edge form of the first is the sum of the pull-backs
of the edge form of the second, gives tensor products of balanced monomials that multiply like
the balanced monomials of the first labelling.  This is the algebra behind cutting a balanced
Chekhov–Fock algebra into the balanced Chekhov–Fock algebras of the faces of the triangulation:
the edge form of a labelling of triangles is the sum over the triangles of the edge form of one
triangle.

## Main results

* `Skein.ChekhovFock.tprod_monomial_mul`, `Skein.ChekhovFock.tprod_monomial_zero`: the tensor
  products of the balanced monomials with exponents `φ i a` multiply like the monomials with
  exponents `a`.
* `Surface.sum_edgeForm_unit`: the edge form is the sum over the faces of the edge form of one
  triangle at the weights of the three sides of the face.
-/

open scoped TensorProduct

namespace Skein.ChekhovFock

variable {R : Type*} [CommRing R] {F E F' E' : Type*} [Fintype F] [Fintype F']
  {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A product of integer powers of a unit is the power with the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum (q : Rˣ) (s : Finset ι) (n : ι → ℤ) :
    ∏ i ∈ s, q ^ n i = q ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

/-- For homomorphisms `φ i` of the balanced weights of `side` to those of `side'` such that the
edge form of `side` is the sum of the pull-backs of the edge form of `side'`, the tensor products
of the balanced monomials with exponents `φ i a` multiply like the generators of the quantum
torus of the balanced weights of `side`. -/
theorem tprod_monomial_mul (w : Rˣ)
    (φ : ι → Surface.balancedExponents side →+ Surface.balancedExponents side')
    (h : ∀ a b : Surface.balancedExponents side,
      ∑ i, Surface.edgeForm side' (φ i a : E' → ℤ) (φ i b : E' → ℤ) =
        Surface.edgeForm side (a : E → ℤ) (b : E → ℤ))
    (a b : Surface.balancedExponents side) :
    (PiTensorProduct.tprod R fun i =>
        (⟨monomial w side' (φ i a : E' → ℤ), monomial_mem_balanced w side' (φ i a).2⟩ :
          balanced (R := R) w side')) *
      (PiTensorProduct.tprod R fun i =>
        (⟨monomial w side' (φ i b : E' → ℤ), monomial_mem_balanced w side' (φ i b).2⟩ :
          balanced (R := R) w side')) =
      ((w ^ (((Surface.edgeForm side).compl₂ (Surface.balancedExponents side).subtype).comp
          (Surface.balancedExponents side).subtype) a b : Rˣ) : R) •
        PiTensorProduct.tprod R fun i =>
          (⟨monomial w side' (φ i (a + b) : E' → ℤ),
            monomial_mem_balanced w side' (φ i (a + b)).2⟩ : balanced (R := R) w side') := by
  change _ = ((w ^ Surface.edgeForm side (a : E → ℤ) (b : E → ℤ) : Rˣ) : R) • _
  rw [PiTensorProduct.tprod_mul_tprod]
  have h1 : ((fun i => (⟨monomial w side' (φ i a : E' → ℤ),
        monomial_mem_balanced w side' (φ i a).2⟩ : balanced (R := R) w side')) * fun i =>
      (⟨monomial w side' (φ i b : E' → ℤ), monomial_mem_balanced w side' (φ i b).2⟩ :
        balanced (R := R) w side')) = fun i =>
      ((w ^ Surface.edgeForm side' (φ i a : E' → ℤ) (φ i b : E' → ℤ) : Rˣ) : R) •
        (⟨monomial w side' (φ i (a + b) : E' → ℤ),
          monomial_mem_balanced w side' (φ i (a + b)).2⟩ : balanced (R := R) w side') := by
    funext i
    refine Subtype.ext ?_
    change monomial w side' (φ i a : E' → ℤ) * monomial w side' (φ i b : E' → ℤ) =
      ((w ^ Surface.edgeForm side' (φ i a : E' → ℤ) (φ i b : E' → ℤ) : Rˣ) : R) •
        monomial w side' (φ i (a + b) : E' → ℤ)
    rw [monomial_mul_monomial, map_add, AddSubgroup.coe_add]
  rw [h1, MultilinearMap.map_smul_univ, ← h a b, ← prod_zpow_eq_zpow_sum, Units.coe_prod]

omit [Fintype F] [Fintype ι] in
/-- The tensor product of the balanced monomials with exponents `φ i 0` is the unit. -/
theorem tprod_monomial_zero (w : Rˣ)
    (φ : ι → Surface.balancedExponents side →+ Surface.balancedExponents side') :
    (PiTensorProduct.tprod R fun i =>
      (⟨monomial w side' (φ i 0 : E' → ℤ), monomial_mem_balanced w side' (φ i 0).2⟩ :
        balanced (R := R) w side')) = 1 := by
  have h1 : (fun i => (⟨monomial w side' (φ i 0 : E' → ℤ),
      monomial_mem_balanced w side' (φ i 0).2⟩ : balanced (R := R) w side')) = 1 := by
    funext i
    refine Subtype.ext ?_
    change monomial w side' (φ i 0 : E' → ℤ) = 1
    rw [map_zero, AddSubgroup.coe_zero, monomial_zero]
  rw [h1, PiTensorProduct.one_def]

end Skein.ChekhovFock

namespace Surface

variable {F E E' : Type*} [Fintype F]

/-- The edge form of a labelling of one triangle. -/
theorem edgeForm_unit (side' : Unit → Fin 3 → E') (a b : E' → ℤ) :
    edgeForm side' a b = ∑ k : Fin 3,
      (a (side' () (k + 1)) * b (side' () k) - a (side' () k) * b (side' () (k + 1))) := by
  rw [edgeForm_apply, Fintype.sum_unique]

/-- The edge form of a labelling of triangles is the sum, over the triangles, of the edge form
of one triangle with three different sides, at the weights that the three sides of the triangle
carry: the weight of the side `i` of the one triangle is the weight of the side `i` of the
triangle `f`. -/
theorem sum_edgeForm_unit (side : F → Fin 3 → E) (side' : Unit → Fin 3 → E')
    (hs : Function.Injective (side' ())) (a b : E → ℤ) :
    ∑ f, edgeForm side' (fun e => a (side f (Function.invFun (side' ()) e)))
        (fun e => b (side f (Function.invFun (side' ()) e))) = edgeForm side a b := by
  rw [edgeForm_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [edgeForm_unit]
  simp only [Function.leftInverse_invFun hs _]

end Surface
