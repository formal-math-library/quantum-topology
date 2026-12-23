import Canon.Other.Proofs.Category.BasedRing.FPDim
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing

/-!
# Frobenius–Perron dimensions in fusion categories

The Frobenius–Perron dimension of an object of a fusion category is that of its class in the
Grothendieck ring. We also define the Frobenius–Perron dimension of the category, integral and
weakly integral fusion categories.

## Main definitions

* `Canon.fpDim k X`, `Canon.fpDimCategory k C`
* `Canon.IsIntegralFusion k C`, `Canon.IsWeaklyIntegralFusion k C`
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace Canon

variable (k : Type w) [Field k]

/-- The Frobenius–Perron dimension of an object of a fusion category: that of its class in the
Grothendieck ring, so the largest non-negative eigenvalue of left multiplication by the class in
the case of a simple object, extended additively.


-/
def fpDim {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
    (X : C) : ℝ :=
  haveI := IsMultifusionCategory.finite_simpleClass (C := C) k
  BasedRing.fpDim (GrothendieckRing.basis k C) (GrothendieckRing.classOf k X)

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]

/-- The Frobenius–Perron dimension of a fusion category: the sum of the squares of the
dimensions of its simple objects, one for each isomorphism class.


-/
def fpDimCategory [IsAlgClosed k] : ℝ :=
  haveI := IsMultifusionCategory.finite_simpleClass (C := C) k
  BasedRing.fpDimTotal (GrothendieckRing.basis k C)

/-- A fusion category is integral if each of its objects has an integer Frobenius–Perron
dimension.

-/
def IsIntegralFusion : Prop :=
  ∀ X : C, ∃ n : ℤ, fpDim k X = n

/-- A fusion category is weakly integral if its Frobenius–Perron dimension is an integer.

-/
def IsWeaklyIntegralFusion [IsAlgClosed k] : Prop :=
  ∃ n : ℤ, fpDimCategory k C = n

theorem fpDimCategory_eq_finsum [IsAlgClosed k] :
    fpDimCategory k C = ∑ᶠ s : SimpleClass C, fpDim k s.rep ^ 2 := by
  refine finsum_congr fun s => ?_
  rw [fpDim, GrothendieckRing.classOf_rep]

end Canon
