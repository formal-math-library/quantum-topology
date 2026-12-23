import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Category.IndFusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory

/-!
# Fusion data in the Morita 4-category of braided tensor categories

The objects, 1-morphisms, 2-morphisms and 3-morphisms of the Morita 4-category of braided tensor
categories that belong to its part made of braided fusion categories.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k]

/-- A braided fusion category among braided tensor categories: the underlying category is
abelian and, as a tensor category, the ind-completion of a fusion category.

-/
def BraidedTensorCat.IsBraidedFusion (A : BraidedTensorCat.{w, v, u} k) : Prop :=
  ∃ h : IsAbelianCategory A.carrier,
    letI := h.abelian
    IsIndFusionCategory k A.carrier

/-- A central algebra is multifusion if its underlying category is abelian and, as a tensor
category, the ind-completion of a multifusion category.


-/
def CentralAlgebra.IsMultifusion {A B : BraidedTensorCat.{w, v, u} k}
    (C : CentralAlgebra A B) : Prop :=
  ∃ h : IsAbelianCategory C.carrier,
    letI := h.abelian
    IsIndMultifusionCategory k C.carrier

/-- A centred bimodule is finite semisimple if its underlying category is abelian and is the
ind-completion of a finite semisimple category.

-/
def CenteredBimodule.IsFiniteSemisimple {A B : BraidedTensorCat.{w, v, u} k}
    {C D : CentralAlgebra A B} (M : CenteredBimodule C D) : Prop :=
  ∃ h : IsAbelianCategory M.carrier,
    letI := h.abelian
    IsIndFiniteSemisimple k M.carrier

end Canon
