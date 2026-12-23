/-
The extended ribbon mapping class group consists of weighted mapping cylinders.
-/
import Canon.Lemmas.Bordism.MappingCylinderProduct
import Canon.WRT.MappingClassOperator

/-!
# Weighted mapping cylinders of a surface with banded points

The extended mapping class group of a surface with coloured banded points consists of the pairs of a
ribbon mapping class and an integer.  A pair stands for the mapping cylinder of a diffeomorphism of
the class with the integer as its weight, and the product of the group is the gluing of the
cylinders.

## Main results

* `StatementNotions.RibbonExtendedClass.mul_mappingCylinder`: a gluing of two weighted mapping
  cylinders is the weighted mapping cylinder of the product.
-/

open BordismB BordismB.ClosedOrientedManifold WRT

namespace StatementNotions.RibbonExtendedClass

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- **A gluing of two weighted mapping cylinders is the weighted mapping cylinder of the product**
in the extended mapping class group of a surface with coloured banded points: let `f` and `g`
preserve the banded points, and let `X` be a gluing of their mapping cylinders with the weights of
two elements `a` and `b` of the group, whose classes are those of `f` and `g`.  Then the bordism of
`X` is the mapping cylinder of `f` followed by `g`, up to diffeomorphisms that respect the ends, and
the product `b * a` is the class of `f` followed by `g` with the weight of `X`. -/
theorem mul_mappingCylinder {a b : RibbonExtendedClass P} {f g : PreservingDiffeo P}
    (hf : RibbonClass.mk f = a.1) (hg : RibbonClass.mk g = b.1) {X : ExtendedBordismB S S} {j₁ j₂}
    (h : ExtendedBordismB.IsGluing
      (⟨(ExtendedBordismB.mappingCylinder f.1.1 f.1.2).toBordismB, a.2⟩ : ExtendedBordismB S S)
      (⟨(ExtendedBordismB.mappingCylinder g.1.1 g.1.2).toBordismB, b.2⟩ : ExtendedBordismB S S)
      X j₁ j₂) :
    Hom.mk X.toBordismB = Hom.mk (ExtendedBordismB.mappingCylinder (f.trans g).1.1
        (f.trans g).1.2 : ExtendedBordismB S S).toBordismB ∧
      b * a = (RibbonClass.mk (f.trans g), X.weight) := by
  have h' := ExtendedBordismB.IsGluing.mul_mappingCylinder (a := a.forget) (b := b.forget)
    (congrArg RibbonClass.forget hf) (congrArg RibbonClass.forget hg) h
  refine ⟨h'.1, Prod.ext ?_
    (congrArg (fun x : S.extendedMappingClassGroup => x.2) h'.2)⟩
  show b.1.comp a.1 = _
  rw [← hf, ← hg]
  rfl

end StatementNotions.RibbonExtendedClass
