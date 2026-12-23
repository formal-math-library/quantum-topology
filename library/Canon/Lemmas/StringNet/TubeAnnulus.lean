import Canon.Lemmas.StringNet.PointedSkelAnnulus
import Canon.Lemmas.TensorCat.TubePointed

/-!
# The category of cut nets and the string-net space of the annulus

The endomorphisms of the empty family of points in the category of cut nets are the string nets
on the annulus without points on its boundary. For the pointed category of a finite group this
space is compared here with the string-net space of the sphere without two points, the annulus
presented by a cell decomposition with two edges: both have the loops around the annulus,
labelled by the elements of the group, as a basis.
-/

universe w u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat TensorCat.PointedSkel CombinatorialMapB

variable {k : Type w} [Field k] {A : Type u} [Group A]

/-- In the pointed category of a finite group, the endomorphisms of the empty family of points
in the category of cut nets have one basis vector for every element of the group. -/
theorem finrank_end_cutNetCat_nil [Fintype A] [DecidableEq A] :
    Module.finrank k (CutNetCat.obj k ([] : List (PointedSkel k A)) ⟶ CutNetCat.obj k []) =
      Fintype.card A := by
  rw [CutNetCat.finrank_hom_pointedSkel]
  simp

/-- In the pointed category of a finite group, the endomorphisms of the empty family of points
in the category of cut nets form a space isomorphic to the string-net space of the annulus, the
sphere without the two vertices of the cell decomposition with two edges. -/
theorem nonempty_linearEquiv_end_cutNetCat_nil_space_bigonSphere [Finite A]
    [PivotalCategoryB (PointedSkel k A)] :
    Nonempty ((CutNetCat.obj k ([] : List (PointedSkel k A)) ⟶ CutNetCat.obj k []) ≃ₗ[k]
      space k (PointedSkel k A) bigonSphere bigonSphereOrientation bigonCutBase) := by
  classical
  have := Fintype.ofFinite A
  have hfin : Module.Finite k
      (CutNetCat.obj k ([] : List (PointedSkel k A)) ⟶ CutNetCat.obj k []) :=
    Tube.finite_hom_pointedSkel _ _
  have h1 : Module.finrank k (CutNetCat.obj k ([] : List (PointedSkel k A)) ⟶ CutNetCat.obj k []) =
      Module.finrank k (A →₀ k) := by
    rw [finrank_end_cutNetCat_nil, Module.finrank_finsupp_self]
  exact ⟨(LinearEquiv.ofFinrankEq _ _ h1).trans (bigonLoopEquiv k A).symm⟩

end StringNet
