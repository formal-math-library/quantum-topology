import Canon.Lemmas.TensorCat.CutNetsVecG
import Canon.Lemmas.TensorCat.TubeCategory
import Canon.Lemmas.TensorCat.VecG.Pivotal

/-!
# The tube category of the vector spaces graded by a finite group

In the tube category of the vector spaces graded by a finite group `G`, the dimension of the
space of morphisms between two families of points coloured by lines of degrees in `G` is the
number of elements `x` of `G` with `x * v = w * x`, where `v` and `w` are the products of the
degrees of the two families (`TensorCat.TubeCat.finrank_hom_vecG`), and the loops around the annulus coloured by
lines of different degrees are different morphisms (`TensorCat.TubeCat.loop_ne_of_iso_single`).
-/

universe w u

namespace TensorCat.TubeCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Fintype G]
  [DecidableEq G]

/-- In the tube category of the vector spaces graded by a finite group `G`, the dimension of the
space of morphisms between two families of points coloured by lines is the number of elements
`x` of `G` with `x * v = w * x`, where `v` and `w` are the products of the degrees of the two
families. -/
theorem finrank_hom_vecG (L L' : List G) :
    Module.finrank k
      (TubeCat.obj k (L.map (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ))) ⟶
        TubeCat.obj k (L'.map (VecG.single k 1))) =
      Fintype.card {x : G // x * L.prod = L'.prod * x} :=
  CutNets.finrank_hom_vecG L L'

omit [Fintype G] [DecidableEq G] in
/-- In the tube category of the vector spaces graded by a finite group, the loops around the
annulus coloured by two lines of different degrees are different morphisms. -/
theorem loop_ne_of_iso_single [Finite G]
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} {x y : G}
    (eX : X ≅ VecG.single k 1 x) (eY : Y ≅ VecG.single k 1 y) (hxy : x ≠ y) :
    (TubeCat.mk X ((ρ_ X).hom ≫ (λ_ X).inv) :
        TubeCat.obj k ([] : List (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) ⟶
          TubeCat.obj k []) ≠ TubeCat.mk Y ((ρ_ Y).hom ≫ (λ_ Y).inv) :=
  CutNets.loop_ne_of_iso_single eX eY hxy

end TensorCat.TubeCat
