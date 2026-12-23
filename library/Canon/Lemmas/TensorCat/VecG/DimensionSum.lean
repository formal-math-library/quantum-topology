import Canon.Lemmas.TensorCat.VecG.Modular

/-!
# The sum of the squares of the dimensions of `Vec_G^(ω,c)`

For an abelian 3-cocycle `ζ = (ω, c)` on a finite abelian group `G`, every simple object of
`TensorCat.VecG k ζ.toCocycle` has dimension `1` for the twist `TensorCat.VecG.twist ζ`, so the
sum of the squares of the dimensions over the classes of simple objects is the order of `G`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G]
  (ζ : mulAbelianCocycles₃ G kˣ) [Fintype (SimpleClass (VecG k (toCocycle ζ)))]

/-- The sum of the squares of the dimensions of the classes of simple objects of the graded
vector spaces of a finite abelian group is the order of the group. -/
theorem sum_ribbonScalarDim_sq_twist :
    ∑ c : SimpleClass (VecG k (toCocycle ζ)), ribbonScalarDim k (twist ζ) c.out ^ 2 =
      (Fintype.card G : k) := by
  rw [← (simpleClassEquiv k (toCocycle ζ)).sum_comp]
  simp [ribbonScalarDim_twist_out]

end VecG

end TensorCat
