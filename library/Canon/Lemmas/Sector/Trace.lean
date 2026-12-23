import Canon.Lemmas.Sector.Basic

/-!
# The trace of an endomorphism of a sector

A linear functional `τ` on an algebra `N` gives a linear functional on the endomorphisms of every
sector `(J, λ)` of `N`: the sum of the values of `τ` on the diagonal entries of the matrix. When
`τ` is a trace this is a trace on the category of sectors: it takes the same value on the two
composites of a pair of morphisms in opposite directions.
-/

universe w u

open CategoryTheory

namespace Subfactor

variable {k : Type w} [CommRing k] {N : Type u} [Ring N] [Algebra k N]

/-- The trace of an endomorphism of a sector with respect to a linear functional `τ` of the
algebra: the sum of the values of `τ` on the diagonal entries of its matrix. -/
def Sect.trace (τ : N →ₗ[k] k) (X : Sect k N) : (X ⟶ X) →ₗ[k] k where
  toFun f := ∑ j, τ (f.mat j j)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

/-- With respect to a trace of the algebra, the trace of a composite of two morphisms of
sectors does not depend on their order. -/
theorem Sect.trace_comp_comm (τ : N →ₗ[k] k) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {X Y : Sect k N} (f : X ⟶ Y) (g : Y ⟶ X) :
    Sect.trace τ X (f ≫ g) = Sect.trace τ Y (g ≫ f) := by
  change ∑ j, τ ((f ≫ g).mat j j) = ∑ j, τ ((g ≫ f).mat j j)
  simp only [Sect.comp_mat, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hτ _ _

end Subfactor
