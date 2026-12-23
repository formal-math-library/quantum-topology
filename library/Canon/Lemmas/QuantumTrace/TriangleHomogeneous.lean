/-
The parts of given degree of Lê's presented algebra of the triangle, and the triangle trace on
them.
-/
import Canon.Lemmas.QuantumTrace.TriangleDegree

/-!
# Homogeneous parts of the presented algebra of the triangle

The monomials in the corner arcs whose states add up, on the three sides of the triangle, to a
given weight `d` span the part of degree `d` of Lê's presented algebra of the ideal triangle.
The triangle trace sends it into the scalar multiples of one Weyl ordered monomial.  In a state
sum over the faces of a triangulation every term is therefore a scalar multiple of a tensor
product of monomials whose exponents are the sums of the states on the sides.

## Main definitions

* `Skein.TriangleAlgebra.homogeneous R r d`: the span of the monomials of weight `d`.

## Main results

* `Skein.TriangleAlgebra.wordProd_mem_homogeneous`: the monomial of a word lies in the part of
  the weight of the word.
* `Skein.TriangleAlgebra.exists_cornerHom_op_of_mem_homogeneous`: the triangle trace of an
  element of degree `d`.
-/

open MulOpposite

noncomputable section

namespace Skein

namespace TriangleAlgebra

variable (R : Type*) [CommRing R]

/-- The part of degree `d` of the presented algebra of the triangle: the span of the monomials
in the corner arcs whose states add up to `d` on the three sides. -/
def homogeneous (r : Rˣ) (d : Fin 3 → ℤ) : Submodule R (TriangleAlgebra R r) :=
  Submodule.span R (wordProd R r '' {u | wordWeight u = d})

variable {R}

/-- The monomial of a word lies in the part of the degree of the word. -/
theorem wordProd_mem_homogeneous (r : Rˣ) (u : List TriangleGen) :
    wordProd R r u ∈ homogeneous R r (wordWeight u) :=
  Submodule.subset_span ⟨u, rfl, rfl⟩

variable {F E : Type*} [Fintype F] [Subsingleton F] (w : Rˣ) (side : F → Fin 3 → E) (f : F)
  (hf : Function.Injective (side f))

/-- **The triangle trace is homogeneous**: it sends the part of degree `d` of the presented
algebra into the scalar multiples of the Weyl ordered monomial whose exponent on every side is
the value of `d` there. -/
theorem exists_cornerHom_op_of_mem_homogeneous {d : Fin 3 → ℤ} {x : TriangleAlgebra R w⁻¹}
    (hx : x ∈ homogeneous R w⁻¹ d) :
    ∃ c : R, (cornerHom w side f hf (op x) : ChekhovFock R w side) =
      c • ChekhovFock.monomial w side (IsQuantumTrace.faceWeight side f d) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, rfl, rfl⟩
    exact exists_cornerHom_op_wordProd w side f hf u
  · refine ⟨0, ?_⟩
    rw [op_zero, map_zero, zero_smul]
    rfl
  · rintro u v _ _ ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c + c', ?_⟩
    rw [op_add, map_add, Subalgebra.coe_add, hc, hc', add_smul]
  · rintro a u _ ⟨c, hc⟩
    refine ⟨a * c, ?_⟩
    rw [op_smul, map_smul, Subalgebra.coe_smul, hc, smul_smul]

end TriangleAlgebra

end Skein
