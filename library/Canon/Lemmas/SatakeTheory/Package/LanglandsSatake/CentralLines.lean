import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CentralCocharacter
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInclusion

/-!
# Lines of a fibre functor on the Satake category

Let `ω` be an additive monoidal functor on the Satake category, graded by cocharacters with the
weights of the intersection cohomology objects, every object being a sum of these.  An object
with one-dimensional image is some `IC_c` with `c` orthogonal to the roots, as otherwise it has
two weights, and it is then invertible with inverse `IC_{-c}`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry

universe u

namespace SatakePackage.LanglandsSatake

open SatakePackage

open LanglandsStatement _root_.LanglandsStatement

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG ρ in
/-- A cocharacter orthogonal to the roots is the only one whose translation lies in its orbit. -/
theorem eq_of_grassmannianPoint_mem_central {c l : X →+ ℤ}
    (hc : ∀ α ∈ P.positiveRoots, c α = 0)
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit c)) : l = c := by
  obtain ⟨N, hb⟩ := ρ.exists_isBounded (P.loopPoint c)
  have hdom := (isDominant_neg_of_orthogonal P hc).1
  obtain ⟨y, hy⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hdom).1.2 hl
  obtain ⟨y', hy'⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG c hdom).1.2
    (grassmannianPoint_mem_closure_arcOrbit P c)
  exact P.eq_of_mem_semiInfiniteOrbit hG hy.1
    (subsingleton_closure_arcOrbit hG P ρ hc hb hy.2 hy'.2 ▸ hy'.1)

end SatakePackage.LanglandsSatake

end
