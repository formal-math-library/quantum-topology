import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParitySplitting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ComponentTopology
import Canon.Lemmas.SatakeCategory.DualGroup.ClosureWeights

/-!
# The weights of a module of one parity

A translation `t^l` in the closure of the orbit of a dominant `m` has `⟨2ρ, l⟩` of the parity of
`⟨2ρ, m⟩`, so the semi-infinite orbits of the other parity do not meet the Schubert varieties of
a parity.

## Main results

* `LanglandsSatake.disjoint_semiInfiniteCell_parityLocus`: the orbits of the other parity miss.
* `LanglandsSatake.subsingleton_weightFunctor_of_isParityModule`: their weight functors vanish.
-/

universe u

noncomputable section

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  SatakePackage.LanglandsStatement Semipurity TopologicalSpace Topology

namespace SatakePackage.LanglandsSatake

open SatakePackage

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- A semi-infinite cell misses the Schubert varieties of the other parity. -/
theorem disjoint_semiInfiniteCell_parityLocus (N : ℕ) {e : ZMod 2} {l : X →+ ℤ}
    (hl : ((l P.twoRho : ℤ) : ZMod 2) ≠ e) :
    Disjoint (ρ.semiInfiniteCell P N l) (parityLocus P ρ N e) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine Set.disjoint_left.2 fun x hx hxu => ?_
  obtain ⟨m, ⟨hm, hbm, hme⟩, hxm⟩ := Set.mem_iUnion₂.1 hxu
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hbm
  obtain ⟨y, hy⟩ := nonempty_inter_closedPoints (Z := ρ.semiInfiniteCell P N l ∩
      ρ.schubertVariety P N m) ⟨x, hx, hxm⟩
    ((ρ.isLocallyClosed_semiInfiniteCell P N l).inter isClosed_closure.isLocallyClosed)
  obtain ⟨f, -, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
  obtain ⟨z, -⟩ := hr.superset hy
  have hmem := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 ⟨z.1, z.2⟩
  have hle := ((P.translations_of_closure hG (fun m hm => P.closure_arcOrbit_eq hG hm) hm).2
    l hmem).1
  exact hl ((cast_twoRho_eq_of_dominanceLE P hG hle).trans hme)

/-- The weight functors of the other parity vanish on a module of one parity. -/
theorem subsingleton_weightFunctor_of_isParityModule {N : ℕ} {e : ZMod 2}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsParityModule P ρ N e M) {l : X →+ ℤ} (hl : ((l P.twoRho : ℤ) : ZMod 2) ≠ e) :
    Subsingleton ((ρ.weightFunctor P N l).obj M) := by
  have hC : IsClosed (parityLocus P ρ N e) := isClosed_parityLocus P ρ hG N e
  refine subsingleton_compactDeRham_of_ext (ρ.isLocallyClosed_semiInfiniteCell P N l) _
    fun n q _ => ?_
  refine vanishBelow_of_inter_of_isZeroOn (b := q + 1) hC (hM _ disjoint_compl_left) ?_ _ q
    (lt_add_one q)
  rw [Set.inter_assoc, (disjoint_semiInfiniteCell_parityLocus hG P ρ N hl).inter_eq,
    Set.inter_empty]
  exact vanishBelow_empty (M := M)

end SatakePackage.LanglandsSatake

end
