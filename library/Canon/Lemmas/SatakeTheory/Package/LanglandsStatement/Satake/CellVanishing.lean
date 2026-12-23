import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellFieldCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellLowerBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.RotationPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.SimpleObjects
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.Devissage

/-!
# The cohomology of a Satake module on a cell lives in one degree

An equivariant module has fields with stable lattices along every Schubert cell, so its compactly
supported cohomology on `S_l` vanishes above degree `⟨2ρ, l⟩`. Below that degree hyperbolic
vanishing applies to the modules invariant along rotation, so to every `IC_ν`, and passes to a
Satake module along a composition series.

## Main results

* `MatrixRealisation.exists_hasFieldLattices_schubertCell`.
* `MatrixRealisation.subsingleton_compactDeRham_semiInfiniteCell`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Semipurity
  SatakePackage.Semipurity Abelian

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- **Fields with stable lattices along every Schubert cell.** A coherent equivariant module has
them, as many as the dimension of the cell. -/
theorem exists_hasFieldLattices_schubertCell
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsCoherentDModule A)
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) A)
    (ν : X →+ ℤ) (hν : P.IsDominant ν) {x : (ρ.latticeAmbient N k).left}
    (hx : x ∈ ρ.schubertCell P N ν) :
    ∃ (d : ℕ) (U : (ρ.latticeAmbient N k).left.Opens),
      (d : ℤ) = ν P.twoRho ∧ IsAffineOpen U ∧ x ∈ U ∧ HasFieldLattices A d U := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints ⟨x, hx⟩ (ρ.isLocallyClosed_schubertCell P ν)
  have hb : ρ.IsBounded N (P.loopPoint ν) := (ρ.schubertPoints_nonempty_iff P).1
    ⟨y, (ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hy, hc⟩⟩
  let F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i) := fun i =>
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  obtain ⟨d, v, hd, hbr, ⟨f, hf⟩, -, hnil⟩ := exists_nilpotent_cellFields F ν N hG hν hb
  obtain ⟨U, hU, hxU, hlat⟩ := exists_hasFieldLattices_of_mem_schubertCell hG hν hA hinv
    (isAffineOpen_cellOpen F ν N) v (hnil A hA.isQuasicoherent hinv) hbr f hf hx
  exact ⟨d, U, hd, hU, hxU, hlat⟩

/-- **Vanishing off one degree.** The compactly supported cohomology of a Satake module on `S_l`
is in degree `⟨2ρ, l⟩` only. -/
theorem subsingleton_compactDeRham_semiInfiniteCell
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A) (l : X →+ ℤ) {j : ℤ} (hj : j ≠ l P.twoRho) :
    Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
      (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A) := by
  rcases hj.lt_or_gt with hj | hj
  · have : CompactSpace (ρ.latticeAmbient N k).left :=
      QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
    refine subsingleton_compactDeRham_of_ext (ρ.isLocallyClosed_semiInfiniteCell P N l) j
      fun m q hq => subsingleton_ext_extendByZero_of_simple _ _ q hA.1
        fun E T π t hπ ht hEhol hThol hT => ?_
    obtain ⟨ν, hν, hIC⟩ :=
      exists_isIntersectionCohomology_of_subquotient hG P ρ π
        hEhol.isQuasicoherent t hA hT
    have hS := IsIntersectionCohomology.isSatakeModule hG P ρ hν hIC
    exact subsingleton_ext_semiInfiniteCell_of_gt P ρ N hG hS
      (IsIntersectionCohomology.isInvariantAlong_rotationAction hG P ρ hν hIC)
      (fun μ hμ x hx => exists_hasFieldLattices_schubertCell hG P ρ
        hS.1.isCoherent hS.2.2 μ hμ hx) l (by omega)
  · exact subsingleton_compactDeRham_semiInfiniteCell_of_lt hG P ρ hA
      (fun μ hμ x hx => exists_hasFieldLattices_schubertCell hG P ρ
        hA.1.isCoherent hA.2.2 μ hμ hx) l hj

end SatakePackage.LanglandsStatement.MatrixRealisation

end
