import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.LanglandsStatement.Semipurity.LocallyClosedCover
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.OrbitBound

/-!
# The cohomology of a Satake module on a cell lives in degrees at most `⟨2ρ, l⟩`

A semi-infinite cell meets the cell of a dominant `ν` in dimension at most `⟨ρ, l + ν⟩`, and near
the latter cell an equivariant module has `⟨2ρ, ν⟩` independent fields with stable lattices. So
on each of these finitely many strata, hence on the cell, the compactly supported cohomology
vanishes above degree `⟨2ρ, l⟩`.

## Main results

* `LanglandsStatement.MatrixRealisation.exists_finset_schubertVariety_subset`: the finitely many
  dominant cocharacters of a level.
* `LanglandsStatement.MatrixRealisation.subsingleton_compactDeRham_semiInfiniteCell_of_lt`: the
  upper bound.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Semipurity
  SatakePackage.Semipurity TopologicalSpace Topology

universe u

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- Finitely many dominant cells cover the Schubert varieties of a level. -/
theorem exists_finset_schubertVariety_subset :
    ∃ t : Finset (X →+ ℤ), (∀ ν ∈ t, P.IsDominant ν) ∧
      ∀ m, ρ.schubertVariety P N m ⊆ ⋃ ν ∈ t, ρ.schubertCell P N ν := by
  classical
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine ⟨(ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).toFinset.filter P.IsDominant,
    fun ν hν => (Finset.mem_filter.1 hν).2, fun m => ?_⟩
  refine IsLocallyClosed.subset_biUnion_of_closedPoints
    (fun ν _ => ρ.isLocallyClosed_schubertCell P ν) isClosed_closure.isLocallyClosed ?_
  intro x hx
  obtain ⟨g, ⟨hg, -⟩, rfl⟩ := (ρ.closure_levelPoints_inter_closedPoints_eq hG P
    (isClosed_closure (s := P.arcOrbit m))).subset
    ⟨ρ.schubertVariety_subset_closure_levelPoints P m hx.1, hx.2⟩
  obtain ⟨ν, ⟨hν, hgν⟩, -⟩ :=
    P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) g)
  obtain ⟨g', hg', he⟩ := ρ.exists_isBounded_of_mem_closure hG P ⟨_, g, ⟨hg, hgν⟩, rfl⟩
    (subset_closure (show P.grassmannianPoint ν ∈ P.arcOrbit ν from
      ⟨1, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩))
  refine Set.mem_biUnion (Finset.mem_filter.2
    ⟨(Set.Finite.mem_toFinset _).2 (ρ.isBounded_of_class_eq hG P he hg'), hν⟩) ?_
  exact ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨g, ⟨hg, hgν⟩, rfl⟩).1

/-- **The upper bound on a cell.** With fields with stable lattices along every Schubert cell, as
many as its dimension, the compactly supported cohomology of a Satake module on `S_l` vanishes in
degrees above `⟨2ρ, l⟩`. -/
theorem subsingleton_compactDeRham_semiInfiniteCell_of_lt
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A)
    (hfields : ∀ ν, P.IsDominant ν → ∀ x ∈ ρ.schubertCell P N ν, ∃ (d : ℕ)
      (U : (ρ.latticeAmbient N k).left.Opens),
        (d : ℤ) = ν P.twoRho ∧ IsAffineOpen U ∧ x ∈ U ∧ HasFieldLattices A d U)
    (l : X →+ ℤ) {j : ℤ} (hj : l P.twoRho < j) :
    Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
      (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A) := by
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  obtain ⟨hcoh, S, hS⟩ := And.intro (isHolonomicDModule_iff.1 hA.1).1 hA.2.1
  obtain ⟨t, htdom, hcov⟩ := ρ.exists_finset_schubertVariety_subset hG P (N := N)
  have hC : IsClosed (⋃ m ∈ S, ρ.schubertVariety P N m) :=
    (Set.toFinite (S : Set (X →+ ℤ))).isClosed_biUnion fun m _ => isClosed_closure
  refine subsingleton_compactDeRham_of_ext (ρ.isLocallyClosed_semiInfiniteCell P N l) j
    fun n q hq => ?_
  let b := ((n : ℤ) - l P.twoRho).toNat
  let Z : Set (ρ.latticeAmbient N k).left.toTopCat :=
    (dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
      ρ.semiInfiniteCell P N l
  have hZ := (dimensionLocus (ρ.latticeAmbient N k) n).isOpen.isLocallyClosed.inter
    (ρ.isLocallyClosed_semiInfiniteCell P N l)
  have hvan : VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) b Z := by
    refine vanishBelow_of_inter_of_isZeroOn hC (hS _ disjoint_compl_left) ?_
    refine VanishBelow.of_subset_biUnion t (fun ν _ => ρ.isLocallyClosed_schubertCell P ν)
      (hZ.inter hC.isLocallyClosed)
      (fun x hx => Set.iUnion₂_subset (fun m _ => hcov m) hx.2) fun ν hν Y hY hYs => ?_
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact vanishBelow_empty.{u} (M := A)
    have hYsub : Y ⊆ ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν :=
      fun z hz => ⟨(hYs hz).1.1.2, (hYs hz).2⟩
    obtain ⟨e, he, -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l (htdom ν hν)).2
      (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P (htdom ν hν) ⟨y, hYsub hy⟩)
    obtain ⟨d, -, hd, -⟩ := hfields ν (htdom ν hν) y (hYsub hy).2
    have hdim : topologicalKrullDim Y ≤ (e : ℕ) :=
      (IsEmbedding.inclusion hYsub).isInducing.topologicalKrullDim_le.trans
        (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P (htdom ν hν)
          he.ge)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact fun _ q' hq' => absurd hq' (by omega)
    have hbn : (b : ℤ) = n - l P.twoRho := by
      simp only [b] at hb ⊢
      omega
    rw [AddMonoidHom.add_apply] at he
    refine fun hY' q' hq' => subsingleton_ext_of_fields_cover hcoh hY' (fun x hx => ?_)
      (fun x hx => (hYs hx).1.1.1) hdim (show b + 2 * e ≤ n + d by omega) hq'
    obtain ⟨d', U, hd', hU, hxU, hlat⟩ := hfields ν (htdom ν hν) x (hYsub hx).2
    obtain rfl : d' = d := by omega
    exact ⟨U, hU, hxU, hlat⟩
  exact hvan hZ q (by simp only [b]; omega)

end SatakePackage.LanglandsStatement.MatrixRealisation
