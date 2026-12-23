import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CriticalWeight
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ComponentCount

/-!
# The weight spaces of intersection cohomology count components

If on each smaller cell the extensions of `IC_m` by `O` with supports vanish one degree beyond the
strict bound, `F_l(IC_m)` has dimension the number of irreducible components of `S_l ∩ Gr^{≤m}`.

## Main results

* `LanglandsSatake.finite_and_finrank_weightFunctor_eq_card`
-/

noncomputable section

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  SatakePackage.LanglandsStatement Semipurity TopologicalSpace Topology

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG in
/-- A non-empty intersection `S_l ∩ Gr^{≤m}` forces `⟨2ρ, l⟩` at most the dimension of any smooth
part of the ambient containing the cell of `m`. -/
theorem twoRho_le_of_mem_closure
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) {l : X →+ ℤ}
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)) {n₀ : ℕ}
    (hn₀ : ρ.schubertCell P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀) :
    l P.twoRho ≤ n₀ := by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  obtain ⟨hmeet, hdim⟩ := P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm
  obtain ⟨e, he, hcomp⟩ := hdim hl
  obtain ⟨d, hd, hdge⟩ := exists_le_topologicalKrullDim_schubertCell hG P ρ hne hm
  have hdle := ρ.topologicalKrullDim_schubertVariety_le hG P hm hne hd
  obtain ⟨x, hx⟩ := (ρ.isIrreducible_schubertCell hG P hm hA.1).nonempty
  have hdn := (exists_hasDeltaChart_codimension hA.2 (ρ.isLocallyClosed_schubertCell P m)
    (ρ.isIrreducible_schubertCell hG P hm hA.1) hn₀
    ((IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le.trans hdle)
    hdge hx).1
  obtain ⟨y, hy⟩ := hmeet.2 hl
  obtain ⟨D, hD, -⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    {(⟨y, hy⟩ : ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)))} isIrreducible_singleton
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
  have hle : (e : WithBot ℕ∞) ≤ (d : ℕ) := by
    rw [← hcomp D hD, pointsDimension, ← IsHomeomorph.topologicalKrullDim_eq _
      (IsEmbedding.subtypeVal.homeomorphImage D).isHomeomorph]
    refine le_trans ?_ hdle
    rw [IsHomeomorph.topologicalKrullDim_eq _ (hf.homeomorphImage D).isHomeomorph]
    exact (IsEmbedding.inclusion (show f '' D ⊆ ρ.schubertVariety P N m from
      fun z hz => (hr.subset
          (Set.image_subset_range _ _ hz)).1.2)).isInducing.topologicalKrullDim_le
  rw [AddMonoidHom.add_apply] at he
  have := Nat.cast_le.1 hle
  omega

include hG in
/-- **The weight spaces of intersection cohomology count the components**, given the vanishing
one degree beyond the strict bound on the smaller cells. -/
theorem finite_and_finrank_weightFunctor_eq_card
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) (l : X →+ ℤ)
    (hν : ∀ ν, P.IsDominant ν → P.DominanceLE ν m → ν ≠ m → ∀ n q : ℕ,
      (q : ℤ) = n - l P.twoRho → ∀ Y : Set (ρ.latticeAmbient N k).left, IsLocallyClosed Y →
        Y ⊆ (dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
          (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν) →
        VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) (q + 2) Y) :
    Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
      Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
      Module.finrank k ((ρ.weightFunctor P N l).obj A) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
            zeta% clean% by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  refine ⟨finite_irreducibleComponents_semiInfiniteOrbit_inter hG P ρ hne l, ?_⟩
  have hS := ρ.isLocallyClosed_semiInfiniteCell P N l
  have hC : IsClosed (ρ.schubertVariety P N m) := isClosed_closure
  have hcl := ρ.closure_schubertCell hG P (N := N) hm
  have hMC : IsZeroOn A ⟨(ρ.schubertVariety P N m)ᶜ, hC.isOpen_compl⟩ := fun W hW =>
    hA.2.isZeroOn W (hW.trans (fun x hx h => hx (hcl ▸ h)))
  by_cases hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)
  swap
  · have : IsEmpty ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)) :=
      ⟨fun y => hl ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 ⟨y.1, y.2⟩)⟩
    have : IsEmpty (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
      ⟨fun D => IsEmpty.false D.2.1.nonempty.some⟩
    have hempty : ρ.semiInfiniteCell P N l ∩ ρ.schubertVariety P N m = ∅ := by
      have := jacobsonSpace_latticeAmbient ρ (N := N)
      refine Set.not_nonempty_iff_eq_empty.1 fun h => ?_
      obtain ⟨f, hf, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
      obtain ⟨x, hx⟩ := nonempty_inter_closedPoints h (hS.inter hC.isLocallyClosed)
      obtain ⟨y, -⟩ := hr.superset hx
      exact IsEmpty.false y
    have : Subsingleton ((ρ.weightFunctor P N l).obj A) :=
      subsingleton_compactDeRham_of_ext hS _ fun n q _ => by
        refine vanishBelow_of_inter_of_isZeroOn (b := q + 1) hC hMC ?_ _ q (Nat.lt_succ_self q)
        rw [Set.inter_assoc, hempty, Set.inter_empty]
        exact vanishBelow_empty.{u}
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton, Nat.card_of_isEmpty]⟩
  have hYi := ρ.isIrreducible_schubertCell hG P hm hA.1
  obtain ⟨n₀, hn₀⟩ : ∃ n₀,
      ρ.schubertVariety P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀ := by
    obtain ⟨x, hx⟩ := hYi.nonempty
    obtain ⟨n₀, hxn⟩ := Opens.mem_iSup.1
      ((iSup_dimensionLocus (ρ.latticeAmbient N k)).ge (Opens.mem_top x))
    refine ⟨n₀, hcl ▸ closure_minimal ?_ (isClosed_dimensionLocus n₀)⟩
    exact hYi.isConnected.isPreconnected.subset_isClopen
      ⟨isClosed_dimensionLocus n₀, (dimensionLocus _ n₀).isOpen⟩ ⟨x, hx, hxn⟩
  have hn₀' : ρ.schubertCell P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀ :=
    Set.sdiff_subset.trans hn₀
  have hle := twoRho_le_of_mem_closure hG P ρ hm hA hl hn₀'
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = n₀ - l P.twoRho := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hSY : IsLocallyClosed (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m) :=
    ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P l m
  obtain ⟨hfin, hcard⟩ :=
    finite_and_finrank_ext_eq_card_irreducibleComponents hG P ρ hm hA l hn₀' hq hSY
  have hCY : IsClosed (ρ.schubertVariety P N m \ ρ.schubertCell P N m) := by
    simp only [MatrixRealisation.schubertCell, Set.sdiff_sdiff_right_self]
    exact IsClosed.inter isClosed_closure isClosed_closure
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_inter_of_vanishBelow hC hMC hn₀ hS Set.sdiff_subset hCY
    (vanishBelow_boundary_of_strata hG P ρ hm hne hn₀ hS fun ν hν' hle hne' =>
      hν ν hν' hle hne' n₀ q hq) hSY
  have := @Module.Finite.equiv _ _ _ _ _ _ _ _ hfin e.symm
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨ed⟩ := nonempty_linearEquiv_compactDeRham_dual hS
    (holonomicComplexes (ρ.latticeAmbient N k)) (j := l P.twoRho)
    (holonomicComplexes_shift_structureModuleOfDim _) (hasNatDuality_structureModuleOfDim _) hq
    fun n p hn _ => subsingleton_ext_structureModuleOfDim_of_ne hC hMC hn₀ hS hn p
  exact ⟨Module.Finite.equiv (M := Module.Dual k _) ed.symm,
    (ed.finrank_eq.trans Subspace.dual_finrank_eq).trans (e.finrank_eq.trans hcard)⟩

end SatakePackage.LanglandsSatake

end
