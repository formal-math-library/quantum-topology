import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.CriticalRestriction
import Canon.Lemmas.LanglandsStatement.Semipurity.LocallyClosedCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CompactFinrankEq
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.BoundaryBound

/-!
# Weight spaces of intersection cohomology and the open stratum

If on each smaller cell the extensions of `IC_m` by `O` with supports vanish one degree beyond the
strict bound, the weight space `F_l(IC_m)` has exactly the dimension of the extensions with
supports in `S_l ∩ Gr^m` in the complementary degree.

## Main results

* `LanglandsSatake.vanishBelow_boundary_of_strata`: from the cells to the boundary.
* `LanglandsSatake.finrank_weightFunctor_eq_finrank_ext`: the weight space.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Semipurity TopologicalSpace
  Topology Abelian LanglandsStatement DerivedCategory

universe w u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG in
/-- Vanishing on the traces on the smaller cells gives it on the trace on the boundary. -/
theorem vanishBelow_boundary_of_strata (hm : P.IsDominant m)
    (hne : (ρ.schubertPoints P N m).Nonempty) {n₀ b : ℕ}
    (hn₀ : ρ.schubertVariety P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀)
    {S : Set (ρ.latticeAmbient N k).left} (hS : IsLocallyClosed S)
    (hν : ∀ ν, P.IsDominant ν → P.DominanceLE ν m → ν ≠ m →
      ∀ Y : Set (ρ.latticeAmbient N k).left, IsLocallyClosed Y →
        Y ⊆ (dimensionLocus (ρ.latticeAmbient N k) n₀ : Set (ρ.latticeAmbient N k).left) ∩
          (S ∩ ρ.schubertCell P N ν) →
        VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) b Y) :
    VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) b
      (S ∩ (ρ.schubertVariety P N m \ ρ.schubertCell P N m)) := by
  classical
  obtain ⟨s, hs, hcov⟩ := ρ.exists_finset_schubertVariety_eq hG P hm hne
  have hCY : IsClosed (ρ.schubertVariety P N m \ ρ.schubertCell P N m) := by
    simp only [MatrixRealisation.schubertCell, Set.sdiff_sdiff_right_self]
    exact IsClosed.inter isClosed_closure isClosed_closure
  refine VanishBelow.of_subset_biUnion (s.erase m)
    (fun ν _ => ρ.isLocallyClosed_schubertCell P ν) (hS.inter hCY.isLocallyClosed)
    (fun x hx => ?_) fun ν hν' Y hY hsub => ?_
  · obtain ⟨ν, hν', hxν⟩ := Set.mem_iUnion₂.1 (hcov.subset hx.2.1)
    refine Set.mem_biUnion (Finset.mem_erase.2 ⟨fun h => hx.2.2 ?_, hν'⟩) hxν
    subst h
    exact hxν
  · obtain ⟨hne', hνs⟩ := Finset.mem_erase.1 hν'
    exact hν ν ((hs ν).1 hνs).1 ((hs ν).1 hνs).2 hne' Y hY
      fun x hx => ⟨hn₀ (hsub hx).1.2.1, (hsub hx).1.1, (hsub hx).2⟩

include hG in
/-- **The weight space is that of the open stratum.** With the duality inputs of
`finrank_compactDeRham_eq`, in the part of dimension `n₀` and with `q = n₀ - ⟨2ρ, l⟩`. -/
theorem finrank_weightFunctor_eq_finrank_ext
    [HasDerivedCategory.{w}
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))]
    (Q : ObjectProperty (DerivedCategory
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))))
    [Q.IsClosedUnderIsomorphisms]
    (hO : ∀ n (a : ℤ),
      Q (((singleFunctor _ 0).obj (structureModuleOfDim (ρ.latticeAmbient N k) n))⟦a⟧))
    (hd : ∀ n, HasNatDuality Q k
      ((singleFunctor _ 0).obj (structureModuleOfDim (ρ.latticeAmbient N k) n))
      (((singleFunctor _ 0).obj
        (structureModuleOfDim (ρ.latticeAmbient N k) n))⟦((2 * n : ℕ) : ℤ)⟧))
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) (l : X →+ ℤ) {n₀ q : ℕ}
    (hn₀ : ρ.schubertVariety P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀)
    (hq : (q : ℤ) = n₀ - l P.twoRho)
    (hν : ∀ ν, P.IsDominant ν → P.DominanceLE ν m → ν ≠ m →
      ∀ Y : Set (ρ.latticeAmbient N k).left, IsLocallyClosed Y →
        Y ⊆ (dimensionLocus (ρ.latticeAmbient N k) n₀ : Set (ρ.latticeAmbient N k).left) ∩
          (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν) →
        VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) (q + 2) Y)
    (hSY : IsLocallyClosed (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m)) :
    Module.finrank k ((ρ.weightFunctor P N l).obj A) =
      Module.finrank k (Ext.{u} ((extendByZero hSY).obj A)
        (structureModule (ρ.latticeAmbient N k)) q) := zeta% clean% by
  have hS := ρ.isLocallyClosed_semiInfiniteCell P N l
  have hC : IsClosed (ρ.schubertVariety P N m) := isClosed_closure
  have hMC : IsZeroOn A ⟨(ρ.schubertVariety P N m)ᶜ, hC.isOpen_compl⟩ := fun W hW =>
    hA.2.isZeroOn W (hW.trans (fun x hx h => hx (ρ.closure_schubertCell hG P hm ▸ h)))
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  have hCY : IsClosed (ρ.schubertVariety P N m \ ρ.schubertCell P N m) := by
    simp only [MatrixRealisation.schubertCell, Set.sdiff_sdiff_right_self]
    exact IsClosed.inter isClosed_closure isClosed_closure
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_inter_of_vanishBelow hC hMC hn₀ hS Set.sdiff_subset hCY
    (vanishBelow_boundary_of_strata hG P ρ hm hne hn₀ hS hν) hSY
  exact (finrank_compactDeRham_eq hS Q hO hd hq fun n p hn _ =>
    subsingleton_ext_structureModuleOfDim_of_ne hC hMC hn₀ hS hn p).trans e.finrank_eq

end SatakePackage.LanglandsSatake

end
