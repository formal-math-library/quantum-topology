import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CofinalBorel
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.WeightSplitting

/-!
# Counting the translations of an orbit by cohomology

The translations of the orbit `Gr^m` whose cocharacters pair to `e` with `2ρ` are at most as many as
the dimension of `H^e(IC_m)`.  For a quasi-minuscule `θ` none of them has `e = 0`, so the open
orbit of `Gr^{≤θ}` has at most as many cells as the cohomology outside the middle degree has
dimensions.

## Main results

* `SatakeTheory.card_translations_le_finrank_pointPushforward`: the count in each degree.
* `SatakeTheory.exists_twoRho_eq_two_mul_of_mem_arcOrbit`: the degrees of a quasi-minuscule orbit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG

/-- The translations of the orbit of a quasi-minuscule cocharacter pair with `2ρ` to non-zero
even numbers. -/
theorem exists_twoRho_eq_two_mul_of_mem_arcOrbit {θ : X →+ ℤ} (h0 : θ ≠ 0) (hθ : P.IsDominant θ)
    (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) {l : X →+ ℤ}
    (hl : P.grassmannianPoint l ∈ P.arcOrbit θ) : ∃ z : ℤ, z ≠ 0 ∧ l P.twoRho = 2 * z := by
  obtain ⟨α, hα, hαθ⟩ := P.exists_isCoroot_of_quasiMinimal hG h0 hθ hcone hmin
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hG
  obtain ⟨i, hi, rfl⟩ := hpos ▸ hα
  obtain rfl : D.P.coroot i = θ :=
    (HopfAlgebra.BorelTorus.isCoroot_coroot hev hbrd i).unique P hαθ
  obtain ⟨f, hf, rfl⟩ := HopfAlgebra.BorelTorus.exists_apply_eq_of_mem_arcOrbit hev htor hsurj
    ((HopfAlgebra.BorelTorus.isDominant_iff hev hpos).1 hθ) hl
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hf
  rw [← (hσ i).1]
  let := D.P.indexNeg
  have key : ∀ j, b.IsPos j → ∃ z : ℤ, z ≠ 0 ∧ D.P.coroot j P.twoRho = 2 * z := fun j hj => by
    have hc : D.P.coroot j ∈ AddSubmonoid.closure P.positiveCoroots :=
      AddSubmonoid.subset_closure
        ((HopfAlgebra.BorelTorus.positiveCoroots_eq hev hbrd hpos).symm ▸
          Set.mem_image_of_mem _ hj)
    obtain ⟨n, hn, hn0⟩ := P.exists_twoRho_eq_two_mul hG hc
    exact ⟨n, fun h => D.P.flip.ne_zero j (hn0 (by exact_mod_cast h)), hn⟩
  by_cases hp : b.IsPos (σ i)
  · exact key _ hp
  · obtain ⟨z, hz0, hz⟩ := key _ ((RootPairing.Base.IsPos.neg_iff_not b (σ i)).2 hp)
    rw [RootPairing.indexNeg_neg, RootPairing.coroot_reflectionPerm,
      RootPairing.coreflection_apply_self, AddMonoidHom.neg_apply] at hz
    exact ⟨-z, neg_ne_zero.2 hz0, by omega⟩

/-- **The translations of `Gr^m` of degree `e` are at most as many as the dimension of
`H^e(IC_m)`.** -/
theorem card_translations_le_finrank_pointPushforward (ρ : MatrixRealisation k H) {N : ℕ}
    {m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) (e : ℤ) :
    Module.Finite k ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ∧
    Nat.card {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit m ∧ l P.twoRho = e} ≤
      Module.finrank k ((pointPushforward (ρ.latticeAmbient N k) e).obj A) := by
  have hS : ρ.IsSatakeModule P N A := IsIntersectionCohomology.isSatakeModule hG P ρ hm hA
  obtain ⟨s, hs⟩ := exists_finset_subsingleton_weightFunctor hG P ρ N
  obtain ⟨E⟩ := nonempty_weightSplitting hG P ρ hS e
  have hfin := finite_of_splitting (F := ρ.weightFunctor P N) E s (fun l hl => hs l hl A)
    fun l => finite_weightFunctor hG P ρ N l hS
  have : Finite {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit m ∧ l P.twoRho = e} :=
    Set.Finite.to_subtype ((P.finite_setOf_grassmannianPoint_mem_closure hG
      (fun n hn => P.closure_arcOrbit_eq hG hn) hm).subset fun l hl => subset_closure hl.1)
  exact ⟨hfin, card_le_finrank_of_splitting (F := ρ.weightFunctor P N) E fun l hl =>
    (finrank_weightFunctor_intersectionCohomology hG P ρ N l hm hA hl).2⟩

end SatakePackage.SatakeTheory
