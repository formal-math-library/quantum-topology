import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaApexClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaLowest

/-!
# The line of lowest classes of the intersection cohomology of a Schubert variety

The cohomology of `IC_μ` vanishes below the degree `-⟨2ρ, μ⟩` of the lowest translation, and is
a line in this degree: only the lowest translation has weight there, and the closure of the orbit
meets its semi-infinite orbit in one point.

## Main results

* `SatakeTheory.exists_lowest_ext`: the classes of lowest degree out of `O_m` are a line.
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra operatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {μ : X →+ ℤ}
  (hμ : P.IsDominant μ)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsIntersectionCohomology P N μ A) {m : ℕ}
  (hm : ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) m)

include hG hμ hA

/-- The weights of degree at most that of the lowest translation, other than it, do not occur. -/
theorem subsingleton_weightFunctor_of_le_lowest {y l : X →+ ℤ} (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hl : l P.twoRho ≤ y P.twoRho) (hly : l ≠ y) :
    Subsingleton ((ρ.weightFunctor P N l).obj A) := by
  have := hG.1
  obtain ⟨μ', hμ', hyμ', habove⟩ :=
    P.exists_dominant_above hG (fun l hl => P.closure_arcOrbit_eq hG hl) hy
  obtain rfl : μ' = μ := (P.existsUnique_mem_arcOrbit hG _).unique ⟨hμ', hyμ'⟩ ⟨hμ, hyμ⟩
  refine subsingleton_weightFunctor_intersectionCohomology hG P ρ N l hμ hA fun hcl => hly ?_
  obtain ⟨j, hj, hj0⟩ := P.exists_twoRho_eq_two_mul hG (habove l hcl)
  rw [AddMonoidHom.sub_apply] at hj
  exact sub_eq_zero.1 (hj0 (by omega))

/-- The cohomology of `IC_μ` in the degree of the lowest translation is a line. -/
theorem finrank_pointPushforward_lowest {y : X →+ ℤ} (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) :
    Module.finrank k ((pointPushforward (ρ.latticeAmbient N k) (y P.twoRho)).obj A) = 1 := by
  have := hG.1
  have hS : ρ.IsSatakeModule P N A := IsIntersectionCohomology.isSatakeModule hG P ρ hμ hA
  obtain ⟨-, hpoint⟩ := lowest_translation hG P hμ hy hyμ
  obtain ⟨E⟩ := nonempty_weightSplitting hG P ρ hS (y P.twoRho)
  obtain ⟨hcard, hpos⟩ := finrank_weightFunctor_intersectionCohomology hG P ρ N y hμ hA hyμ
  have : Subsingleton ↥(P.semiInfiniteOrbit y ∩ closure (P.arcOrbit μ)) :=
    ⟨fun a b => Subtype.ext <| (hpoint y (by simp [BorelTorus.DominanceLE]) a a.2.1 a.2.2).trans
      (hpoint y (by simp [BorelTorus.DominanceLE]) b b.2.1 b.2.2).symm⟩
  have : Subsingleton (irreducibleComponents
      ↥(P.semiInfiniteOrbit y ∩ closure (P.arcOrbit μ))) :=
    ⟨fun C D => Subtype.ext <| (Subsingleton.eq_univ_of_nonempty C.2.1.nonempty).trans
      (Subsingleton.eq_univ_of_nonempty D.2.1.nonempty).symm⟩
  have hw : Module.finrank k ((ρ.weightFunctor P N y).obj A) = 1 :=
    le_antisymm (hcard.trans_le (Finite.card_le_one_iff_subsingleton.2 ‹_›)) hpos
  exact (finrank_eq_of_splitting (F := ρ.weightFunctor P N) E rfl fun l hl =>
    subsingleton_weightFunctor_of_le_lowest hG P ρ hμ hA hy hyμ hl.le).trans hw

/-- The cohomology of `IC_μ` vanishes below the degree of the lowest translation. -/
theorem subsingleton_pointPushforward_of_lt_lowest {y : X →+ ℤ} (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) {e : ℤ} (he : e < y P.twoRho) :
    Subsingleton ((pointPushforward (ρ.latticeAmbient N k) e).obj A) := by
  obtain ⟨E⟩ := nonempty_weightSplitting hG P ρ
    (IsIntersectionCohomology.isSatakeModule hG P ρ hμ hA) e
  exact subsingleton_of_splitting (F := ρ.weightFunctor P N) E fun l hl =>
    subsingleton_weightFunctor_of_le_lowest hG P ρ hμ hA hy hyμ (by omega) fun h => by
      rw [h] at hl; omega

include hm in
/-- **The lowest classes are a line.** If the Schubert variety of `μ` has ambient dimension `m`,
the classes of `IC_μ` out of `O_m` vanish below the degree `s = m - ⟨2ρ, μ⟩`, which is at least
zero, and form a line in degree `s`. -/
theorem exists_lowest_ext : ∃ s : ℕ, (s : ℤ) + μ P.twoRho = m ∧
    (∀ q, q < s → Subsingleton (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) m) A q)) ∧
    ∃ v : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) m) A s,
      v ≠ 0 ∧ ∀ w, ∃ c : k, c • v = w := by
  have := hG.1
  have hM := fun x => isZero_stalkAb_of_notMem_dimensionLocus hG P hμ ρ hA hm (x := x)
  obtain ⟨y, hy, hyμ⟩ := exists_antidominant_mem_arcOrbit hG P hμ
  obtain ⟨hy2, -⟩ := lowest_translation hG P hμ hy hyμ
  have hline := finrank_pointPushforward_lowest hG P ρ hμ hA hy hyμ
  have hmy : 0 ≤ (m : ℤ) + y P.twoRho := by
    by_contra! h
    have := subsingleton_pointPushforward_of_lt hM h
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)
      (M := (pointPushforward (ρ.latticeAmbient N k) (y P.twoRho)).obj A)).symm.trans hline)
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hmy
  refine ⟨s, by omega, fun q hq => ?_, ?_⟩
  · have := subsingleton_pointPushforward_of_lt_lowest hG P ρ hμ hA hy hyμ (e := (q : ℤ) - m)
      (by omega)
    obtain ⟨e⟩ := nonempty_linearEquiv_pointPushforward hM (e := (q : ℤ) - m) (p := q) (by omega)
    exact e.toEquiv.symm.injective.subsingleton
  · obtain ⟨e⟩ := nonempty_linearEquiv_pointPushforward hM (e := y P.twoRho) (p := s) (by omega)
    exact finrank_eq_one_iff'.1 (e.finrank_eq.symm.trans hline)

end SatakePackage.SatakeTheory

end
