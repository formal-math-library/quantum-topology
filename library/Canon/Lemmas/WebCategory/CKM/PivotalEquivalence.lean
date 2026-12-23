import Canon.Lemmas.Export.QuantumGroup.Pivotal
import Canon.Lemmas.Hopf.FDRepPivotalDual
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.WebCategory.PivotalFunctor
import Canon.Skein.Spider.CKMGamma.Equivalence

/-!
# Equivalences of pivotal categories from the spider of `SL_n` webs

The spider of `SL_n` webs is a pivotal category with the nested cups and caps, and the
representations of `U_q(sl_n)` form one with the pivotal element `K_{2ρ}`.  A functor is an
equivalence of pivotal categories between them, in the sense of
`Skein.CKM.GammaFunctor.IsPivotalEquivalence`, if and only if it is an equivalence of linear
categories onto `Rep(SL_n)` and a pivotal functor.

## Main results

* `Skein.CKM.isPivotalElem_K_twoRho`
* `Skein.CKM.GammaFunctor.isPivotalEquivalence_iff`
-/

open CategoryTheory QuantumGroup

namespace Skein.CKM

variable {K : Type} [Field K] {n : ℕ} {q : Kˣ}

variable (K n q) in
/-- The element `K_{2ρ}` is a pivotal element of `U_q(sl_n)`. -/
theorem isPivotalElem_K_twoRho : Hopf.IsPivotalElem K
    (Uq.K K q (RootDatum.rootLattice (glCartan n)) (glCartan n).twoRho) where
  isGroupLikeElem := Uq.isGroupLikeElem_K _
  antipode_antipode x := by
    rw [Uq.hopfAntipode_K]
    exact Uq.antipode_antipode_eq_conj _
      (Export.pairing_twoRho (CartanDatum.isFiniteType_typeA _)) x

variable [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
  {F : Spider n q ⥤ Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))} [F.Monoidal]

/-- **Equivalences of pivotal categories** from the spider onto `Rep(SL_n)` are the equivalences of
linear categories that are pivotal functors. -/
theorem GammaFunctor.isPivotalEquivalence_iff :
    GammaFunctor.IsPivotalEquivalence F ↔
      (∃ h : ∀ X, repSLn n q (F.obj X), FurtherTheory.IsLinearEquivalenceOnto K (repSLn n q) F h) ∧
        @TensorCat.IsPivotalFunctor _ _ _ _ _ _ _ _ _
          (Hopf.FDRep.pivotalCategory (isPivotalElem_K_twoRho K n q)) F _ := by
  let := Hopf.FDRep.pivotalCategory (isPivotalElem_K_twoRho K n q)
  refine and_congr_right fun _ => ?_
  rw [PlanarWebCategory.isPivotalFunctor_iff]
  refine ⟨fun h => ?_, fun h k => (Hopf.FDRep.isPivotal_iff _).1 (h (upward k))⟩
  have up (k : Label n) : ((PlanarWebCategory.strandTwoSidedDual (relations n q) (upward k)).map
      F).IsPivotal := (Hopf.FDRep.isPivotal_iff _).2 (h k)
  intro c
  obtain hc | hc : c = upward c.1 ∨ c = (signature n).dual (upward c.1) :=
    (Int.units_eq_one_or c.2).imp (Prod.ext rfl) (Prod.ext rfl)
  · rw [hc]
    exact up c.1
  · rw [hc]
    exact PlanarWebCategory.isPivotal_map_dual (up c.1)

end Skein.CKM
