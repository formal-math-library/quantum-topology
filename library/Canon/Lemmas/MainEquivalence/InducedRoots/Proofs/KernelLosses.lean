import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.TurnDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InducedPoles

/-!
# Kernels on the chains of a subgroup that lose a given degree

Let a kernel for a group `G` have poles of order at most `p` in a representation. A chain for a
group `M → G` that loses more than the sum of `p`, along the line of a character in the restriction
of the representation, gives a chain for `G` where the kernel vanishes.

## Main results

* `MainEquivalence.eq_of_losesDegree`: a chain loses one degree only.
* `MainEquivalence.HasKernelPoles.vanishesAt_inducedFibre`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsTheory.Hecke LanglandsStatement LanglandsSpectral SatakeTheory.MainEquivalence
  SatakeTheory.ModuleFibre SatakeTheory.Tori
open DerivedGeometry.Prestack (SheafClasses)
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {ν : Fin (n + 1) → ℤ} {p : Fin s → ℤ} (hp : ∀ j, p j = ∑ i with e i = j, ν i)
  {W : FDComod.{u, u} k H} (hW₁ : Module.finrank k W = 1) {g : GroupLike k H}
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (g : H)) {z : (labelsActionFibre L e).obj}
  (hz : IsField ((labelsActionFibre L e).p.obj z)) {d : ℤ} (hd : losesDegree L e W d z)

omit [CharZero k] in
include hW₁ hz in
/-- Every chain over a field loses one degree only. -/
theorem eq_of_losesDegree {d' : ℤ} (hd : losesDegree L e W d z) (hd' : losesDegree L e W d' z) :
    d = d' := by
  have key {E : BunPoint X (hopfGroup k H)} (hE : IsField E.algebra) :
      ∃ q, HasFibreDegree (E.torsor.associatedBundle W) q := by
    have := hE.isDomain
    exact exists_hasFibreDegree_of_isDomain (R := E.algebra)
      (StatementNotions.isInvertible_of_rank_one
        (hW₁ ▸ E.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W))
  obtain ⟨a, ha⟩ := key (E := ((labelsFirst L _).obj z).fst.point) hz
  obtain ⟨b, hb⟩ := key (E := ((labelsLast L _).obj z).fst.point) hz
  linarith [(losesDegree_iff hW₁ hz hb ha).1 hd, (losesDegree_iff hW₁ hz hb ha).1 hd']

include hp hW₁ hW hz hd

/-- **A kernel for `G` with small poles** vanishes at the chains for `M` that lose more. -/
theorem HasKernelPoles.vanishesAt_inducedFibre {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂]
    [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
    {f : SheafClasses (labelsActionFibre L₂ e).deRham} {m : ℕ} {c : Fin m → Fin m → H₂}
    (hc : FDComod.IsComatrix (k := k) c)
    (hg : (g : H) ∈ Submodule.span k (Set.range fun q : Fin m × Fin m ↦ φ (c q.1 q.2)))
    (h : HasKernelPoles p c f) (hlt : ∑ i, ν i < d) :
    VanishesAt f ((inducedFibre i _).obj z) :=
  by_contra fun hf ↦ hlt.not_ge (HasKernelPoles.le_of_losesDegree hp hW₁ hW
    (FDComod.IsComatrix.map (i := φ) hc) hg (h.pullback_inducedFibre i hc) hz
    (mt (vanishesAt_pullbackClass_iff _).1 hf) hd)

end MainEquivalence
