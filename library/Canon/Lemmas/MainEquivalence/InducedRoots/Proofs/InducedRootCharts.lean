import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChangedCharts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedRootMap

/-!
# The canonical root of an induced chain, for any charts

## Main definitions

* `MainEquivalence.LieSplitting.IsMatchedRoot`: elements of the canonical roots of a chain and of
  the induced chain that correspond to each other by two bases.

## Main results

* `MainEquivalence.LieSplitting.exists_matchedRoot`: the isomorphism of roots.
* `MainEquivalence.LieSplitting.IsMatchedRoot.map`: it is natural.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open LanglandsStatement.FactorisationOperation (Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace MainEquivalence.LieSplitting

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂} (S : LieSplitting φ F₁ F)
  {X : Over (Spec (CommRingCat.of k))} [CharZero k] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {A B : ChainPoint.{u, w} X (hopfGroup k H₁)}
  (T : InducedBundles φ A) (U : InducedBundles φ B) {i j i' j' : 𝒜.Chart}
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)]
  (hA : IsSpinorChart 𝒜 F₁ A i) (hT : IsSpinorChart 𝒜 F T.chain j)
  (hB : IsSpinorChart 𝒜 F₁ B i') (hU : IsSpinorChart 𝒜 F U.chain j')
  {D : RootSet A.operation} {D' : RootSet B.operation}

theorem IsInducedRoot.congr_right {p q : ℕ}
    {K : Submodule A.algebra (OuterBundle A S.pos hA.isHecke)}
    {v : Fin p → OuterBundle A S.pos hA.isHecke} {u : Fin q → OuterBundle A S.pos hA.isHecke}
    {hT : IsSpinorChart 𝒜 F T.chain i} {s : (hA.toSpinorSpace hH₁).line D}
    {t t' : (hT.toSpinorSpace hH₂).line D} (h : S.IsInducedRoot hH₁ hH₂ T hA hT D K v u s t)
    (e : t = t') : S.IsInducedRoot hH₁ hH₂ T hA hT D K v u s t' :=
  e ▸ h

/-- An element `s` of the canonical root of a chain and an element `t` of that of the induced chain
correspond to each other by the bases `v` and `u`, for any charts. -/
def IsMatchedRoot {p q : ℕ} (K : Submodule A.algebra (OuterBundle A S.pos hA.isHecke))
    (v : Fin p → OuterBundle A S.pos hA.isHecke) (u : Fin q → OuterBundle A S.pos hA.isHecke)
    (s : (hA.toSpinorSpace hH₁).line D) (t : (hT.toSpinorSpace hH₂).line D) : Prop :=
  S.IsInducedRoot hH₁ hH₂ T hA (hT.of_mem hA.mem) D K v u s
    (hT.rootChange hH₂ (hT.of_mem hA.mem) D t)

/-- **The canonical root of an induced chain.** -/
theorem exists_matchedRoot {p q : ℕ} {K : Submodule A.algebra (OuterBundle A S.pos hA.isHecke)}
    {v : Fin p → OuterBundle A S.pos hA.isHecke} {u : Fin q → OuterBundle A S.pos hA.isHecke}
    (hv : IsBasisModulo K (bundleRange S.pos hA.isHecke D.before) v)
    (hu : IsBasisModulo K (bundleRange S.pos hA.isHecke D.after) u) {m : ChainNode A.operation}
    {e : ℕ} (hK : deepRange S.pos hA.isHecke m e ≤ K) :
    ∃ ψ : (hA.toSpinorSpace hH₁).line D ≃ₗ[A.algebra] (hT.toSpinorSpace hH₂).line D,
      ∀ s, S.IsMatchedRoot hH₁ hH₂ T hA hT K v u s (ψ s) := by
  obtain ⟨ψ, hψ⟩ := S.exists_inducedRoot hH₁ hH₂ T hA (hT.of_mem hA.mem) D hv hu hK
  let χ : ((hT.of_mem hA.mem).toSpinorSpace hH₂).line D ≃ₗ[A.algebra]
      (hT.toSpinorSpace hH₂).line D := (hT.rootChange hH₂ (hT.of_mem hA.mem) D).symm
  refine ⟨ψ ≪≫ₗ χ, fun s => ?_⟩
  have e : hT.rootChange hH₂ (hT.of_mem hA.mem) D (χ (ψ s)) = ψ s :=
    (hT.rootChange hH₂ (hT.of_mem hA.mem) D).apply_symm_apply (ψ s)
  exact (hψ s).congr_right S hH₁ hH₂ T hA e.symm

/-- **It is natural.** -/
theorem IsMatchedRoot.map {f : ChainPoint.Hom A B} (hD : RootSet.IsComap f.operation D D')
    {m : ChainNode A.operation} {m' : ChainNode B.operation}
    (hm : m.around Set.univ ≤ (m'.around Set.univ).lift f.operation) {e p q : ℕ}
    {v : Fin p → OuterBundle A S.pos hA.isHecke} {u : Fin q → OuterBundle A S.pos hA.isHecke}
    (hv : IsBasisModulo (deepRange S.pos hA.isHecke m e) (bundleRange S.pos hA.isHecke D.before) v)
    {s : (hA.toSpinorSpace hH₁).line D} {t : (hT.toSpinorSpace hH₂).line D}
    (h : S.IsMatchedRoot hH₁ hH₂ T hA hT (deepRange S.pos hA.isHecke m e) v u s t) :
    S.IsMatchedRoot hH₁ hH₂ U hB hU (deepRange S.pos hB.isHecke m' e) (S.posPush hA hB f ∘ v)
      (S.posPush hA hB f ∘ u) ((hA.toSpinorMap hH₁ hB f).lineMap hD s)
      ((hT.toSpinorMap hH₂ hU (InducedBundles.map T U f)).lineMap hD t) := by
  have e := hT.lineMap_rootChange hH₂ (hT.of_mem hA.mem) hU (hU.of_mem hB.mem)
    (InducedBundles.map T U f) hD t
  exact (IsInducedRoot.map S hH₁ hH₂ T U hA (hT.of_mem hA.mem) hB (hU.of_mem hB.mem) f hD hm hv
    h).congr_right S hH₁ hH₂ U hB e

end MainEquivalence.LieSplitting
