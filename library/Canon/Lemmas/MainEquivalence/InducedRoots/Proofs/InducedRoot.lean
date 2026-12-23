import Canon.Lemmas.MainEquivalence.InducedRoots.DeepParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RootLattices

/-!
# The canonical root of an induced chain

Bases of the first isotropic part of the sections of the two bundles of a run, modulo a common
submodule of multiples, identify the canonical root of a chain with that of the induced chain.

## Main definitions

* `MainEquivalence.LieSplitting.IsInducedRoot`: elements that correspond to each other.

## Main results

* `MainEquivalence.LieSplitting.exists_inducedRoot`: the isomorphism of roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory QuadraticMap
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.OneLabel (wholeDisc)

set_option linter.unusedSectionVars false -- slow on relative determinants

attribute [local instance] SatakeTheory.invertibleTwo

namespace MainEquivalence.LieSplitting

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂} (S : LieSplitting φ F₁ F)
  {X : Over (Spec (CommRingCat.of k))} [CharZero k] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {A : ChainPoint.{u, w} X (hopfGroup k H₁)}
  (T : InducedBundles φ A) {i : 𝒜.Chart} (hA : IsSpinorChart 𝒜 F₁ A i)
  (hT : IsSpinorChart 𝒜 F T.chain i) (D : RootSet A.operation) [Subsingleton (Label A.operation)]

variable (F₁) in
/-- The quadratic form of the induced chain. -/
abbrev rootForm : QuadraticForm A.algebra (OuterSections T.chain hA.isHecke) :=
  (hT.toSpinorSpace hH₂).form

variable (F₁) in
/-- The first lattice of the induced chain. -/
abbrev rootBefore : Submodule A.algebra (OuterSections T.chain hA.isHecke) :=
  (hT.toSpinorSpace hH₂).before D

/-- The first isotropic part of the sections off the points. -/
abbrev posMap : OuterBundle A S.pos hA.isHecke →ₗ[A.algebra] OuterSections T.chain hA.isHecke :=
  nodePart T (topNode hA.isHecke) S.inl

/-- The second isotropic part of the sections off the points. -/
abbrev negMap : OuterBundle A S.neg hA.isHecke →ₗ[A.algebra] OuterSections T.chain hA.isHecke :=
  nodePart T (topNode hA.isHecke) S.inr

/-- The sections of the first chain off the points. -/
abbrev leviMap : OuterSections A hA.isHecke →ₗ[A.algebra] OuterSections T.chain hA.isHecke :=
  S.leviPart T (topNode hA.isHecke)

theorem isHyperbolicSum_rootForm : IsHyperbolicSum (rootForm F₁ hH₂ T hA hT)
    (hA.toSpinorSpace hH₁).form (S.leviMap T hA) (LinearMap.range (S.posMap T hA))
      (LinearMap.range (S.negMap T hA)) :=
  S.isHyperbolicSum 𝒜 T hA.isHecke i

theorem leviMap_mem_before (x : OuterSections A hA.isHecke)
    (hx : x ∈ (hA.toSpinorSpace hH₁).before D) :
    S.leviMap T hA x ∈ rootBefore F₁ hH₂ T hA hT D := by
  have h := hT.before_eq hH₂ D
  rw [hA.before_eq] at hx
  exact h.ge (S.leviPart_mem T hA.isHecke D.before hx)

theorem before_chain : rootBefore F₁ hH₂ T hA hT D =
    ((hA.toSpinorSpace hH₁).before D).map (S.leviMap T hA) ⊔
      polarSum (rootForm F₁ hH₂ T hA hT) (LinearMap.range (S.negMap T hA))
        ((bundleRange S.pos hA.isHecke D.before).map (S.posMap T hA)) := by
  rw [hA.before_eq hH₁]
  exact (hT.before_eq hH₂ D).trans
    (S.outerRange_chain 𝒜 T hA.isHecke i D.before (hT.isLagrangian hH₂ D.before))

theorem after_chain : (hT.toSpinorSpace hH₂).after D =
    ((hA.toSpinorSpace hH₁).after D).map (S.leviMap T hA) ⊔
      polarSum (rootForm F₁ hH₂ T hA hT) (LinearMap.range (S.negMap T hA))
        ((bundleRange S.pos hA.isHecke D.after).map (S.posMap T hA)) := by
  rw [hA.after_eq hH₁]
  exact (hT.after_eq hH₂ D).trans
    (S.outerRange_chain 𝒜 T hA.isHecke i D.after (hT.isLagrangian hH₂ D.after))

/-- An element `s` of the root of a chain and an element `t` of the root of the induced chain arise
from one vector, by the creation of sections `v` and of sections `u` of the first isotropic part. -/
def IsInducedRoot {p q : ℕ} (K : Submodule A.algebra (OuterBundle A S.pos hA.isHecke))
    (v : Fin p → OuterBundle A S.pos hA.isHecke) (u : Fin q → OuterBundle A S.pos hA.isHecke)
    (s : (hA.toSpinorSpace hH₁).line D) (t : (hT.toSpinorSpace hH₂).line D) : Prop :=
  AreCreated (R := A.algebra) (Q := rootForm F₁ hH₂ T hA hT) (L := rootBefore F₁ hH₂ T hA hT D)
    (((hA.toSpinorSpace hH₁).after D).map (S.leviMap T hA) ⊔
      polarSum (rootForm F₁ hH₂ T hA hT) (LinearMap.range (S.negMap T hA)) (K.map (S.posMap T hA)))
    (S.posMap T hA ∘ v) (S.posMap T hA ∘ u)
    (fockMap (S.leviMap T hA) (S.isHyperbolicSum_rootForm hH₁ hH₂ T hA hT).form_map
      (S.leviMap_mem_before hH₁ hH₂ T hA hT D) s.1) t.1

/-- Vectors dual to a basis. -/
theorem exists_isDualModulo (n : ChainNode A.operation) {p : ℕ}
    {K : Submodule A.algebra (OuterBundle A S.pos hA.isHecke)}
    {v : Fin p → OuterBundle A S.pos hA.isHecke}
    (hv : IsBasisModulo K (bundleRange S.pos hA.isHecke n) v) {m : ChainNode A.operation} {e : ℕ}
    (hK : deepRange S.pos hA.isHecke m e ≤ K) :
    ∃ w, IsDualModulo (rootForm F₁ hH₂ T hA hT) (LinearMap.range (S.negMap T hA))
      (K.map (S.posMap T hA)) ((bundleRange S.pos hA.isHecke n).map (S.posMap T hA))
      (S.posMap T hA ∘ v) w := by
  have h := hT.isLagrangian hH₂ n
  refine (S.isHyperbolicSum 𝒜 T hA.isHecke i).exists_isDualModulo
    (M := outerRange hA.isHecke n) ((S.outerRange_chain 𝒜 T hA.isHecke i n h) ▸ h) ?_
    ((isBasisModulo_map_iff (S.injective_nodePart T _)).2 hv) ?_
  · exact LinearMap.map_le_range
  · exact (S.exists_finset_mem_deepRange hH₂ T hT hA.card_points n m e).imp fun Y hY x hx h =>
      Submodule.map_mono hK (hY x hx h)

/-- **The root of an induced chain.** -/
theorem exists_inducedRoot {p q : ℕ} {K : Submodule A.algebra (OuterBundle A S.pos hA.isHecke)}
    {v : Fin p → OuterBundle A S.pos hA.isHecke} {u : Fin q → OuterBundle A S.pos hA.isHecke}
    (hv : IsBasisModulo K (bundleRange S.pos hA.isHecke D.before) v)
    (hu : IsBasisModulo K (bundleRange S.pos hA.isHecke D.after) u) {m : ChainNode A.operation}
    {e : ℕ} (hK : deepRange S.pos hA.isHecke m e ≤ K) :
    ∃ ψ : (hA.toSpinorSpace hH₁).line D ≃ₗ[A.algebra] (hT.toSpinorSpace hH₂).line D,
      ∀ s, S.IsInducedRoot hH₁ hH₂ T hA hT D K v u s (ψ s) :=
  (S.exists_isDualModulo hH₂ T hA hT D.before hv hK).elim fun _ hw =>
  (S.exists_isDualModulo hH₂ T hA hT D.after hu hK).elim fun _ hx =>
  (hA.exists_spinor_before_after hH₁ D).elim fun _ hc => hc.2.elim fun _ h => h.elim fun _ h =>
    h.elim fun _ h => (S.isHyperbolicSum_rootForm hH₁ hH₂ T hA hT).exists_inducedVacuum
      LinearMap.map_le_range LinearMap.map_le_range (hA.isLagrangian_before hH₁ D)
      (hT.isLagrangian_before hH₂ D) (S.before_chain hH₁ hH₂ T hA hT D)
      (S.after_chain hH₁ hH₂ T hA hT D) (S.leviMap_mem_before hH₁ hH₂ T hA hT D) hc.1 h.1 h.2 hw hx

end MainEquivalence.LieSplitting
