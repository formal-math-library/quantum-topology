import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ExtremalChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LaterParts

/-!
# The later part of a chain of two steps of extremal degree

Let a chain of bundles for a reductive group have a first and a last bundle that come from bundles
for a Levi subgroup. If both its steps raise the degree as much as their poles allow, then the first
bundle of its later part comes from the Levi subgroup too, with the lift of the last bundle.

## Main results

* `MainEquivalence.reducesAlong_liftedModification`: the first bundle of the later part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke ModuleOperation SatakeTheory.Tori PositiveGradedBialgebra
  SatakeTheory.Parabolic TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod.{u, u} k H}
  {χ : Λ} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (D : BorelTorus k H Λ)
  (hl : D.IsDominant l)
  (hχ : ∀ α ∈ D.positiveRoots, ∀ c, D.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace D.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace D.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace D.torus V ν ≠ ⊥ → l ν < l χ)
  -- the Levi subgroup, up to isomorphism
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
  (hker : RingHom.ker π = fixedIdeal (innerAction D.torus) l)
  {W : FDComod.{u, u} k H'} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] π (FDComod.coeffMap V ξ v))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H'))} {L₂ : StackLine (bunStack X (hopfGroup k H))}
  {i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X π))} {ρ σ σ' : ModuleOperation.{u + 1}}
  {o : ρ ⟶ σ'} {b : (curveLifts i o).obj} {b' : (curveLifts i (toLastPart σ)).obj}
  -- the chain and its later part
  {e : GlobalChain.Hom b.fst.1.chain b'.fst.1.chain} [IsIso e.map]
  {g : GlobalChain.Hom b.snd.1.chain b'.snd.1.chain}
  (hg : Function.Surjective (labelMap g.operation))
  (hr : Function.Surjective (labelMap e.operation))
  (h : e.comp (outerHom b') =
    (outerHom b).comp ((inducedGlobal π b.snd.1.chain).map (inducedGlobal π b'.snd.1.chain) g))
  {F : Type u} [Field F] [IsAlgClosed F] (ε : b.fst.1.chain.algebra ≃+* F)
  -- the first step
  {c₀ c₁ : GlobalCut b.fst.1.chain.operation}
  (h₀ : c₀.1 ≤ (cutAt ((forgetCurveRoots L₁ _).obj b.snd) (GlobalCut.start _)).1.lift
    (outerHom b).operation)
  (h₁ : c₁.1 ≤ (cutAt ((forgetCurveRoots L₂ _).obj b'.fst) (GlobalCut.start σ)).1.lift e.operation)
  {N : GlobalNode b.fst.1.chain.operation} (hN₀ : c₀.1 ≤ N) (hN₁ : c₁.1 ≤ N) {I : Type u}
  [Fintype I] {f : I → Fin b.fst.1.chain.operation.tgt.size} (hf : N.punctured ⊆ Set.range f)

include ε hH hl hχ hv hξv hξ hlt hπ hker hW₁ hW hr hg h h₀ h₁ in
/-- **The later part of a chain of two extremal steps** has a first bundle that comes from the Levi
subgroup, with the lift of its last bundle. -/
theorem reducesAlong_liftedModification {n : ℕ} (B : Module.Basis (Fin n) k V)
    {a : StepLabel (reachedNode σ) _ → ℤ}
    {a' : I → ℤ} (h₃ : HasPolesLE a (FDComod.coeff V B) (liftedModification b').off)
    (h' : HasPolesLE a' (FDComod.coeff V B) (stepBetween hN₀ hN₁ hf).off) {q q' : ℤ}
    (hQ : HasFibreDegree ((lastLift b').torsor.associatedBundle W) q)
    (hQ' : HasFibreDegree (((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L₁ _).obj b.snd)).torsor.associatedBundle W) q')
    (hq : q' = q + ∑ i, a i + ∑ i, a' i) :
    ReducesAlong (lastAlong b') (liftedModification b') := by
  let S := inducedGlobal π b'.snd.1.chain
  let t' : GlobalChain.Hom b'.fst.1.chain S.chain := outerHom b'
  have ht' : IsIso t'.map := isIso_outerHom_map b'
  let r : GlobalChain.Hom b.fst.1.chain S.chain := e.comp t'
  have hrm : IsIso r.map := inferInstanceAs (IsIso (e.map ≫ t'.map))
  have hr' : Function.Surjective (labelMap r.operation) :=
    hr.comp (surjective_labelMap_outerHom b')
  have h₂ : c₁.1 ≤ (liftNode b').lift r.operation :=
    h₁.trans ((GlobalNode.lift_monotone e.operation (firstStart_le b')).trans
      (GlobalNode.lift_comp e.operation t'.operation (liftNode b')).ge)
  have hp₁ : Modification.IsPush e.map.hom
      (overLift S (r := r) (lastStart_le b') h₂ (punctured_subset_range_liftLabel b'))
      (overLift S (r := t') (lastStart_le b') (firstStart_le b')
        (punctured_subset_range_liftLabel b')) :=
    isPush_overLift_comp S e t' (lastStart_le b') h₁ (firstStart_le b') h₂
      (punctured_subset_range_liftLabel b')
  have hp : Modification.IsPush e.map.hom
      (overLift S (r := r) (lastStart_le b') h₂ (punctured_subset_range_liftLabel b'))
      (liftedModification b') := by
    have h₃ := hp₁.comp (isPush_liftedModification b').symm
    have h₄ : (AlgHom.id k _).comp e.map.hom = e.map.hom := AlgHom.id_comp _
    exact h₄ ▸ h₃
  have H := reducesAlong_overLift hH D hl hχ hv hξv hξ hlt hπ hker hW₁ hW S (r := r) hr' hg
    h.symm h₀ ε (lastStart_le b') h₂ (punctured_subset_range_liftLabel b') hN₀ hN₁ hf B
    (h₃.of_injective hp (ConcreteCategory.bijective_of_isIso e.map).1) h' hQ hQ' hq
  exact H.of_isPush hp

end MainEquivalence
