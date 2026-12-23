import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.EquivalenceGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureExtension

/-!
# A pure map is one map of the inside

A pure chain map is its component without marks outside, extended. So it gives one with the same
component on every replacement with the same inside, null exactly when it is, and an equivalence
if it is.

## Main results

* `InnerTangle.IsPure.apply_extend`;
* `InnerTangle.exists_isPure_same`: the pure map of another replacement.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' E E' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}
  {ν : Marking T} {ν' : Marking T'} {n : ℕ} {p h : ZMod 2} {q : ℤ}

namespace TangleEmbedding

variable {μ : LinkMarking D} {μ' : LinkMarking D'} {d d' : ℕ} {U : VirtualTangleDiagram d}
  {U' : VirtualTangleDiagram d'} {τ : Marking U} {τ' : Marking U'} {ι : TangleEmbedding μ ν}
  {ι' : TangleEmbedding μ' ν'} {κ : TangleEmbedding μ τ} {κ' : TangleEmbedding μ' τ'}
  {f : μ.Chain →ₗ[ℚ] μ'.Chain}

end TangleEmbedding

namespace InnerTangle

variable {L : DiagramMatching D D'} (I : InnerTangle L ν ν')
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A pure map linear over the outside is its component without marks outside, extended. -/
theorem IsPure.apply_extend (hf : L.IsOutsideLinear p h f)
    (hp : I.source.IsPure I.target f) (w : ν.StateChain) :
    f (I.source.extend w) = I.target.extend (I.component hf 0 w) := by
  classical
  refine I.apply_extend hf (fun a => ?_) w
  split
  · next ha => rw [ha]
  · next ha => exact (I.isPure_iff hf).1 hp a ha

lemma isStateNull_zero : ν.IsStateNull ν' n p q 0 := by
  have hz : ∀ {p k l}, ν.IsStateMap ν' n p k l 0 := fun p₀ i j v _ s S c d h => by simp at h
  exact ⟨0, 0, hz, by simp, hz, LinearMap.ext fun v => by simp⟩

/-- A pure map is null exactly when its component without marks outside is. -/
theorem IsPure.isNullHomotopic_iff (hf : L.IsOutsideLinear p 0 f)
    (hp : I.source.IsPure I.target f) :
    L.IsNullHomotopic n p q f ↔ ν.IsStateNull ν' n p q (I.component hf 0) := by
  rw [I.isNullHomotopic_iff hf]
  refine ⟨fun h => by simpa using h 0, fun h a => ?_⟩
  by_cases ha : a = 0
  · subst ha
    simpa using h
  · rw [(I.isPure_iff hf).1 hp a ha]
    exact isStateNull_zero

variable {M : DiagramMatching E E'} (J : InnerTangle M ν ν')

include I in
/-- A pure chain map gives, on another replacement with the same inside, a pure one that acts on
the inside alike, is null exactly when it is and is an equivalence if it is. -/
theorem exists_isPure_same (hf : L.IsChainMap n p q f) (hp : I.source.IsPure I.target f) :
    ∃ (g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain)
      (φ : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain),
      ν.IsStateMorphism ν' n p q φ ∧ M.IsChainMap n p q g ∧ J.source.IsPure J.target g ∧
      (∀ w, f (I.source.extend w) = I.target.extend (φ w)) ∧
      (∀ w, g (J.source.extend w) = J.target.extend (φ w)) ∧
      (M.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f) ∧
      (q = 0 → L.IsHomotopyEquivalence n p f → M.IsHomotopyEquivalence n p g) := by
  classical
  have hφ : ν.IsStateMorphism ν' n p q (I.component hf.1 0) := by
    simpa using I.isStateMorphism_component hf 0
  obtain ⟨g, hg, hgc, hgp⟩ := J.exists_isPure_of_isStateMorphism hφ
  refine ⟨g, _, hφ, hg, hgp, IsPure.apply_extend I hf.1 hp, fun w => ?_, ?_, ?_⟩
  · rw [IsPure.apply_extend J hg.1 hgp, hgc]
  · rw [IsPure.isNullHomotopic_iff I hf.1 hp, IsPure.isNullHomotopic_iff J hg.1 hgp, hgc]
  rintro rfl ⟨-, f', hf', h₁, h₂⟩
  obtain ⟨φ', hφ', n₁, n₂⟩ : ∃ φ', ν'.IsStateMorphism ν n p 0 φ' ∧
      ν.IsStateNull ν n 0 0 (φ' ∘ₗ I.component hf.1 0 - LinearMap.id) ∧
      ν'.IsStateNull ν' n 0 0 (I.component hf.1 0 ∘ₗ φ' - LinearMap.id) :=
    I.exists_stateInverse_component hf hf' h₁ h₂
  obtain ⟨g', hg', hgc', hgp'⟩ := J.symm.exists_isPure_of_isStateMorphism hφ'
  have hc : ∀ a, J.component hg.1 a = if a = 0 then I.component hf.1 0 else 0 := fun a => by
    split
    · next ha => rw [ha, hgc]
    · next ha => exact (J.isPure_iff hg.1).1 hgp a ha
  have hc' : ∀ a, J.symm.component hg'.1 a = if a = 0 then φ' else 0 := fun a => by
    split
    · next ha => rw [ha, hgc']
    · next ha => exact (J.symm.isPure_iff hg'.1).1 hgp' a ha
  exact ⟨hg, g', hg', J.isNullHomotopic_comp_sub_id hg.1 hg'.1 hc hc' n₁,
    J.symm.isNullHomotopic_comp_sub_id hg'.1 hg.1 hc' hc n₂⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
