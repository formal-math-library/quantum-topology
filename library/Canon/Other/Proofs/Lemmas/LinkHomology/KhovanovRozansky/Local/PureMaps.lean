import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerGenerator

/-!
# Maps of the inside only

A map over a disc is pure when it sends the chains of the inside to chains of the inside, with no
marks outside in the coefficients. A pure map is the extension of one map of the inside by the
identity of the outside. Pure maps compose, every morphism of the inside extends to a pure chain
map, and where the inside has a generator a chain map of its degree is pure up to null maps.

## Main definitions

* `TangleEmbedding.IsPure`: a map sends the chains of one tangle to those of another.

## Main results

* `TangleEmbedding.IsPure.comp`;
* `InnerTangle.exists_isPure_of_isStateMorphism`;
* `InnerTangle.exists_isPure_sub_isNullHomotopic`, `InnerTangle.exists_isPure_induces`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' D'' : LinkDiagram} {b b' : ℕ} {T : VirtualTangleDiagram b}
  {T' : VirtualTangleDiagram b'} {T'' : VirtualTangleDiagram b}
  {μ : LinkMarking D} {μ' : LinkMarking D'} {μ'' : LinkMarking D''}
  {ν : Marking T} {ν' : Marking T'} {ν'' : Marking T''}

namespace TangleEmbedding

/-- The map sends each chain of the first tangle to a chain of the second, with no other marks in
its coefficients. -/
def IsPure (ι : TangleEmbedding μ ν) (ι' : TangleEmbedding μ' ν')
    (f : μ.Chain →ₗ[ℚ] μ'.Chain) : Prop :=
  ∀ w, ∃ w', f (ι.extend w) = ι'.extend w'

variable {ι : TangleEmbedding μ ν} {ι' : TangleEmbedding μ' ν'} {ι'' : TangleEmbedding μ'' ν''}
  {f : μ.Chain →ₗ[ℚ] μ'.Chain} {g : μ'.Chain →ₗ[ℚ] μ''.Chain}

/-- The identity is pure. -/
theorem isPure_id (ι : TangleEmbedding μ ν) : ι.IsPure ι LinearMap.id :=
  fun w => ⟨w, rfl⟩

/-- Pure maps compose. -/
theorem IsPure.comp (hg : ι'.IsPure ι'' g) (hf : ι.IsPure ι' f) : ι.IsPure ι'' (g ∘ₗ f) := by
  intro w
  obtain ⟨w', hw'⟩ := hf w
  obtain ⟨w'', hw''⟩ := hg w'
  exact ⟨w'', by rw [LinearMap.comp_apply, hw', hw'']⟩

/-- A rational multiple of a pure map is pure. -/
theorem IsPure.smul (hf : ι.IsPure ι' f) (r : ℚ) : ι.IsPure ι' (r • f) := by
  intro w
  obtain ⟨w', hw'⟩ := hf w
  exact ⟨r • w', by rw [LinearMap.smul_apply, hw']; exact (map_rat_smul _ r w').symm⟩

end TangleEmbedding

namespace InnerTangle

variable {T₁ : VirtualTangleDiagram b} {L : DiagramMatching D D'} {ν₁ : Marking T}
  {ν₂ : Marking T₁} (I : InnerTangle L ν₁ ν₂) {n : ℕ} {p h : ZMod 2} {q : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A map linear over the outside is pure exactly when its components at the monomials other
than one vanish. -/
theorem isPure_iff (hf : L.IsOutsideLinear p h f) :
    I.source.IsPure I.target f ↔ ∀ a, a ≠ 0 → I.component hf a = 0 := by
  classical
  constructor
  · refine fun hp a ha => LinearMap.ext fun w => ?_
    obtain ⟨w', hw'⟩ := hp w
    rw [I.component_apply hf a w, hw', ← one_smul L.marking'.Ring (I.target.extend w'),
      ← I.target.outerMonomial_zero, I.target.coefficient_outerMonomial_smul_extend, if_neg
      (Ne.symm ha)]
    rfl
  · refine fun hz w => ⟨I.component hf 0 w, I.apply_extend hf (g := I.component hf 0) ?_ w⟩
    intro a
    split
    · next ha => rw [ha]
    · next ha => exact hz a ha

/-- Every morphism of the inside is that of a pure chain map. -/
theorem exists_isPure_of_isStateMorphism
    {g : ν₁.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν₂.StateChain}
    (hg : ν₁.IsStateMorphism ν₂ n p q g) :
    ∃ f, ∃ hf : L.IsChainMap n p q f,
      I.component hf.1 0 = g ∧ I.source.IsPure I.target f := by
  classical
  obtain ⟨f, hf, hc⟩ := I.exists_isChainMap_component_eq (q := q) (fun a => if a = 0 then g else 0)
    fun a => by
      by_cases ha : a = 0
      · subst ha
        simpa using hg
      · rw [if_neg ha]
        have hz : ∀ {p k l}, ν₁.IsStateMap ν₂ n p k l 0 :=
          fun p₀ i j v _ s S c d h => by simp at h
        exact ⟨hz, by simp, 0, hz, LinearMap.ext fun v => by simp⟩
  exact ⟨f, hf, by rw [hc, if_pos rfl],
    (I.isPure_iff hf.1).2 fun a ha => by rw [hc, if_neg ha]⟩

variable [IsEmpty ν₁.MarklessCircle] [IsEmpty ν₂.MarklessCircle] {χ : ℤ}

/-- Where the inside has a generator, a chain map of its degree differs from a pure one by a null
map. -/
theorem exists_isPure_sub_isNullHomotopic (hG : HasGenerator n T T₁ χ)
    (hp : p = (χ : ZMod 2) + T.numCrossings + T₁.numCrossings) (hq : q = (1 - n) * χ)
    (hf : L.IsChainMap n p q f) :
    ∃ f', L.IsChainMap n p q f' ∧ I.source.IsPure I.target f' ∧
      L.IsNullHomotopic n p q (f - f') := by
  classical
  subst hp hq
  obtain ⟨f', hf', hc, hpure⟩ :=
    I.exists_isPure_of_isStateMorphism (by simpa using I.isStateMorphism_component hf 0)
  refine ⟨f', hf', hpure, ?_⟩
  have e : f - f' = f + (-1 : ℚ) • f' := by module
  rw [e]
  refine I.isNullHomotopic_of_component_zero hG (hf.add (hf'.smul _)) ?_
  rw [show I.component (hf.add (hf'.smul (-1))).1 0 = _ from I.component_add_smul hf.1 hf'.1 (-1) 0,
    hc]
  have hz : ∀ {p k l}, ν₁.IsStateMap ν₂ n p k l 0 := fun p₀ i j v _ s S c d h => by simp at h
  refine ⟨0, 0, hz, by simp, hz, LinearMap.ext fun w => ?_⟩
  simp

/-- Where the inside has a generator, what a chain map of its degree induces a pure one induces
too. -/
theorem exists_isPure_induces (hG : HasGenerator n T T₁ χ)
    (hp : p = (χ : ZMod 2) + T.numCrossings + T₁.numCrossings) (hq : q = (1 - n) * χ)
    (hD : resolutionParity D + p = resolutionParity D')
    (hf : L.IsChainMap n p q f) {φ : GradedMap n D D'} (hφ : L.Induces n q f φ) :
    ∃ f', L.IsChainMap n p q f' ∧ I.source.IsPure I.target f' ∧ L.Induces n q f' φ ∧
      L.IsNullHomotopic n p q (f - f') := by
  obtain ⟨f', hf', hpure, hnull⟩ := I.exists_isPure_sub_isNullHomotopic hG hp hq hf
  exact ⟨f', hf', hpure, hφ.congr hf hf' hnull hD, hnull⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
