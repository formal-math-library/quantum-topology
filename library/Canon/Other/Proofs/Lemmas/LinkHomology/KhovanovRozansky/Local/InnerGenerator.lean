import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Basic
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateHom

/-!
# Maps of a replacement whose inside has a generator

Where the two tangles inside have a generator of characteristic `χ`, a chain map of degree
`(1 - n) χ` is not null, and any two of that degree differ by a factor up to null maps.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

namespace InnerTangle

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b : ℕ}
  {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')
  {n : ℕ} {χ q : ℤ} {f f' : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

lemma component_add_smul {p h : ZMod 2} (hf : L.IsOutsideLinear p h f)
    (hf' : L.IsOutsideLinear p h f') (r : ℚ) (a : I.target.OuterMark →₀ ℕ) :
    I.component (hf.add (hf'.smul r)) a = I.component hf a + r • I.component hf' a :=
  LinearMap.ext fun w => by
    simp only [component_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add]
    exact congrArg (_ + ·) (map_rat_smul (I.target.coefficient a) r _)

variable [IsEmpty ν.MarklessCircle] [IsEmpty ν'.MarklessCircle]

/-- A chain map of the degree of the generator whose component without marks outside is null is
null. -/
theorem isNullHomotopic_of_component_zero (hG : HasGenerator n T T' χ)
    (hf : L.IsChainMap n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) f)
    (h₀ : ν.IsStateNull ν' n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ)
      (I.component hf.1 0)) :
    L.IsNullHomotopic n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) f := by
  obtain ⟨hε, hgen⟩ := hG
  refine I.isNullHomotopic_of_component hf.1 fun a => ?_
  by_cases ha : a = 0
  · subst ha
    simpa using h₀
  · have := (hgen ν ν').2 (-((1 - (n : ℤ)) * χ - 2 * (a.degree : ℤ))) (by
      have : a.degree ≠ 0 := fun h => ha ((Finsupp.degree_eq_zero_iff a).1 h)
      linarith [show (1 : ℤ) ≤ (a.degree : ℤ) from by omega,
        show ((n : ℤ) - 1) * χ = -((1 - (n : ℤ)) * χ) by ring])
    exact Marking.isStateNull_of_subsingleton rfl hε (I.isStateMorphism_component hf a)

include I in
/-- There is a chain map of the degree of the generator that is not null, and every chain map of
that degree differs from a multiple of it by a null one. -/
theorem exists_chainMap_generator (hG : HasGenerator n T T' χ) :
    ∃ g, L.IsChainMap n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) g ∧
      ¬ L.IsNullHomotopic n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) g ∧
      ∀ f, L.IsChainMap n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) f →
        ∃ r : ℚ, L.IsNullHomotopic n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings)
          ((1 - n) * χ) (f + r • g) := by
  classical
  obtain ⟨hε, hgen⟩ := id hG
  obtain ⟨⟨e⟩, -⟩ := hgen ν ν'
  have key : ∀ s, s = -((1 - (n : ℤ)) * χ) → ((ν.tangleComplex n rfl ⟶
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n T.isInward)
        ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) s).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj (ν'.tangleComplex n hε)) ≃+ ℚ) → _ := fun s hs e => by
    subst hs
    exact Marking.exists_stateGenerator rfl hε e
  obtain ⟨g₀, hg₀, hn₀, hgen₀⟩ := key _ (by ring) e
  have hzero : ∀ q' : ℤ, ν.IsStateMorphism ν' n
      ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) q' 0 := fun q' => by
    have h0 : ∀ {p k l}, ν.IsStateMap ν' n p k l 0 := fun p₀ i j v _ s S c d h => by simp at h
    exact ⟨h0, by simp, 0, h0, LinearMap.ext fun v => by simp⟩
  obtain ⟨g, hg, hgc⟩ := I.exists_isChainMap_component_eq (q := (1 - (n : ℤ)) * χ)
    (Function.update 0 0 g₀) fun a => by
      by_cases ha : a = 0
      · subst ha
        simpa using hg₀
      · rw [Function.update_of_ne ha]
        exact hzero _
  have hg0 : I.component hg.1 0 = g₀ := by rw [hgc, Function.update_self]
  refine ⟨g, hg, fun hn => hn₀ ?_, fun f hf => ?_⟩
  · have := I.isStateNull_component hn hg.1 0
    rw [hg0] at this
    simpa using this
  · obtain ⟨r, hr⟩ := hgen₀ (I.component hf.1 0) (by simpa using I.isStateMorphism_component hf 0)
    refine ⟨r, I.isNullHomotopic_of_component_zero hG (hf.add (hg.smul r)) ?_⟩
    rwa [show I.component (hf.add (hg.smul r)).1 0 = _ from I.component_add_smul hf.1 hg.1 r 0,
      hg0]

include I in
/-- A chain map of the degree of the generator exists that is not null. -/
theorem exists_isChainMap_not_isNullHomotopic (hG : HasGenerator n T T' χ) :
    ∃ g, L.IsChainMap n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) g ∧
      ¬ L.IsNullHomotopic n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) g :=
  let ⟨g, hg, hn, _⟩ := I.exists_chainMap_generator hG
  ⟨g, hg, hn⟩

include I in
/-- Two chain maps of the degree of the generator, the first not null, differ by a factor up to
null maps. -/
theorem exists_smul_sub_isNullHomotopic (hG : HasGenerator n T T' χ)
    (hf : L.IsChainMap n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) f)
    (hn : ¬ L.IsNullHomotopic n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) f)
    (hf' : L.IsChainMap n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ) f') :
    ∃ r : ℚ, L.IsNullHomotopic n ((χ : ZMod 2) + T.numCrossings + T'.numCrossings) ((1 - n) * χ)
      (f' - r • f) := by
  obtain ⟨g, -, -, hgen⟩ := I.exists_chainMap_generator hG
  obtain ⟨r₀, h₀⟩ := hgen f hf
  obtain ⟨r₁, h₁⟩ := hgen f' hf'
  have hr : r₀ ≠ 0 := fun h => hn (by simpa [h] using h₀)
  refine ⟨r₁ / r₀, ?_⟩
  have h := h₁.sub (h₀.smul (r₁ / r₀))
  rwa [show f' + r₁ • g - (r₁ / r₀) • (f + r₀ • g) = f' - (r₁ / r₀) • f by
    rw [smul_add, smul_smul, div_mul_cancel₀ r₁ hr]
    abel] at h

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
