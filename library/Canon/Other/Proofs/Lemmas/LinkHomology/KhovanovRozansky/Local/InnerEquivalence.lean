import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateIso

/-!
# Equivalences of a replacement from isomorphisms of its inside

Where the complexes of the two tangles inside are isomorphic in the homotopy category, up to a shift
of parity, the replacement has a homotopy equivalence of that parity.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}

namespace InnerTangle

variable {L : DiagramMatching D D'} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')
  {n : ℕ} {p : ZMod 2}

open scoped Classical in
/-- A map whose only component is the one without marks outside is that component on the inside. -/
lemma apply_extend {h : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsOutsideLinear p h f)
    {g : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain}
    (hg : ∀ a, I.component hf a = if a = 0 then g else 0) (w : ν.StateChain) :
    f (I.source.extend w) = I.target.extend (g w) := by
  refine I.target.eq_of_coefficient (I.isSupported_apply hf (I.source.isSupported_extend w))
    (I.target.isSupported_extend _) fun a => ?_
  rw [← I.component_apply hf, hg, ← one_smul L.marking'.Ring (I.target.extend (g w)),
    ← I.target.outerMonomial_zero, I.target.coefficient_outerMonomial_smul_extend]
  by_cases ha : a = 0
  · rw [if_pos ha, if_pos ha.symm]
  · rw [if_neg ha, if_neg (Ne.symm ha)]
    rfl

open scoped Classical in
lemma isStateMorphism_ite {g : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain}
    (hg : ν.IsStateMorphism ν' n p 0 g) (a : I.target.OuterMark →₀ ℕ) :
    ν.IsStateMorphism ν' n p (0 - 2 * (a.degree : ℤ)) (if a = 0 then g else 0) := by
  by_cases ha : a = 0
  · subst ha
    simpa using hg
  · rw [if_neg ha]
    have hz : ∀ {p k l}, ν.IsStateMap ν' n p k l 0 := fun p₀ i j v _ s S c d h => by simp at h
    exact ⟨hz, by simp, 0, hz, LinearMap.ext fun v => by simp⟩

open scoped Classical in
/-- If maps both ways extend maps of the inside whose composite is the identity up to a null map,
their composite is the identity up to a null map. -/
lemma isNullHomotopic_comp_sub_id {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {f' : L.marking'.Chain →ₗ[ℚ] L.marking.Chain} (hf : L.IsOutsideLinear p 0 f)
    (hf' : L.symm.IsOutsideLinear p 0 f')
    {g : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain}
    {g' : ν'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν.StateChain}
    (hg : ∀ a, I.component hf a = if a = 0 then g else 0)
    (hg' : ∀ a, I.symm.component hf' a = if a = 0 then g' else 0)
    (hn : ν.IsStateNull ν n 0 0 (g' ∘ₗ g - LinearMap.id)) :
    L.source.IsNullHomotopic n 0 0 (f' ∘ₗ f - LinearMap.id) := by
  have hc : L.source.IsOutsideLinear (p + p) (0 + 0) (f' ∘ₗ f) :=
    DiagramMatching.IsOutsideLinear.comp (L := L) (L' := L.symm) rfl hf' hf
  rw [CharTwo.add_self_eq_zero p, add_zero] at hc
  have hid : L.source.IsOutsideLinear 0 0 ((-1 : ℚ) • LinearMap.id) :=
    (DiagramMatching.isOutsideLinear_source_id (L := L)).smul (-1)
  have hsum := hc.add hid
  have e : (f' ∘ₗ f : L.marking.Chain →ₗ[ℚ] L.marking.Chain) + (-1 : ℚ) • LinearMap.id =
      f' ∘ₗ f - LinearMap.id := by module
  refine Eq.mp (congrArg (L.source.IsNullHomotopic n 0 0) e)
    (I.self.isNullHomotopic_of_component hsum fun (a : I.source.OuterMark →₀ ℕ) => ?_)
  have key : I.self.component hsum a = if a = 0 then g' ∘ₗ g - LinearMap.id else 0 := by
    refine LinearMap.ext fun w => ?_
    show I.source.coefficient a (f' (f (I.source.extend w)) + (-1 : ℚ) • I.source.extend w) = _
    rw [I.apply_extend hf hg w, show f' (I.target.extend (g w)) = I.source.extend (g' (g w)) from
      I.symm.apply_extend hf' hg' (g w), map_add, map_rat_smul (I.source.coefficient a) (-1)
          (I.source.extend w),
      ← one_smul L.marking.Ring (I.source.extend (g' (g w))),
      ← one_smul L.marking.Ring (I.source.extend w), ← I.source.outerMonomial_zero,
      I.source.coefficient_outerMonomial_smul_extend,
      I.source.coefficient_outerMonomial_smul_extend]
    by_cases ha : (0 : I.source.OuterMark →₀ ℕ) = a
    · subst ha
      simp [sub_eq_add_neg]
    · rw [if_neg ha, if_neg ha]
      simp [show a ≠ 0 from Ne.symm ha]
  refine (congrArg (ν.IsStateNull ν n 0 (0 - 2 * (a.degree : ℤ))) key).mpr ?_
  by_cases ha : a = 0
  · subst ha
    simpa using hn
  · rw [if_neg ha]
    have hz : ∀ {p k l}, ν.IsStateMap ν n p k l 0 := fun p₀ i j v _ s S c d h => by simp at h
    exact ⟨0, 0, hz, by simp, hz, LinearMap.ext fun v => by simp⟩

include I in
/-- An isomorphism of the insides, up to a shift of parity, gives a homotopy equivalence. -/
theorem exists_isHomotopyEquivalence_of_iso [IsEmpty ν.MarklessCircle] [IsEmpty ν'.MarklessCircle]
    {ε : Fin b → Bool} (hε : T.isInward = ε) (hε' : T'.isInward = ε)
    (i : ν.tangleComplex n hε ≅
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p 0).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (ν'.tangleComplex n hε')) :
    ∃ f, L.IsHomotopyEquivalence n p f := by
  classical
  obtain ⟨g, g', hg, hg', hn, hn'⟩ := Marking.exists_stateInverse hε hε' i
  obtain ⟨f, hf, hfc⟩ := I.exists_isChainMap_component_eq (q := (0 : ℤ))
    (fun a => if a = 0 then g else 0) (I.isStateMorphism_ite hg)
  obtain ⟨f', hf', hfc'⟩ := I.symm.exists_isChainMap_component_eq (q := (0 : ℤ))
    (fun a => if a = 0 then g' else 0) (I.symm.isStateMorphism_ite hg')
  exact ⟨f, hf, f', hf', I.isNullHomotopic_comp_sub_id hf.1 hf'.1 hfc hfc' hn,
    I.symm.isNullHomotopic_comp_sub_id hf'.1 hf.1 hfc' hfc hn'⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
