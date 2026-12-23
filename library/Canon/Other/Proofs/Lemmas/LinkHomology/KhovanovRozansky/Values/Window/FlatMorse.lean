import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.CircleInverse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.SaddleInside

/-!
# Saddles, births and deaths in small discs are of the flat kind over a larger disc

A chain map over a small disc that is not null, between two crossingless pieces that differ as the
two sides of a saddle, or by the circle of a birth or a death, gives over a larger disc with one
arc and circles a pure map that induces the same and is of the flat kind: a saddle of either side,
a birth on the side without deaths and a death on that without births.

## Main results

* `InnerTangle.exists_isFlatClass_of_saddle`, `InnerTangle.exists_isFlatClass_of_birth`,
  `InnerTangle.exists_isFlatClass_of_death`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open Marking TotalClasses

variable {b₀ : ℕ} {U U' : VirtualTangleDiagram b₀} [IsEmpty (Fin U.numCrossings)]
  [IsEmpty (Fin U'.numCrossings)] {n : ℕ}

namespace InnerTangle

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] {ν : Marking T} {ν' : Marking T'}
  {L L₁ L₀ : DiagramMatching D D'} {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}
  {I₀ : InnerTangle L (minimal U) (minimal U')}
  {J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν'} {K : InnerTangle L₁ ν ν'}
  {I : InnerTangle L₀ (minimal T) (minimal T')} {a : LinkMarking.Carrier L₀.marking L₁.marking}
  {c : LinkMarking.Carrier L₀.marking' L₁.marking'}
  (ht : IsTransport n I₀ J K I a c) (hn : 1 ≤ n) (hone : numArcs T.isInward = 1)
  (hin : T'.isInward = T.isInward) (hD : resolutionParity D + 1 = resolutionParity D')
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {φ : GradedMap n D D'}

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
/-- Multiplication by `π₀` of two marks is the identity. -/
private lemma scale_arcPolynomial_zero {E : LinkDiagram} (μ : LinkMarking E) (x : μ.InternalMark) :
    LinkMarking.scale μ (algebraMap ℚ μ.Ring 1 * arcPolynomial 0 (X x) (X x)) = LinearMap.id := by
  rw [show algebraMap ℚ μ.Ring 1 * arcPolynomial 0 (X x) (X x) = 1 by simp [arcPolynomial]]
  exact LinearMap.ext fun v => one_smul μ.Ring v

include ht hn hone hin hD in
/-- **A saddle in a small disc is of the flat kind of either side.** -/
theorem exists_isFlatClass_of_saddle (side : Bool) (h0 : U.numFreeCircles = 0)
    (h0' : U'.numFreeCircles = 0) (hinU : U'.isInward = U.isInward) {i : Fin b₀}
    (hne : U'.stateOtherEnd ∅ i ≠ U.stateOtherEnd ∅ i)
    (hcover : ∀ x, x = i ∨ x = U.stateOtherEnd ∅ i ∨ x = U'.stateOtherEnd ∅ i ∨
      x = U.stateOtherEnd ∅ (U'.stateOtherEnd ∅ i))
    (hf : L.IsChainMap n 1 ((n : ℤ) - 1) f) (hfne : ¬ L.IsNullHomotopic n 1 ((n : ℤ) - 1) f)
    (hφ : L.Induces n ((n : ℤ) - 1) f φ) :
    ∃ F, ∃ hF : L₀.IsChainMap n 1 ((n : ℤ) - 1) F, I.source.IsPure I.target F ∧
      L₀.Induces n ((n : ℤ) - 1) F φ ∧ IsFlatClass hn side ((n : ℤ) - 1) (I.totalClass hF) := by
  have : IsEmpty (minimal U).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal U').MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  obtain ⟨hG, hG'⟩ := hasGenerator_of_exchange (n := n) hn hinU hne hcover
  rw [h0, h0'] at hG hG'
  have hc : ∀ {V : VirtualTangleDiagram b₀} [IsEmpty (Fin V.numCrossings)], V.numCrossings = 0 :=
    fun {V} _ => (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  have hpar : (1 : ZMod 2) = ((((0 : ℕ) : ℤ) + (0 : ℕ) - 1 : ℤ) : ZMod 2) + U.numCrossings +
      U'.numCrossings := by simp [hc]
  have hpar' : (1 : ZMod 2) = ((((0 : ℕ) : ℤ) + (0 : ℕ) - 1 : ℤ) : ZMod 2) + U'.numCrossings +
      U.numCrossings := by simp [hc]
  have hdeg : (n : ℤ) - 1 = (1 - n) * (((0 : ℕ) : ℤ) + (0 : ℕ) - 1) := by push_cast; ring
  obtain ⟨f', hf', hpure, hφ', hnull⟩ := I₀.exists_isPure_induces hG hpar hdeg hD hf hφ
  have hfne' : ¬ L.IsNullHomotopic n 1 ((n : ℤ) - 1) f' := fun hh => hfne (by
    simpa using hnull.add hh)
  obtain ⟨g₀, hg₀, hgne₀⟩ := I₀.symm.exists_isChainMap_not_isNullHomotopic hG'
  rw [← hpar', ← hdeg] at hg₀ hgne₀
  obtain ⟨g, hg, hgpure, hgnull⟩ :=
    I₀.symm.exists_isPure_sub_isNullHomotopic hG' hpar' hdeg hg₀
  have hgne : ¬ L.symm.IsNullHomotopic n 1 ((n : ℤ) - 1) g := fun hh => hgne₀ (by
    simpa using hgnull.add hh)
  obtain ⟨o, j, j', hP, hP', hz⟩ := I₀.exists_hasPair_of_exchange h0 h0' hinU hne hcover
  obtain ⟨r, hr, hgf⟩ := hP.exists_comp_eq_scale hP'
    (fun k => by rw [Equiv.swap_apply_self]; exact hz k) hn hf' hfne' hg hgne
  obtain ⟨r', hr', hfg⟩ := hP'.exists_comp_eq_scale (L := L.symm) hP
    (fun k => (PEquiv.mem_iff_mem _).2 (hz (Equiv.swap 1 3 k))) hn hg hgne hf' hfne'
  have hk : ((n : ℤ) - 1) + ((n : ℤ) - 1) = 2 * ((n - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hn]; ring
  obtain ⟨F, hF, hFp, hFi, hh, hto, hfrom, hback⟩ := exists_transported I₀ J K I ht hD hf' hpure hφ'
  obtain ⟨G, hG₁, hGF, hFG⟩ := hback hg hgpure (by decide) hk
  obtain ⟨x₁, hx₁⟩ := ht.boundary_source (o 3)
  obtain ⟨x₂, hx₂⟩ := ht.boundary_source (o 1)
  obtain ⟨m₁, m₂, e⟩ := hGF (r := r) (x₁ := x₁) (x₂ := x₂) (by
    rw [two_mul, Algebra.smul_def, ← hx₁, ← hx₂] at hgf
    exact hgf)
  obtain ⟨y₁, hy₁⟩ := ht.boundary_target (o (Equiv.swap 1 3 3))
  obtain ⟨y₂, hy₂⟩ := ht.boundary_target (o (Equiv.swap 1 3 1))
  obtain ⟨m₁', m₂', e'⟩ := hFG (r := r') (x₁ := y₁) (x₂ := y₂) (by
    rw [two_mul, Algebra.smul_def, ← hy₁, ← hy₂] at hfg
    exact hfg)
  have := isEmpty_internalMark_minimal h0
  have := isEmpty_internalMark_minimal h0'
  refine ⟨F, hF, hFp, hFi, ?_⟩
  have key := isFlatClass_of_reversible (hn := hn) (side := side) hone hin (j := 1) le_rfl
    (h := I.totalClass hF) (g := G) (by simpa using hh) (by simpa using hG₁)
    (a := r * (((n - 1 : ℕ) : ℚ) + 1)) (a' := r' * (((n - 1 : ℕ) : ℚ) + 1))
    (mul_ne_zero hr (by positivity)) (mul_ne_zero hr' (by positivity))
    (P := (minimal T).pairPolynomial r (n - 1) m₁ m₂)
    (P' := (minimal T').pairPolynomial r' (n - 1) m₁' m₂')
    (by rw [diagonal_pairPolynomial, mul_one]) (by rw [diagonal_pairPolynomial, mul_one]) e e'
    (by cases side
        · exact hfrom inferInstance
        · exact hto inferInstance)
  simpa using key

include ht hn hone hin hD in
/-- **A birth in a small disc is of the flat kind of the side without deaths.** -/
theorem exists_isFlatClass_of_birth [IsEmpty (Fin b₀)] (h0 : U.numFreeCircles = 0)
    (h1 : U'.numFreeCircles = 1) (hk : T'.numFreeCircles = T.numFreeCircles + 1)
    (hf : L.IsChainMap n 1 (1 - (n : ℤ)) f) (hfne : ¬ L.IsNullHomotopic n 1 (1 - (n : ℤ)) f)
    (hφ : L.Induces n (1 - (n : ℤ)) f φ) :
    ∃ F, ∃ hF : L₀.IsChainMap n 1 (1 - (n : ℤ)) F, I.source.IsPure I.target F ∧
      L₀.Induces n (1 - (n : ℤ)) F φ ∧ IsFlatClass hn true (1 - n) (I.totalClass hF) := by
  have : IsEmpty (minimal U).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal U').MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have hG := hasGenerator_of_partner_eq (D := U) (D' := U') (n := n) hn (funext isEmptyElim)
    (funext isEmptyElim)
  rw [h0, h1] at hG
  have hc : ∀ {V : VirtualTangleDiagram b₀} [IsEmpty (Fin V.numCrossings)], V.numCrossings = 0 :=
    fun {V} _ => (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  obtain ⟨f', hf', hpure, hφ', hnull⟩ :=
    I₀.exists_isPure_induces hG (by simp [hc]) (by simp) hD hf hφ
  have hfne' : ¬ L.IsNullHomotopic n 1 (1 - (n : ℤ)) f' := fun hh => hfne (by
    simpa using hnull.add hh)
  obtain ⟨g, hg, hgpure, hgf⟩ := I₀.exists_leftInverse_of_birth hn h0 h1 hf' hpure hfne'
  obtain ⟨F, hF, hFp, hFi, hh, hto, -, hback⟩ := exists_transported I₀ J K I ht hD hf' hpure hφ'
  obtain ⟨G, -, hGF, -⟩ := hback hg hgpure (by decide) (k := 0) (by push_cast; ring)
  obtain ⟨j⟩ : Nonempty (Fin b) := ⟨(inwardEnd T.isInward ⟨0, by omega⟩).1⟩
  obtain ⟨m₁, m₂, e⟩ := hGF (r := 1) (x₁ := .inr j) (x₂ := .inr j) (by
    rw [show (1 - (n : ℤ)) + (n - 1) = 0 by ring]
    exact (scale_arcPolynomial_zero L.marking _).symm ▸ hgf)
  refine ⟨F, hF, hFp, hFi, isFlatClass_of_birth hone hin hk hh
    (hto (isEmpty_internalMark_minimal h0)) (g := G) (e.trans ?_)⟩
  rw [show (minimal T).pairPolynomial 1 0 m₁ m₂ = 1 by simp [pairPolynomial, arcPolynomial],
    map_one]
  rfl

include ht hn hone hin hD in
/-- **A death in a small disc is of the flat kind of the side without births.** -/
theorem exists_isFlatClass_of_death [IsEmpty (Fin b₀)] (h1 : U.numFreeCircles = 1)
    (h0 : U'.numFreeCircles = 0) (hk : T.numFreeCircles = T'.numFreeCircles + 1)
    (hf : L.IsChainMap n 1 (1 - (n : ℤ)) f) (hfne : ¬ L.IsNullHomotopic n 1 (1 - (n : ℤ)) f)
    (hφ : L.Induces n (1 - (n : ℤ)) f φ) :
    ∃ F, ∃ hF : L₀.IsChainMap n 1 (1 - (n : ℤ)) F, I.source.IsPure I.target F ∧
      L₀.Induces n (1 - (n : ℤ)) F φ ∧ IsFlatClass hn false (1 - n) (I.totalClass hF) := by
  have : IsEmpty (minimal U).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal U').MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have hG := hasGenerator_of_partner_eq (D := U) (D' := U') (n := n) hn (funext isEmptyElim)
    (funext isEmptyElim)
  rw [h0, h1] at hG
  have hc : ∀ {V : VirtualTangleDiagram b₀} [IsEmpty (Fin V.numCrossings)], V.numCrossings = 0 :=
    fun {V} _ => (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  obtain ⟨f', hf', hpure, hφ', hnull⟩ :=
    I₀.exists_isPure_induces hG (by simp [hc]) (by simp) hD hf hφ
  have hfne' : ¬ L.IsNullHomotopic n 1 (1 - (n : ℤ)) f' := fun hh => hfne (by
    simpa using hnull.add hh)
  obtain ⟨g, hg, hgpure, hfg⟩ := I₀.exists_rightInverse_of_death hn h1 h0 hf' hpure hfne'
  obtain ⟨F, hF, hFp, hFi, hh, -, hfrom, hback⟩ := exists_transported I₀ J K I ht hD hf' hpure hφ'
  obtain ⟨G, -, -, hFG⟩ := hback hg hgpure (by decide) (k := 0) (by push_cast; ring)
  obtain ⟨j⟩ : Nonempty (Fin b) := ⟨(inwardEnd T.isInward ⟨0, by omega⟩).1⟩
  obtain ⟨m₁, m₂, e⟩ := hFG (r := 1) (x₁ := .inr j) (x₂ := .inr j) (by
    rw [show (n : ℤ) - 1 + (1 - n) = 0 by ring]
    exact (scale_arcPolynomial_zero L.marking' _).symm ▸ hfg)
  refine ⟨F, hF, hFp, hFi, isFlatClass_of_death hone hin hk hh
    (hfrom (isEmpty_internalMark_minimal h0)) (g := G) (e.trans ?_)⟩
  rw [show (minimal T').pairPolynomial 1 0 m₁ m₂ = 1 by simp [pairPolynomial, arcPolynomial],
    map_one]
  rfl

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
