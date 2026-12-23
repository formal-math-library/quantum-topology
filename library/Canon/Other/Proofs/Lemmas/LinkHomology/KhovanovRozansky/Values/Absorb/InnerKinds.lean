import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Widening
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.InnerMorse

/-!
# Maps over a small disc go on to a larger one with their kind

Let a small inside widen to that of a larger disc. An equivalence over the small disc goes on to
a pure equivalence over the larger, and a map of a Morse event that is not null to a pure map
that is not null. Both induce the same maps in homology.

## Main results

* `InnerTangle.Widening.exists_isPure_equivalence_of_generator`;
* `InnerTangle.Widening.exists_not_isNullHomotopic_of_morse`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.InnerTangle.Widening

open DiagramMatching

variable {D D' : LinkDiagram} {b b₀ n : ℕ} {T T' : VirtualTangleDiagram b}
  {U U' : VirtualTangleDiagram b₀} {μ : Marking T} {μ' : Marking T'}
  {L₁ L₀ : DiagramMatching D D'} {I₁ : InnerTangle L₁ (Marking.minimal U) (Marking.minimal U')}
  {I : InnerTangle L₀ μ μ'} (H : Widening I₁ I)
  {p : ZMod 2} {q : ℤ} {f : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain} {φ : GradedMap n D D'}

include H

/-- Where the identities of the marked tangles over the larger disc are not null, neither are
those of the filled markings there. -/
theorem not_isStateNull_id_filled :
    (¬ μ.IsStateNull μ n 0 0 LinearMap.id → ¬ H.filled.IsStateNull H.filled n 0 0 LinearMap.id) ∧
      (¬ μ'.IsStateNull μ' n 0 0 LinearMap.id →
        ¬ H.filled'.IsStateNull H.filled' n 0 0 LinearMap.id) := by
  obtain ⟨a, c, -, -, hac, hca, -, -⟩ := H.exists_isCarriage n
  have key : ∀ {E E' : LinkDiagram} {M M₀ : DiagramMatching E E'} {T T' : VirtualTangleDiagram b}
      {ν μ : Marking T} {ν' μ' : Marking T'} (K : InnerTangle M ν ν') (I : InnerTangle M₀ μ μ')
      {a : LinkMarking.Carrier M₀.marking M.marking}
      {c : LinkMarking.Carrier M₀.marking' M.marking'}, IsCarriage n a c →
      ν.IsStateNull ν n 0 0 LinearMap.id → μ.IsStateNull μ n 0 0 LinearMap.id :=
    fun {_ _ M M₀ _ _ ν _ _ _} K I {a _} h hν => by
      have hlin := isOutsideLinear_source_id (L := M)
      have e : K.self.component hlin 0 = LinearMap.id := LinearMap.ext fun w =>
        (K.self.component_apply hlin 0 w).trans (K.source.coefficient_zero_extend w)
      have h₁ : M.source.IsNullHomotopic n 0 0 LinearMap.id :=
        (IsPure.isNullHomotopic_iff K.self hlin (TangleEmbedding.isPure_id _)).2 (e ▸ hν)
      have h₂ : M₀.source.IsNullHomotopic n 0 0 LinearMap.id := Eq.mp
        (congrArg (M₀.source.IsNullHomotopic n 0 0)
          (show a.carry a LinearMap.id = LinearMap.id from LinearMap.ext a.proj_incl))
        (h.isNullHomotopic_source h₁)
      by_contra hμ
      exact I.not_isNullHomotopic_source_id hμ h₂
  exact ⟨fun hμ h => hμ (key H.keptTangle I hac h),
    fun hμ h => hμ (key H.keptTangle.symm I.symm hca h)⟩

/-- **Where the pieces over the small disc have a generator of degree zero, an equivalence there
goes on to a pure one over the larger.** -/
theorem exists_isPure_equivalence_of_generator (hG : HasGenerator n U U' 0)
    (hp : p = (U.numCrossings + U'.numCrossings : ZMod 2))
    (hD : resolutionParity D + p = resolutionParity D') (hf : L₁.IsHomotopyEquivalence n p f)
    (hφ : L₁.Induces n 0 f φ) :
    ∃ F, L₀.IsHomotopyEquivalence n p F ∧ I.source.IsPure I.target F ∧ L₀.Induces n 0 F φ := by
  obtain ⟨f', hf', hpure, hind', hnull⟩ := I₁.exists_isPure_induces hG (by simpa using hp)
    (by simp) hD hf.1 hφ
  have he : L₁.IsHomotopyEquivalence n p f' := hf.of_sub_isNullHomotopic hf' (Eq.mp
    (congrArg (L₁.IsNullHomotopic n p 0)
      (LinearMap.ext fun v => show (-1 : ℚ) • (f v - f' v) = f' v - f v by module))
    (hnull.smul (-1)))
  obtain ⟨F, hF, hFp, hFi⟩ := H.exists_isPure_equivalence he hpure hD
  exact ⟨F, hF, hFp, hFi φ hind'⟩

/-- **A map of a Morse event that is not null goes on to a pure one over the larger disc that is
not null**, where neither identity over that disc is null and, at a saddle, all strands reach the
rim and the scalars are not null. -/
theorem exists_not_isNullHomotopic_of_morse [IsEmpty (Fin U.numCrossings)]
    [IsEmpty (Fin U'.numCrossings)] (hn : 0 < n) {d : ℤ}
    (hin : U'.isInward = U.isInward)
    (hkind : (d = 1 ∧ IsEmpty (Fin b₀) ∧
          (U.numFreeCircles = 0 ∧ U'.numFreeCircles = 1 ∨
            U.numFreeCircles = 1 ∧ U'.numFreeCircles = 0)) ∨
        d = -1 ∧ U.numFreeCircles = 0 ∧ U'.numFreeCircles = 0 ∧
          ∃ i, U'.stateOtherEnd ∅ i ≠ U.stateOtherEnd ∅ i ∧
            ∀ x, x = i ∨ x = U.stateOtherEnd ∅ i ∨ x = U'.stateOtherEnd ∅ i ∨
              x = U.stateOtherEnd ∅ (U'.stateOtherEnd ∅ i))
    (hid : ¬ μ.IsStateNull μ n 0 0 LinearMap.id) (hid' : ¬ μ'.IsStateNull μ' n 0 0 LinearMap.id)
    (hsaddle : d = -1 → IsEmpty (Fin T.numFreeCircles) ∧
      (∀ z, ∃ o, generatedSetoid T.edge T.opposite z (Sum.inr o)) ∧ HasNonNullScalars n T)
    (hG : HasGenerator n U U' d) (hD : resolutionParity D + 1 = resolutionParity D')
    (hf : L₁.IsChainMap n 1 ((1 - n) * d) f) (hfne : ¬ L₁.IsNullHomotopic n 1 ((1 - n) * d) f)
    (hφ : L₁.Induces n ((1 - n) * d) f φ) :
    ∃ F, L₀.IsChainMap n 1 ((1 - n) * d) F ∧ ¬ L₀.IsNullHomotopic n 1 ((1 - n) * d) F ∧
      I.source.IsPure I.target F ∧ L₀.Induces n ((1 - n) * d) F φ := by
  have hzero : ∀ {m : ℕ} (V : VirtualTangleDiagram m) [IsEmpty (Fin V.numCrossings)],
      V.numCrossings = 0 := fun V _ => Nat.eq_zero_of_not_pos fun h =>
    isEmptyElim (⟨0, h⟩ : Fin V.numCrossings)
  have hp : (1 : ZMod 2) = (d : ZMod 2) + U.numCrossings + U'.numCrossings := by
    rw [hzero U, hzero U']
    rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  obtain ⟨f', hf', hpure, hind', hnull⟩ := I₁.exists_isPure_induces hG hp rfl hD hf hφ
  obtain ⟨g, hg, hgw, hgnull, hgind, hgp⟩ := H.exists_up hf' hD
  obtain ⟨hgs, hgW, -⟩ := hgp hpure
  have hne' : ¬ H.fine.IsNullHomotopic n 1 ((1 - n) * d) g := fun h => hfne (Eq.mp
    (congrArg (L₁.IsNullHomotopic n 1 _) (LinearMap.ext fun v => sub_add_cancel (f v) (f' v)))
    (hnull.add (hgnull.1 h)))
  obtain ⟨F, hF, hFp, hFne, hFi⟩ := H.exists_down hgw hgW hD
  refine ⟨F, hF, mt hFne.1 ?_, hFp, (hFi φ).2 ((hgind φ).2 hind')⟩
  have hidν := H.not_isStateNull_id_filled.1 hid
  have hidν' := H.not_isStateNull_id_filled.2 hid'
  have hτ := H.wider_le.2.1
  have hα := H.wider_le.2.2
  rcases hkind with ⟨rfl, _, ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩⟩ | ⟨rfl, h₀, h₁, i, hne, hcover⟩
  · rw [mul_one] at hg hne' ⊢
    exact InnerTangle.not_isNullHomotopic_restrict_of_birth H.smallTangle hn h₀ h₁
      hτ hα H.wideTangle hidν hg hgs hne'
  · rw [mul_one] at hg hne' ⊢
    exact InnerTangle.not_isNullHomotopic_restrict_of_death H.smallTangle hn h₁ h₀
      hτ hα H.wideTangle hidν' hg hgs hne'
  · obtain ⟨_, hrim, hT⟩ := hsaddle rfl
    rw [show (1 - (n : ℤ)) * -1 = (n : ℤ) - 1 by ring] at hg hne' ⊢
    exact InnerTangle.not_isNullHomotopic_restrict_of_saddle H.smallTangle hn hin h₀
      h₁ hne hcover hτ hα H.wideTangle hrim hT
      (fun _ => H.mark_mem _) hg hne'

end Canon.LinkHomology.KhovanovRozansky.InnerTangle.Widening

end
