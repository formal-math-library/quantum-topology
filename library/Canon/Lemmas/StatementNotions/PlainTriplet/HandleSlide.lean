/-
Plain Hopf pairings do not give an invariant of trisection diagrams.
-/
import Canon.FurtherTheory.TwoSidedIntegral
import Canon.Lemmas.StatementNotions.PlainTriplet.Crossings
import Canon.Lemmas.StatementNotions.PlainTriplet.Klein

/-!
# Plain Hopf pairings and handle slides

Three semisimple Hopf algebras with Hopf pairings in the sense of `HopfAlgebra.IsHopfPairing`, both
comultiplications in the same order, that satisfy the identity of a triplet with the first legs of
the first two algebras paired, do not give an invariant of trisection diagrams: a handle slide
between two diagrams of genus two changes the state sum.

## Main results

* `StatementNotions.PlainTriplet.exists_not_exists_normalisation`: no normalisation of the
  state sum is invariant under handle slides.
-/

open Coalgebra HopfAlgebra Trisection

noncomputable section

namespace StatementNotions.PlainTriplet

open HandleCalculus.PlainPairings

/-- The state sum before the slide is not that after it. -/
theorem contraction_hexagon_ne_one :
    hexagon.stateSum (pairing translation kleinChar) (evalLast _) (evalFirst _) (delta _)
      (delta _) (average (Equiv.Perm Klein)) ≠ 1 := by
  rw [contraction_hexagon isPerfect_kleinChar translation_injective isInvariant_kleinChar]
  intro h
  have hG : (Fintype.card (Equiv.Perm Klein) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hK : (Fintype.card Klein : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcard : (Finset.univ.filter fun p : Equiv.Perm Klein × Klein =>
      p.1 ^ 2 * translation p.2 = translation p.2 * p.1 ^ 2).card =
        (Finset.univ : Finset (Equiv.Perm Klein × Klein)).card := by
    rw [Finset.card_univ, Fintype.card_prod]
    field_simp at h
    exact_mod_cast h
  have hall := Finset.card_filter_eq_iff.1 hcard
  have hne : ∃ p : Equiv.Perm Klein × Klein,
      p.1 ^ 2 * translation p.2 ≠ translation p.2 * p.1 ^ 2 := by decide
  obtain ⟨p, hp⟩ := hne
  exact hp (hall p (Finset.mem_univ p))

variable (G : Type) [Group G] [Fintype G]

/-- The average is the normalised integral of the group algebra. -/
theorem isTwoSidedIntegral_average :
    FurtherTheory.IsTwoSidedIntegral ℂ (average G) ∧ counit (R := ℂ) (average G) = 1 := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hav : ∀ g : G, MonoidAlgebra.single g 1 * average G = average G ∧
      average G * MonoidAlgebra.single g 1 = average G := fun g => by
    rw [average, mul_smul_comm, smul_mul_assoc]
    refine ⟨congrArg _ ?_, congrArg _ ?_⟩
    · exact (Finset.mul_sum _ _ _).trans
        (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => by simp)
    · exact (Finset.sum_mul _ _ _).trans
        (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => by simp)
  refine ⟨?_, by simp [average, hG]⟩
  constructor <;> intro x <;> induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [add_mul, mul_add, add_smul, hu, hv]
  | single g r =>
    rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) by simp]
    simp only [smul_mul_assoc, mul_smul_comm, hav, map_smul, smul_eq_mul]
    simp

/-- The indicator of the unit is the normalised integral of the functions. -/
theorem isTwoSidedIntegral_delta :
    FurtherTheory.IsTwoSidedIntegral ℂ (delta G) ∧ counit (R := ℂ) (delta G) = 1 := by
  classical
  exact ⟨⟨(Hopf.Dual.isLeftIntegral_toConv_iff _).2 Hopf.isLeftIntegralOn_coeffOne,
    (Hopf.Dual.isRightIntegral_toConv_iff _).2 Hopf.isRightIntegralOn_coeffOne⟩,
    (Hopf.Dual.counit_apply ℂ _ _).trans (delta_one (G := G))⟩

/-- **Plain Hopf pairings give no invariant of trisection diagrams**: for three semisimple Hopf
algebras with Hopf pairings that satisfy the identity of a triplet, first legs of `a` and `b`
paired, and with a state sum that does not vanish at the stabilising datum, no normalisation
makes the state sum invariant under handle slides. -/
theorem exists_not_exists_normalisation :
    ∃ (A B C : Type) (_ : Ring A) (_ : HopfAlgebra ℂ A) (_ : FiniteDimensional ℂ A)
      (_ : Ring B) (_ : HopfAlgebra ℂ B) (_ : FiniteDimensional ℂ B)
      (_ : Ring C) (_ : HopfAlgebra ℂ C) (_ : FiniteDimensional ℂ C)
      (_ : IsSemisimpleRing A) (_ : IsSemisimpleRing B) (_ : IsSemisimpleRing C)
      (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ) (R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ)
      (ΛA : A) (ΛB : B) (ΛC : C),
      (IsHopfPairing P ∧ IsHopfPairing Q ∧ IsHopfPairing R) ∧
      (∀ a b c,
        (∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
          P ((ℛ ℂ a).left i) ((ℛ ℂ b).left j) * Q ((ℛ ℂ b).right j) ((ℛ ℂ c).left l) *
            R ((ℛ ℂ c).right l) ((ℛ ℂ a).right i)) =
        ∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
          P ((ℛ ℂ a).right i) ((ℛ ℂ b).right j) * Q ((ℛ ℂ b).left j) ((ℛ ℂ c).right l) *
            R ((ℛ ℂ c).left l) ((ℛ ℂ a).left i)) ∧
      ((FurtherTheory.IsTwoSidedIntegral ℂ ΛA ∧ counit (R := ℂ) ΛA = 1) ∧
        (FurtherTheory.IsTwoSidedIntegral ℂ ΛB ∧ counit (R := ℂ) ΛB = 1) ∧
        FurtherTheory.IsTwoSidedIntegral ℂ ΛC ∧ counit (R := ℂ) ΛC = 1) ∧
      Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0 ∧
      ¬∃ N : ℕ → (Fin 3 → ℕ) → ℂ, (∀ g k, N g k ≠ 0) ∧
        ∀ (T T' : Diagram) (D : Code T.genus) (D' : Code T'.genus),
          IsHandleSlide T T' → IsCode T D → IsCode T' D' →
            N T.genus T.k * D.stateSum P Q R ΛA ΛB ΛC =
              N T'.genus T'.k * D'.stateSum P Q R ΛA ΛB ΛC := by
  let G := Equiv.Perm Klein
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hC : IsSemisimpleRing (GroupAlg G) := inferInstance
  have hA : IsSemisimpleRing (FunAlg G) := HandleCalculus.isSemisimpleRing_dual ℂ (GroupAlg G)
  refine ⟨FunAlg G, FunAlg G, GroupAlg G, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hA, hA, hC, pairing translation kleinChar, evalLast G, evalFirst G, delta G, delta G,
    average G, ⟨isHopfPairing_pairing isPerfect_kleinChar translation, isHopfPairing_evalLast,
      isHopfPairing_evalFirst⟩, sum_legs_eq translation isInvariant_kleinChar,
    ⟨isTwoSidedIntegral_delta G, isTwoSidedIntegral_delta G, isTwoSidedIntegral_average G⟩, ?_, ?_⟩
  · rw [contraction_stabilising isPerfect_kleinChar translation_injective]
    exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  · rintro ⟨N, hN, h⟩
    exact contraction_hexagon_ne_one ((mul_left_cancel₀ (hN 2 fun _ => 2)
      (h before after hexagon bigon isHandleSlide_after isCode_before isCode_after)).trans
        (contraction_bigon translation))

end StatementNotions.PlainTriplet

end
