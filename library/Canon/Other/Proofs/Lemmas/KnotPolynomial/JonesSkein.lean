import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketRecursion

/-!
# The skein relations of the bracket and the Jones polynomial of diagrams

Switching a crossing exchanges the two smoothings in the bracket recursion. With the writhe this
gives the oriented skein relation of the Jones polynomial on skein triples of diagrams.
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram) (c : Fin D.numCrossings)

/-- A crossing turned by an odd amount: the recursion with the smoothings exchanged. -/
theorem reducedKauffmanBracket_rotate_single {k : Fin D.numCrossings → Fin 4}
    (hc : (k c : ℕ) % 2 = 1) (hk : ∀ d, d ≠ c → (k d : ℕ) % 2 = 0) :
    (D.rotate k).reducedKauffmanBracket = T 1 * (D.smooth c true).reducedKauffmanBracket +
      T (-1) * (D.smooth c false).reducedKauffmanBracket := by
  have hst : ∀ b B', (D.rotate k).stateCircles (D.extendState c b B') =
      (D.smooth c !b).stateCircles B' := by
    intro b B'
    rw [D.stateCircles_smooth c (!b) B']
    refine D.stateCircles_rotate k _ _ fun d => ?_
    by_cases hd : d = c
    · subst hd
      cases b <;> simp [mem_extendState_self, hc, Xor]
    · simp [mem_extendState D c _ B' hd, hk d hd, Xor]
  have key : ∀ b, ∑ B', T ((D.numCrossings : ℤ) - 2 * (D.extendState c b B').card) *
      circleValue ^ ((D.rotate k).stateCircles (D.extendState c b B') - 1) =
      T (if b then -1 else 1) * (D.smooth c !b).reducedKauffmanBracket := by
    intro b
    rw [reducedKauffmanBracket, mul_sum]
    refine Fintype.sum_congr _ _ fun (B' : Finset (Fin (D.numCrossings - 1))) => ?_
    have hn : ((D.numCrossings - 1 : ℕ) : ℤ) = (D.numCrossings : ℤ) - 1 := by
      have := c.pos; omega
    show _ = T _ * (T (((D.numCrossings - 1 : ℕ) : ℤ) - 2 * B'.card) *
      circleValue ^ ((D.smooth c !b).stateCircles B' - 1))
    rw [← mul_assoc, ← T_add, D.card_extendState c b B', hn]
    refine congrArg₂ (fun e m => T e * circleValue ^ (m - 1)) ?_ (hst b B')
    cases b <;> simp <;> ring
  show ∑ B : Finset (Fin D.numCrossings), T ((D.numCrossings : ℤ) - 2 * B.card) *
      circleValue ^ ((D.rotate k).stateCircles B - 1) = _
  rw [D.sum_eq_sum_smooth c, key false, key true]
  simp

/-- The bracket recursion at a switched crossing, with value `1` on a circle. -/
theorem reducedKauffmanBracket_switchCrossing :
    (D.switchCrossing c).reducedKauffmanBracket = T 1 * (D.smooth c true).reducedKauffmanBracket +
      T (-1) * (D.smooth c false).reducedKauffmanBracket :=
  D.reducedKauffmanBracket_rotate_single c (by simp) fun d hd => by simp [hd]

/-- The bracket recursion at a switched crossing. -/
theorem kauffmanBracket_switchCrossing :
    (D.switchCrossing c).kauffmanBracket = T 1 * (D.smooth c true).kauffmanBracket +
      T (-1) * (D.smooth c false).kauffmanBracket := by
  have hne : ∀ b, (D.smooth c b).numCrossings ≠ 0 ∨ (D.smooth c b).numFreeCircles ≠ 0 :=
    D.smooth_numCrossings_ne_zero_or c
  rw [← circleValue_mul_reducedKauffmanBracket (D := D.switchCrossing c)
      (Or.inl (Nat.pos_iff_ne_zero.1 c.pos)),
    ← circleValue_mul_reducedKauffmanBracket (hne true),
    ← circleValue_mul_reducedKauffmanBracket (hne false), reducedKauffmanBracket_switchCrossing]
  ring

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram) (c : Fin D.numCrossings)

/-- Switching a crossing lowers the writhe by twice its sign. -/
theorem writhe_switchCrossing : (D.switchCrossing c).writhe = D.writhe - 2 * D.sign c := by
  show ∑ d : Fin D.numCrossings, (D.switchCrossing c).sign d = _
  have h : ∀ d : Fin D.numCrossings,
      (D.switchCrossing c).sign d = D.sign d - if d = c then 2 * D.sign c else 0 := by
    intro d
    show (if (if d = c then !D.isPositive d else D.isPositive d) then (1 : ℤ) else -1) = _
    by_cases hd : d = c
    · subst hd; cases hp : D.isPositive d <;> simp [sign, hp]
    · simp [sign, hd]
  rw [sum_congr rfl fun d _ => h d, sum_sub_distrib, sum_ite_eq' univ c, if_pos (mem_univ c)]
  rfl

/-- The oriented smoothing of a crossing lowers the writhe by its sign. -/
theorem writhe_smooth : (D.smooth c).writhe = D.writhe - D.sign c := by
  have h : D.writhe = D.sign c + ∑ i : Fin (D.numCrossings - 1), (D.smooth c).sign i := by
    rw [writhe, ← add_sum_erase univ _ (mem_univ c)]
    congr 1
    refine (sum_bij (fun i _ => D.awayEmbedding c i) (fun i _ => ?_) (fun i _ j _ h => ?_)
      (fun d hd => ?_) fun i _ => rfl).symm
    · exact mem_erase.2 ⟨((skipEquiv c).symm i).2, mem_univ _⟩
    · exact (D.awayEmbedding c).injective h
    · exact ⟨skipEquiv c ⟨d, (mem_erase.1 hd).1⟩, mem_univ _,
        by simp [UnorientedDiagram.awayEmbedding]⟩
  show ∑ i : Fin (D.numCrossings - 1), (D.smooth c).sign i = _
  linarith

/-- The skein relation in the variable `a`, where `t = a⁻⁴`. -/
theorem jonesPolynomialA_skein {Dp Dm D₀ : LinkDiagram} (h : IsSkeinTriple Dp Dm D₀) :
    T 4 * Dp.jonesPolynomialA - T (-4) * Dm.jonesPolynomialA =
      (T (-2) - T 2) * D₀.jonesPolynomialA := by
  obtain ⟨c, hc, hm, h0⟩ := h
  have hs : Dp.sign c = 1 := if_pos hc
  have hp : Dp.reducedKauffmanBracket = T 1 * (Dp.toUnorientedDiagram.smooth c
      false).reducedKauffmanBracket +
      T (-1) * (Dp.toUnorientedDiagram.smooth c true).reducedKauffmanBracket :=
    Dp.toUnorientedDiagram.reducedKauffmanBracket_eq_smooth c
  have hsw : (Dp.switchCrossing c).reducedKauffmanBracket =
      T 1 * (Dp.toUnorientedDiagram.smooth c true).reducedKauffmanBracket +
      T (-1) * (Dp.toUnorientedDiagram.smooth c false).reducedKauffmanBracket :=
    Dp.toUnorientedDiagram.reducedKauffmanBracket_rotate_single c (by simp [hc])
      fun d hd => by simp [hd]
  have hz : (Dp.smooth c).reducedKauffmanBracket =
      (Dp.toUnorientedDiagram.smooth c false).reducedKauffmanBracket := by
    show (Dp.toUnorientedDiagram.smooth c (!Dp.isPositive c)).reducedKauffmanBracket = _
    rw [hc]; rfl
  rw [hm.jonesPolynomialA_eq, h0.jonesPolynomialA_eq]
  simp only [jonesPolynomialA, writhe_switchCrossing, writhe_smooth, hs, hp, hsw, hz]
  have e2 : (-3 * (Dp.writhe - 2 * 1)).negOnePow = (-3 * Dp.writhe).negOnePow :=
    Int.negOnePow_eq_iff _ _ |>.2 ⟨3, by ring⟩
  have e1 : ((-3 * (Dp.writhe - 1)).negOnePow : ℤˣ) = -(-3 * Dp.writhe).negOnePow := by
    rw [show -3 * (Dp.writhe - 1) = -3 * Dp.writhe + 3 by ring, Int.negOnePow_add,
      show Int.negOnePow 3 = -1 from Int.negOnePow_odd 3 ⟨1, by norm_num⟩]
    simp
  rw [e1, e2, Units.val_neg, map_neg, show -3 * (Dp.writhe - 2 * 1) = -3 * Dp.writhe + 6 by ring,
    show -3 * (Dp.writhe - 1) = -3 * Dp.writhe + 3 by ring, T_add, T_add]
  have t : ∀ m n : ℤ, (T m * T n : ℤ[T;T⁻¹]) = T (m + n) := fun m n => (T_add m n).symm
  have h5 : (T (-4) * (T 6 * T 1) : ℤ[T;T⁻¹]) = T 3 := by rw [t, t]; norm_num
  have h6 : (T (-4) * (T 6 * T (-1)) : ℤ[T;T⁻¹]) = T 1 := by rw [t, t]; norm_num
  have h7 : (T (-2) * T 3 : ℤ[T;T⁻¹]) = T 1 := by rw [t]; norm_num
  have h8 : (T 2 * T 3 : ℤ[T;T⁻¹]) = T 5 := by rw [t]; norm_num
  have h9 : (T 4 * T 1 : ℤ[T;T⁻¹]) = T 5 := by rw [t]; norm_num
  have h10 : (T 4 * T (-1) : ℤ[T;T⁻¹]) = T 3 := by rw [t]; norm_num
  set σ : ℤ[T;T⁻¹] := C (((-3 * Dp.writhe).negOnePow : ℤˣ) : ℤ) * T (-3 * Dp.writhe)
  set x := (Dp.toUnorientedDiagram.smooth c false).reducedKauffmanBracket
  set y := (Dp.toUnorientedDiagram.smooth c true).reducedKauffmanBracket
  calc T 4 * (σ * (T 1 * x + T (-1) * y)) -
        T (-4) * (C (((-3 * Dp.writhe).negOnePow : ℤˣ) : ℤ) * (T (-3 * Dp.writhe) * T 6) *
          (T 1 * y + T (-1) * x))
      = σ * ((T 4 * T 1) * x + (T 4 * T (-1)) * y -
          ((T (-4) * (T 6 * T 1)) * y + (T (-4) * (T 6 * T (-1))) * x)) := by
        simp only [σ]; ring
    _ = σ * (T 5 * x - T 1 * x) := by rw [h5, h6, h9, h10]; ring
    _ = _ := by
        rw [← h7, ← h8]; simp only [σ]; ring

/-- The skein relation `t⁻¹ V₊ - t V₋ = (t^(1/2) - t^(-1/2)) V₀` of diagrams. -/
theorem jonesPolynomial_skein {Dp Dm D₀ : LinkDiagram} (h : IsSkeinTriple Dp Dm D₀) :
    T (-2) * Dp.jonesPolynomial - T 2 * Dm.jonesPolynomial =
      (T 1 - T (-1)) * D₀.jonesPolynomial := by
  apply jonesToBracketVariable_injective
  simp only [map_sub, map_mul, jonesToBracketVariable_T, jonesToBracketVariable_jonesPolynomial]
  simpa using jonesPolynomialA_skein h

end LinkDiagram

end Canon
