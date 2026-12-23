/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.TuraevViro.ColourSum
import Canon.Lemmas.TuraevViro.LevelThreeFactor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.SubdividedCells
import Canon.TuraevViro.PseudoManifold

/-!
# The sum over the even colours of the edges and the Turaev–Viro state sum

`Canon.RobertsDouble.sumZero` sums the weights of all colourings of the edges of glued tetrahedra
by even colours. It is the sum in the `SO(3)` state sum of a triangulation, and at an odd level the
state sum `TuraevViro.GluedTetrahedra.IsStateSum` over all colours is a multiple of it, the factor
being the number of admissible colourings of level three over the factors of the inner vertices.

## Main statements

* `Published3.Links.EvenColourSum.turaevViroSO3_eq_sumZero`
* `Published3.Links.EvenColourSum.isStateSum_iff`
-/

noncomputable section

open Canon Canon.RobertsDouble TuraevViro

namespace Published3.Links.EvenColourSum

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {r : ℕ}

/-- The colour of an edge, read through the bijection of the edges. -/
theorem colour_symm (f : T.Edge → Colour r) (t : T.Tet) (a b : Fin 4) (h : a ≠ b) :
    ((f ∘ T.otherEdgeEquiv.symm) (T.toOtherGluing.edge t a b h)).1 =
      T.colour (T.evenColours f) t a b h :=
  congrArg (fun e => (f e).1) ((Equiv.symm_apply_eq _).2 (T.otherEdgeEquiv_edge t a b h).symm)

/-- The weight of a face in the two gluings. -/
theorem faceInv_eq (q : ℂˣ) (f : T.Edge → Colour r) (x : T.Tet × Fin 4) :
    faceInv T.toOtherGluing r q (f ∘ T.otherEdgeEquiv.symm) (T.toOtherGluing.face x) =
      triangleInv r q (T.sideColours (T.evenColours f) x).1
        (T.sideColours (T.evenColours f) x).2.1 (T.sideColours (T.evenColours f) x).2.2 := by
  rw [triangleInv_rotate, ← triangleInv_swap]
  show triangleInv r q _ _ _ = _
  refine congr (congr (congrArg _ ?_) ?_) ?_
  · exact colour_symm T f x.1 _ _ _
  · exact colour_symm T f x.1 _ _ _
  · exact colour_symm T f x.1 _ _ _

open Classical in
/-- The state sum over all even colours, on the edges of the triangulation. -/
theorem sumZero_eq (q : ℂˣ) :
    sumZero T.toOtherGluing r q =
      ∑ f : T.Edge → Colour r,
        (∏ e, colorWeight q (f e).1) *
          (∏ t : T.Tet, tetrahedronTerm r q
            (T.colour (T.evenColours f) t 0 1 (by decide))
            (T.colour (T.evenColours f) t 0 2 (by decide))
            (T.colour (T.evenColours f) t 1 2 (by decide))
            (T.colour (T.evenColours f) t 2 3 (by decide))
            (T.colour (T.evenColours f) t 1 3 (by decide))
            (T.colour (T.evenColours f) t 0 3 (by decide))) *
          ∏ φ : T.Face, triangleInv r q
            (T.sideColours (T.evenColours f) (T.side (φ, false))).1
            (T.sideColours (T.evenColours f) (T.side (φ, false))).2.1
            (T.sideColours (T.evenColours f) (T.side (φ, false))).2.2 := by
  refine (Fintype.sum_equiv (T.otherEdgeEquiv.arrowCongr (Equiv.refl (Colour r))) _ _
    fun f => ?_).symm
  change _ = colourProd q (f ∘ T.otherEdgeEquiv.symm) *
    (∏ F, faceInv T.toOtherGluing r q (f ∘ T.otherEdgeEquiv.symm) F) *
      ∏ t : T.Tet, tetrahedronValue q fun a b =>
        (edgeColour T.toOtherGluing (f ∘ T.otherEdgeEquiv.symm) t a b).1
  have hF : ∏ F, faceInv T.toOtherGluing r q (f ∘ T.otherEdgeEquiv.symm) F =
      ∏ φ : T.Face, triangleInv r q
        (T.sideColours (T.evenColours f) (T.side (φ, false))).1
        (T.sideColours (T.evenColours f) (T.side (φ, false))).2.1
        (T.sideColours (T.evenColours f) (T.side (φ, false))).2.2 :=
    (Fintype.prod_equiv T.otherFaceEquiv _ _ fun φ => (faceInv_eq T q f _).symm).symm
  have hE : ∏ e, colorWeight q (f e).1 = colourProd q (f ∘ T.otherEdgeEquiv.symm) :=
    Fintype.prod_equiv T.otherEdgeEquiv _ _ fun e => by simp
  rw [hE, ← hF, mul_assoc, mul_assoc, mul_comm (∏ t : T.Tet, _)]
  congr 1
  by_cases h : ∀ F, faceInv T.toOtherGluing r q (f ∘ T.otherEdgeEquiv.symm) F ≠ 0
  · congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have he : ∀ a b (hab : a ≠ b), T.colour (T.evenColours f) t a b hab =
        (edgeColour T.toOtherGluing (f ∘ T.otherEdgeEquiv.symm) t a b).1 := fun a b hab => by
      rw [edgeColour, dif_neg hab, colour_symm]
    simp only [he]
    exact if_pos ((isAdmissibleSextuple_iff_forall (e := fun a b =>
      (edgeColour T.toOtherGluing (f ∘ T.otherEdgeEquiv.symm) t a b).1) fun a b =>
        congrArg Subtype.val (edgeColour_symm T.toOtherGluing _ t a b)).2
          fun a b d hab had hbd =>
            isAdmissibleTriple_of_faceInv T.toOtherGluing q _ h t hab had hbd)
  · push Not at h
    obtain ⟨F, hF⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ F) hF, zero_mul, zero_mul]

/-- The `SO(3)` state sum is the sum over all even colours, with one factor for each vertex that
is not ideal. -/
theorem turaevViroSO3_eq_sumZero (hr : 2 ≤ r) (A : ℂˣ) :
    T.turaevViroSO3 r A =
      ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
        sumZero T.toOtherGluing r (A ^ 2) := by
  rw [sumZero_eq, T.turaevViroSO3_eq_sum_colour hr A]
  congr 2
  rw [so3TuraevViroEta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg r)]
  simp

/-- The weight of a colouring depends on the square of the Kauffman variable only. -/
theorem kauffmanLinsWeight_congr {A B : ℂˣ} (h : A ^ 2 = B ^ 2) (c : T.Edge → ℕ) :
    T.kauffmanLinsWeight A c = T.kauffmanLinsWeight B c := by
  simp only [GluedTetrahedra.kauffmanLinsWeight, theta, tet, h]

/-- A primitive root of unity of odd order `r` is the square of one of order `2r`. -/
theorem exists_isPrimitiveRoot_sq (hr : Odd r) {q : ℂˣ} (hq : IsPrimitiveRoot q r) :
    ∃ A : ℂˣ, A ^ 2 = q ∧ IsPrimitiveRoot A (2 * r) := by
  obtain ⟨s, hs⟩ := id hr
  have h1 : IsPrimitiveRoot (q ^ (s + 1)) r := hq.pow_of_coprime _
    (Nat.isCoprime_iff_coprime.1 ⟨2, -1, by rw [hs]; push_cast; ring⟩)
  have h2 : IsPrimitiveRoot (-1 : ℂˣ) 2 :=
    IsPrimitiveRoot.coe_units_iff.1 (by simpa using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by decide))
  refine ⟨-1 * q ^ (s + 1), ?_, ?_⟩
  · rw [mul_pow, neg_one_sq, one_mul, ← pow_mul, show (s + 1) * 2 = r + 1 by omega, pow_succ,
      hq.pow_eq_one, one_mul]
  · rw [IsPrimitiveRoot.iff_orderOf, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,
      ← h1.eq_orderOf, ← h2.eq_orderOf]
    rw [← h1.eq_orderOf, ← h2.eq_orderOf]
    exact Nat.coprime_two_left.2 hr

/-- The sum over all admissible colourings at a primitive root of unity of odd order is the sum
over the even colours, once for each admissible colouring of level three. -/
theorem sum_admissibleColourings_eq (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A ^ 2) r) :
    ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c =
      (T.admissibleColourings 3).card * sumZero T.toOtherGluing r (A ^ 2) := by
  obtain ⟨B, hB, hB'⟩ := exists_isPrimitiveRoot_sq hr hA
  rw [Finset.sum_congr rfl fun c _ => kauffmanLinsWeight_congr T hB.symm c, ← hB]
  have h := T.turaevViro_eq_card_mul_turaevViroSO3 hr hr3 hB'
  rw [turaevViroSO3_eq_sumZero T (by omega), GluedTetrahedra.turaevViro] at h
  have hx : ((((B ^ 2 : ℂˣ) : ℂ) - ((B ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-2 * r)) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero 2 ?_)
      (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (by omega)))
    exact val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot hr3 hB'
  refine mul_left_cancel₀ (pow_ne_zero (Nat.card T.Vertex) hx) (h.trans ?_)
  have hy : ((((B ^ 2 : ℂˣ) : ℂ) - ((B ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-r)) =
      2 * ((((B ^ 2 : ℂˣ) : ℂ) - ((B ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-2 * r)) := by
    rw [neg_mul, div_neg, div_neg, mul_neg, neg_inj, ← mul_div_assoc,
      mul_div_mul_left _ _ two_ne_zero]
  rw [hy, mul_pow]
  field_simp

/-- **The state sum of a triangulation at an odd level**: at a primitive `r`-th root of unity it is
the sum over the even colours of the edges, times the number of admissible colourings of level
three and the factors of the inner vertices. -/
theorem isStateSum_iff (hr : Odd r) (hr3 : 3 ≤ r) {q : ℂˣ} (hq : IsPrimitiveRoot q r) (v : ℂ) :
    T.IsStateSum r q v ↔
      (QuantumGroup.spinGlobalDimension q r)⁻¹ ^ T.innerVertices.ncard *
        ((T.admissibleColourings 3).card * sumZero T.toOtherGluing r q) = v := by
  obtain ⟨B, rfl, -⟩ := exists_isPrimitiveRoot_sq hr hq
  refine ⟨fun h => ?_, fun h A hA => ?_⟩
  · rw [← sum_admissibleColourings_eq T hr hr3 hq]
    exact h B rfl
  · rw [sum_admissibleColourings_eq T hr hr3 (hA ▸ hq), hA]
    exact h

end Published3.Links.EvenColourSum
