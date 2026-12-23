import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Spliced
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Join

/-!
# The coloured Jones polynomial of a spliced diagram

When two planar knot diagrams are spliced into a knot diagram, cut at the splice it is the two cut
diagrams joined in a row, so the coloured bracket of the splice times that of a circle is the
product of those of the two diagrams, and the reduced coloured Jones polynomials multiply.

## Main results

* `Canon.LinkDiagram.IsSplice.coloredBracket_mul_circle`
* `Canon.LinkDiagram.IsSplice.coloredJones_mul`
-/

noncomputable section

namespace Canon

open LaurentPolynomial

namespace LinkDiagram

variable {D D₁ D₂ : LinkDiagram}

/-- The crossingless circle is a knot diagram. -/
theorem isKnotDiagram_circle : (circles 1).IsKnotDiagram := by
  unfold UnorientedDiagram.IsKnotDiagram
  decide +kernel

/-- The closure of the two cut diagrams joined is the splice. -/
theorem IsSpliceVia.edge_closeEdge
    {e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings}
    {x₁ : Fin D₁.numCrossings × Fin 4} {x₂ : Fin D₂.numCrossings × Fin 4}
    (h : IsSpliceVia D D₁ D₂ e x₁ x₂) (hK₁ : D₁.IsKnotDiagram) (hK₂ : D₂.IsKnotDiagram) :
    ∀ x : Fin (D₁.numCrossings + D₂.numCrossings) × Fin 4,
      D.edge (Prod.map (finSumFinEquiv.symm.trans e) id x) =
        Prod.map (finSumFinEquiv.symm.trans e) id
          ((CutDiagram.join (UnorientedDiagram.cutAt hK₁ x₁)
            (UnorientedDiagram.cutAt hK₂ x₂)).closeEdge x) := by
  have hmap : ∀ (c : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings) (s : Fin 4),
      Prod.map (finSumFinEquiv.symm.trans e) id (finSumFinEquiv c, s) = (e c, s) := fun c s => by
    simp only [Prod.map, Equiv.trans_apply, Equiv.symm_apply_apply, id]
  set K₁ := UnorientedDiagram.cutAt hK₁ x₁
  set K₂ := UnorientedDiagram.cutAt hK₂ x₂
  rintro ⟨c, s⟩
  obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective c
  · by_cases hx : (a, s) = x₁
    · have hj := (CutDiagram.closeEdge_join_left K₁ K₂ (x := (a, s))).2.1 (D₂.edge x₂)
        (hx ▸ UnorientedDiagram.cutStep_inl_self) rfl
      refine Eq.trans ?_ ((congrArg _ hj).trans (hmap (.inr _) _)).symm
      rw [hmap]
      subst hx
      exact h.edge₁
    by_cases hx' : (a, s) = D₁.edge x₁
    · have hj := (CutDiagram.closeEdge_join_left K₁ K₂ (x := (a, s))).2.2 x₂
        (hx' ▸ UnorientedDiagram.cutStep_inl_edge) rfl
      refine Eq.trans ?_ ((congrArg _ hj).trans (hmap (.inr _) _)).symm
      rw [hmap]
      refine (congrArg D.edge (show ((e (.inl a), s) : _ × Fin 4) = D.edge (spliceSlot₂ e x₂) by
        rw [h.edge₂, ← hx']; rfl)).trans (D.edge_edge _)
    · have hj := (CutDiagram.closeEdge_join_left K₁ K₂ (x := (a, s))).1 (D₁.edge (a, s))
        (UnorientedDiagram.cutStep_inl_of_ne hx hx')
      refine Eq.trans ?_ ((congrArg _ hj).trans (hmap (.inl _) _)).symm
      rw [hmap]
      exact h.edge_of_ne₁ (a, s) hx hx'
  · by_cases hx : (b, s) = x₂
    · have hj := (CutDiagram.closeEdge_join_right K₁ K₂ (x := (b, s))).2.2 (D₁.edge x₁)
        (hx ▸ UnorientedDiagram.cutStep_inl_self) rfl
      refine Eq.trans ?_ ((congrArg _ hj).trans (hmap (.inl _) _)).symm
      rw [hmap]
      subst hx
      exact h.edge₂
    by_cases hx' : (b, s) = D₂.edge x₂
    · have hj := (CutDiagram.closeEdge_join_right K₁ K₂ (x := (b, s))).2.1 x₁
        (hx' ▸ UnorientedDiagram.cutStep_inl_edge) rfl
      refine Eq.trans ?_ ((congrArg _ hj).trans (hmap (.inl _) _)).symm
      rw [hmap]
      refine (congrArg D.edge (show ((e (.inr b), s) : _ × Fin 4) = D.edge (spliceSlot₁ e x₁) by
        rw [h.edge₁, ← hx']; rfl)).trans (D.edge_edge _)
    · have hj := (CutDiagram.closeEdge_join_right K₁ K₂ (x := (b, s))).1 (D₂.edge (b, s))
        (UnorientedDiagram.cutStep_inl_of_ne hx hx')
      refine Eq.trans ?_ ((congrArg _ hj).trans (hmap (.inr _) _)).symm
      rw [hmap]
      exact h.edge_of_ne₂ (b, s) hx hx'

/-- The coloured bracket of a splice of planar knot diagrams times that of a circle is the product
of those of the two diagrams. -/
theorem IsSplice.coloredBracket_mul_circle (h : IsSplice D D₁ D₂) (hK : D.IsKnotDiagram)
    (hK₁ : D₁.IsKnotDiagram) (hP₁ : D₁.IsPlanar) (hK₂ : D₂.IsKnotDiagram) (N : ℕ) :
    (D.coloredBracket fun _ => (N : ℤ)) * (circles 1).coloredBracket (fun _ => (N : ℤ)) =
      (D₁.coloredBracket fun _ => (N : ℤ)) * D₂.coloredBracket fun _ => (N : ℤ) := by
  obtain ⟨e, x₁, x₂, hv⟩ := h
  set φ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hu : ∀ k : ℕ, 1 ≤ k → k < N →
      IsUnit ((Polynomial.Chebyshev.S (FractionRing ℤ[T;T⁻¹]) k).eval (φ circleValue)) :=
    fun k _ _ => by
      rw [← Polynomial.Chebyshev.map_S φ, Polynomial.eval_map, Polynomial.eval₂_hom]
      exact (map_ne_zero_iff _ hinj |>.2 (chebyshevS_eval_circleValue_ne_zero k)).isUnit
  set K₁ := UnorientedDiagram.cutAt hK₁ x₁
  set K₂ := UnorientedDiagram.cutAt hK₂ x₂
  apply hinj
  rw [map_mul, map_mul,
    (CutDiagram.join K₁ K₂).coloredBracket_eq_eval hK (finSumFinEquiv.symm.trans e)
      (hv.edge_closeEdge hK₁ hK₂) φ rfl rfl rfl hu,
    CutDiagram.strand.coloredBracket_eq_eval isKnotDiagram_circle (Equiv.refl _)
      (fun x => x.1.elim0) φ rfl rfl rfl hu,
    K₁.coloredBracket_eq_eval hK₁ (Equiv.refl _)
      (fun x => (UnorientedDiagram.closeEdge_cutAt hK₁ x).symm) φ rfl rfl rfl hu,
    K₂.coloredBracket_eq_eval hK₂ (Equiv.refl _)
      (fun x => (UnorientedDiagram.closeEdge_cutAt hK₂ x).symm) φ rfl rfl rfl hu]
  exact CutDiagram.eval_join_mul_strand K₁ K₂
    (CutDiagram.stateOtherEnd_noncrossing_cutAt hK₁ hP₁ x₁ N)
    (fun i => (TL.isJonesWenzl_jonesWenzl hu).mul_e i)
    fun i => (TL.isJonesWenzl_jonesWenzl hu).e_mul i

/-- The coloured Jones polynomial of a splice of planar knot diagrams times `[n]` is the product
of those of the two diagrams: the reduced ones multiply. -/
theorem IsSplice.coloredJones_mul (h : IsSplice D D₁ D₂) (hK : D.IsKnotDiagram)
    (hK₁ : D₁.IsKnotDiagram) (hP₁ : D₁.IsPlanar) (hK₂ : D₂.IsKnotDiagram) {n : ℕ} (hn : 1 ≤ n) :
    D.coloredJones n * bracketQInt n = D₁.coloredJones n * D₂.coloredJones n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [← coloredJones_circle N]
  have hb := h.coloredBracket_mul_circle hK hK₁ hP₁ hK₂ N
  have hC : ∀ x y : ℤ, C (x.negOnePow : ℤ) * C (y.negOnePow : ℤ) =
      (C ((x + y).negOnePow : ℤ) : ℤ[T;T⁻¹]) := fun x y => by
    rw [← map_mul, ← Units.val_mul, ← Int.negOnePow_add]
  have hmul : ∀ (a b p q : ℤ) (X Y : ℤ[T;T⁻¹]),
      C (a.negOnePow : ℤ) * T p * X * (C (b.negOnePow : ℤ) * T q * Y) =
        C ((a + b).negOnePow : ℤ) * T (p + q) * (X * Y) := fun a b p q X Y => by
    rw [← hC, T_add]
    ring
  have hw : (circles 1).writhe = 0 := Finset.sum_eq_zero fun c _ => c.elim0
  rw [coloredJones, coloredJones, coloredJones, coloredJones, hmul, hmul, h.writhe_eq, hw,
    show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring, hb]
  congr 2
  · congr 2
    congr 1
    ring
  · congr 1
    ring

/-- A knot diagram without crossings has the coloured Jones polynomial of the circle. -/
theorem coloredJones_of_numCrossings_eq_zero (hK : D.IsKnotDiagram) (h0 : D.numCrossings = 0)
    (n : ℤ) : D.coloredJones n = (circles 1).coloredJones n := by
  have hf : D.numFreeCircles = 1 := by
    rw [UnorientedDiagram.IsKnotDiagram.numFreeCircles_eq hK, if_pos h0]
  have hiso : D.IsIso (circles 1) := by
    refine ⟨hf, finCongr h0, fun c => ?_, fun x => ?_⟩
    · exact absurd c.2 (by omega)
    · exact absurd x.1.2 (by omega)
  exact hiso.coloredJones_eq n

/-- The reduced coloured Jones polynomials multiply for a splice, and also when one diagram has
no crossing and the third is the other one. -/
theorem coloredJones_mul_of_isSplice_or (hK : D.IsKnotDiagram) (hK₁ : D₁.IsKnotDiagram)
    (hP₁ : D₁.IsPlanar) (hK₂ : D₂.IsKnotDiagram)
    (h : D.IsSplice D₁ D₂ ∨ (D₁.numCrossings = 0 ∧ D.IsIso D₂) ∨
      (D₂.numCrossings = 0 ∧ D.IsIso D₁)) {n : ℕ} (hn : 1 ≤ n) :
    D.coloredJones n * bracketQInt n = D₁.coloredJones n * D₂.coloredJones n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rcases h with h | ⟨h0, hi⟩ | ⟨h0, hi⟩
  · exact h.coloredJones_mul hK hK₁ hP₁ hK₂ hn
  · rw [coloredJones_of_numCrossings_eq_zero hK₁ h0, coloredJones_circle, hi.coloredJones_eq,
      mul_comm]
  · rw [coloredJones_of_numCrossings_eq_zero hK₂ h0, coloredJones_circle, hi.coloredJones_eq]

end LinkDiagram

end Canon

end
