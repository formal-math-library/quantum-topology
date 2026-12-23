import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketKink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Planar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams

/-!
# The coloured bracket of a planar knot diagram is a multiple of the circle's

Every state of the cable of a planar knot diagram cut on an edge is a planar matching outside the
box and some circles. A Jones–Wenzl idempotent in the box kills all matchings but the identity,
so the coloured bracket is a Laurent polynomial times that of a circle.
-/

noncomputable section

namespace Canon

open Finset Function CategoryTheory LaurentPolynomial Sum

namespace CutDiagram

/-- A circle without crossings cut open. -/
def strand : CutDiagram where
  numCrossings := 0
  edge := Equiv.swap (inr 0) (inr 1)
  edge_edge := Equiv.swap_apply_self _ _
  edge_ne x := by
    rcases x with x | u
    · exact x.1.elim0
    · match u with
      | 0 => simp
      | 1 => simp
  connected x := by
    rcases x with x | u
    · exact x.1.elim0
    · match u with
      | 0 => exact .inl (.refl _)
      | 1 => exact .inr (.refl _)

theorem strand_cableStep {N : ℕ} (v : Fin N ⊕ Fin N) :
    strand.cableStep N (inr v) = inr v.swap := by
  rcases v with p | p
  · show strand.port (Equiv.swap (inr 0) (inr 1) (inr 0)) p.rev = _
    simp [port]
  · show strand.port (Equiv.swap (inr 0) (inr 1) (inr 1)) p = _
    simp [port]

variable (K : CutDiagram) {N : ℕ}

theorem boundaryPosition_eq_rimIndex (x : Fin N ⊕ Fin N) :
    PlanarMatching.boundaryPosition x = rimIndex N x.swap := by
  rcases x with i | j
  · simp [rimIndex_inr]
  · simp [rimIndex_inl]

theorem pairing_eq_smooth : ∀ r : Fin 4, UnorientedDiagram.pairing 0 r = ![1, 0, 3, 2] r ∧
    UnorientedDiagram.pairing 1 r = ![3, 2, 1, 0] r := by
  decide

/-- The circles of a state that stay outside the box. -/
def outerCircles (B : Finset (Fin K.numCrossings × Fin N × Fin N)) : ℕ :=
  Nat.card {q : Quotient (generatedSetoid (K.cableEdge N)
      (Sum.map (Sum.map (BoxSum.slotPairing (BoxSum.stateMark ∅ B)) id) id)) //
    ∀ y, q ≠ Quotient.mk _ (inr y)}

variable (hN : ∀ (B : Finset (Fin (K.tangle N).numCrossings)) (i j : Fin (N + N)), i < j →
  j < (K.tangle N).stateOtherEnd B i →
  ¬ (K.tangle N).stateOtherEnd B i < (K.tangle N).stateOtherEnd B j)

/-- The other end of the arc of a state at an end of the box. -/
def outerEnd (B : Finset (Fin K.numCrossings × Fin N × Fin N)) (v : Fin N ⊕ Fin N) :
    Fin N ⊕ Fin N :=
  (rimIndex N).symm ((K.tangle N).stateOtherEnd (B.map (K.gridIndex N).toEmbedding) (rimIndex N v))

/-- The matching made outside the box by a state, turned over to be put on top of the box. -/
def outerMatching (B : Finset (Fin K.numCrossings × Fin N × Fin N)) : PlanarMatching N N where
  partner x := (K.outerEnd B x.swap).swap
  partner_involutive x := by
    simp [outerEnd, UnorientedVirtualTangleDiagram.stateOtherEnd_stateOtherEnd]
  partner_ne x h := by
    have h' := congrArg (fun z => rimIndex N z.swap) h
    simp [outerEnd] at h'
    exact (K.tangle N).stateOtherEnd_ne _ _ h'
  noncrossing x y := by
    simp only [boundaryPosition_eq_rimIndex, Sum.swap_swap, outerEnd, Equiv.apply_symm_apply]
    exact fun ⟨h₁, h₂, h₃⟩ => hN _ _ _ h₁ h₂ h₃

/-- An end of the box and the end across from it are joined outside the box. -/
theorem rel_outerEnd (B : Finset (Fin K.numCrossings × Fin N × Fin N)) (v : Fin N ⊕ Fin N) :
    generatedSetoid (K.cableEdge N)
      (Sum.map (Sum.map (BoxSum.slotPairing (BoxSum.stateMark ∅ B)) id) id)
      (inr v) (inr (K.outerEnd B v)) := by
  classical
  set σ := BoxSum.stateMark ∅ B
  set T := (K.tangle N)
  set B' : Finset (Fin T.numCrossings) := B.map (K.gridIndex N).toEmbedding
  let h : K.CablePoint N → K.CablePoint N := Sum.map (Sum.map (BoxSum.slotPairing σ) id) id
  let ι : Fin N ⊕ Fin N → K.CablePoint N := inr
  have htrans : ∀ x y, T.stateSetoid B' x y →
      generatedSetoid (K.cableEdge N) h ((K.placeEquiv N).symm x) ((K.placeEquiv N).symm y) := by
    intro x y hxy
    refine generatedSetoid_map (K.placeEquiv N).symm (fun z => ?_) (fun z => ?_) hxy <;>
      obtain ⟨w, rfl⟩ := (K.placeEquiv N).surjective z
    · exact .rel _ _ (.inl (((K.placeEquiv N).symm_apply_eq.2 (K.tangle_edge w)).trans
        (congrArg _ ((K.placeEquiv N).symm_apply_apply w).symm)).symm)
    · refine .rel _ _ (.inr ?_)
      rw [Equiv.symm_apply_apply]
      refine ((K.placeEquiv N).symm_apply_eq.2 ?_).symm
      rcases w with (⟨x, r⟩ | e) | v
      · show inl (K.gridIndex N x, _) =
          inl (K.gridIndex N x, UnorientedDiagram.pairing (σ x) r)
        have hx : K.gridIndex N x ∈ B' ↔ x ∈ B := mem_map' _
        obtain ⟨p₀, p₁⟩ := pairing_eq_smooth r
        by_cases hb : x ∈ B
        · simp only [σ, BoxSum.stateMark, notMem_empty, if_false, if_pos hb, p₁]
          exact congrArg (fun t => inl (K.gridIndex N x, t)) (if_pos (hx.2 hb))
        · simp only [σ, BoxSum.stateMark, notMem_empty, if_false, if_neg hb, p₀]
          exact congrArg (fun t => inl (K.gridIndex N x, t)) (if_neg (mt hx.1 hb))
      · exact e.elim
      · rfl
  have := htrans (inr (rimIndex N v)) (inr (T.stateOtherEnd B' (rimIndex N v)))
    ((T.stateSetoid_inr_iff B').2 (.inr rfl))
  exact Eq.mp (congrArg (fun z => generatedSetoid (K.cableEdge N) h z (ι (K.outerEnd B v)))
    ((K.placeEquiv N).symm_apply_eq.2 rfl : (K.placeEquiv N).symm (inr (rimIndex N v)) = ι v))
    this

/-- The end across from an end of the box is another end. -/
theorem outerEnd_ne (B : Finset (Fin K.numCrossings × Fin N × Fin N)) (v : Fin N ⊕ Fin N) :
    K.outerEnd B v ≠ v := fun hv =>
  (K.tangle N).stateOtherEnd_ne _ (rimIndex N v) ((rimIndex N).symm_apply_eq.1 hv)

/-- The circles of a state with a matching in the box. -/
theorem circles_eq (B : Finset (Fin K.numCrossings × Fin N × Fin N)) (A : PlanarMatching N N) :
    BoxSum.circles (K.cableEdge N) (BoxSum.stateMark ∅ B) id A.partner =
      BoxSum.circles (strand.cableEdge N) (BoxSum.stateMark ∅ ∅) id
          (A.comp (K.outerMatching hN B)).partner +
        A.loopCount (K.outerMatching hN B) + K.outerCircles B := by
  classical
  set σ := BoxSum.stateMark ∅ B
  set E := K.outerMatching hN B
  let h : K.CablePoint N → K.CablePoint N := Sum.map (Sum.map (BoxSum.slotPairing σ) id) id
  set g := BoxSum.pairs σ (id : Empty → Empty) A.partner
  have hp : ∀ (j : Fin 3) q,
      UnorientedDiagram.pairing j (UnorientedDiagram.pairing j q) = q := by decide
  have hg : Function.Involutive g := by
    rintro ((⟨x, q⟩ | e) | x) <;> simp [g, BoxSum.slotPairing, hp]
  have hg₀ : ∀ x, g x ≠ x := by
    rintro ((⟨x, q⟩ | e) | x)
    · simp [g, BoxSum.slotPairing, UnorientedDiagram.pairing_ne]
    · exact e.elim
    · simpa [g] using A.partner_ne x
  let ι : Fin N ⊕ Fin N → K.CablePoint N := inr
  have H : IsStopAt g h ι :=
    { kept := fun y => rfl
      other := by
        rintro (x | v) hx
        · rfl
        · exact absurd ⟨v, rfl⟩ hx
      map_kept := fun y => ⟨A.partner y, rfl⟩ }
  have hend : ∀ v, generatedSetoid (K.cableEdge N) h (ι v) (ι (K.outerEnd B v)) :=
    K.rel_outerEnd B
  have hne : ∀ v, K.outerEnd B v ≠ v := K.outerEnd_ne B
  rw [BoxSum.circles, H.card_quotient_eq (f := ⇑(K.cableEdge N)) inr_injective
    K.cableStep_involutive
    K.cableStep_ne hg hg₀
    (f' := K.outerEnd B) (g' := A.partner) hend hne (fun y => rfl)]
  refine congrArg (· + K.outerCircles B) ?_
  set f₀ := strand.cableEdge N
  set h₀ : ((Fin strand.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty → _ :=
    Sum.map (BoxSum.slotPairing (BoxSum.stateMark ∅ ∅)) (id : Empty → Empty)
  rw [BoxSum.circles, ← StackedBox.card_quotient_eq (f := ⇑f₀) (h := h₀) (D₁ := A) (D₂ := E)]
  symm
  -- contracting the stacked boxes to the ends of the box
  have hV : IsEmpty (((Fin strand.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty) :=
    ⟨fun x => by rcases x with x | e; exacts [x.1.1.elim0, e.elim]⟩
  set S := generatedSetoid (K.outerEnd B) A.partner
  set R := StackedBox.setoid (⇑f₀) h₀ A E
  let G : Fin N ⊕ Fin N →
      (((Fin strand.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty) ⊕
        (Fin N ⊕ (Fin N ⊕ Fin N)) :=
    fun v => inr (Sum.map id inl v)
  let F : (((Fin strand.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty) ⊕
      (Fin N ⊕ (Fin N ⊕ Fin N)) → Fin N ⊕ Fin N :=
    Sum.elim isEmptyElim (Sum.elim inl (Sum.elim inr inl))
  have hswap : ∀ p, f₀ (inr (inl p)) = inr (inr p) := fun p => strand_cableStep (inl p)
  have hupp : ∀ v : Fin N ⊕ Fin N, R (G v) (inr (inr v.swap)) := by
    rintro (p | j)
    · have := StackedBox.rel_outside (f := ⇑f₀) (h := h₀) (D₁ := A) (D₂ := E) (inr (inl p))
      rw [hswap] at this
      exact this
    · exact .refl _
  have hE : ∀ x : Fin N ⊕ Fin N, K.outerEnd B x.swap = (E.partner x).swap := fun x =>
    (Sum.swap_swap _).symm
  refine card_quotient_eq_of_inverse F G (StackedBox.le_of_steps ?_ ?_ ?_ ?_) ?_ ?_ ?_
  · rintro (v | p | j)
    · exact isEmptyElim v
    · rw [hswap]
      exact .refl _
    · rw [show f₀ (inr (inr j)) = inr (inl j) from strand_cableStep (inr j)]
      exact .refl _
  · exact fun v => isEmptyElim v
  · rintro (p | j | q)
    · show S (inl p) (F (inr (Sum.map id inl (A.partner (inl p)))))
      have hF : ∀ w : Fin N ⊕ Fin N, F (inr (Sum.map id inl w)) = w := by rintro (w | w) <;> rfl
      rw [hF]
      exact .rel _ _ (.inr rfl)
    · show S (inr j) (F (inr (Sum.map id inl (A.partner (inr j)))))
      have hF : ∀ w : Fin N ⊕ Fin N, F (inr (Sum.map id inl w)) = w := by rintro (w | w) <;> rfl
      rw [hF]
      exact .rel _ _ (.inr rfl)
    · exact .refl _
  · have hF : ∀ x : Fin N ⊕ Fin N, F (inr (inr x)) = x.swap := by rintro (x | x) <;> rfl
    rintro (p | u)
    · exact .refl _
    · show S (F (inr (inr u))) (F (inr (inr (E.partner u))))
      rw [hF, hF, ← hE]
      exact .rel _ _ (.inl rfl)
  · refine Setoid.eqvGen_le ?_
    rintro v w (rfl | rfl)
    · show R (G v) (G (K.outerEnd B v))
      refine R.trans' (hupp v) (R.trans' ?_ (R.symm' (hupp _)))
      rw [← Sum.swap_swap v, hE, Sum.swap_swap, Sum.swap_swap]
      exact StackedBox.rel_stack (PlanarMatching.stackSetoid_rel_upper A E _)
    · exact StackedBox.rel_stack (PlanarMatching.stackSetoid_rel_lower A E v)
  · rintro (v | p | j | q)
    · exact isEmptyElim v
    · exact .refl _
    · exact .refl _
    · exact hupp (inl q)
  · rintro (p | j) <;> exact .refl _

variable {R : Type*} [CommRing R] {a b d : R}

/-- The state sum of a cut diagram as the states outside the box, each closing up the box. -/
theorem eval_eq_sum (w : TLCat.of d N ⟶ TLCat.of d N) :
    K.eval a b d N w = ∑ B : Finset (Fin K.numCrossings × Fin N × Fin N),
      a ^ (Fintype.card (Fin K.numCrossings × Fin N × Fin N) - B.card) * b ^ B.card *
          d ^ K.outerCircles B *
        strand.eval a b d N (w ≫ TL.diagram d (K.outerMatching hN B)) := by
  induction (TL.basis d N N).mem_span w using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Preadditive.add_comp, mul_add, sum_add_distrib, hx, hy]
  | smul t x _ hx =>
    simp only [map_smul, Linear.smul_comp, smul_eq_mul, hx, mul_sum]
    exact sum_congr rfl fun B _ => by ring
  | mem _ hA =>
    obtain ⟨A, rfl⟩ := hA
    have : IsEmpty (Fin strand.numCrossings × Fin N × Fin N) := ⟨fun x => x.1.elim0⟩
    rw [TL.basis_apply, eval, BoxSum.boxEval_diagram, BoxSum.boxSum, compl_empty, powerset_univ]
    refine sum_congr rfl fun B _ => ?_
    rw [TL.diagram_comp, map_smul, smul_eq_mul, eval, BoxSum.boxEval_diagram, BoxSum.boxSum,
      Finset.eq_empty_of_isEmpty (∅ᶜ : Finset (Fin strand.numCrossings × Fin N × Fin N)),
      powerset_empty, sum_singleton, K.circles_eq hN B A, card_univ, pow_add, pow_add]
    simp only [card_empty, Nat.sub_zero, pow_zero, one_mul]
    ring

include hN in
/-- What the caps kill sees only the states joining the box straight. -/
theorem exists_eval_eq_mul_strand :
    ∃ s : Finset (Finset (Fin K.numCrossings × Fin N × Fin N)),
      ∀ {f : TLCat.of d N ⟶ TLCat.of d N},
        (∀ i, f ≫ (TL.e d i : TLCat.of d N ⟶ TLCat.of d N) = 0) →
          K.eval a b d N f = (∑ B ∈ s,
            a ^ (Fintype.card (Fin K.numCrossings × Fin N × Fin N) - B.card) * b ^ B.card *
              d ^ K.outerCircles B) * strand.eval a b d N f := by
  classical
  refine ⟨univ.filter fun B => K.outerMatching hN B = PlanarMatching.id N, fun {f} hf => ?_⟩
  rw [K.eval_eq_sum hN, sum_mul, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rw [h, TL.diagram_id, Category.comp_id]
  · obtain ⟨i, i', -, hi⟩ := PlanarMatching.exists_adjacent_of_ne_id _ h
    rw [TL.comp_diagram_eq_zero hf _ hi, map_zero, mul_zero]

end CutDiagram

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The coloured bracket of a planar knot diagram is a multiple of that of the circle. -/
theorem circle_dvd_coloredBracket (hK : D.IsKnotDiagram) (hP : D.IsPlanar) (N : ℕ) :
    ((circles 1).coloredBracket fun _ => (N : ℤ)) ∣ D.coloredBracket fun _ => (N : ℤ) := by
  have hone : (circles 1).IsKnotDiagram := by
    unfold UnorientedDiagram.IsKnotDiagram
    decide +kernel
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
  · rw [coloredBracket_of_numCrossings_eq_zero D h0,
      coloredBracket_of_numCrossings_eq_zero (circles 1) rfl, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Finset.card_univ, UnorientedDiagram.card_component_eq_numComponents,
      UnorientedDiagram.card_component_eq_numComponents, hK, hone]
  set φ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hu : ∀ k : ℕ, 1 ≤ k → k < N →
      IsUnit ((Polynomial.Chebyshev.S (FractionRing ℤ[T;T⁻¹]) k).eval (φ circleValue)) :=
    fun k _ _ => by
      rw [← Polynomial.Chebyshev.map_S φ, Polynomial.eval_map, Polynomial.eval₂_hom]
      exact (map_ne_zero_iff _ hinj |>.2 (chebyshevS_eval_circleValue_ne_zero k)).isUnit
  set x₀ : Fin D.numCrossings × Fin 4 := (⟨0, hpos⟩, 0)
  set K := UnorientedDiagram.cutAt hK x₀
  obtain ⟨s, hs⟩ := K.exists_eval_eq_mul_strand (a := φ (T 1)) (b := φ (T (-1)))
    (d := φ circleValue) (CutDiagram.stateOtherEnd_noncrossing_cutAt hK hP x₀ N)
  refine ⟨∑ B ∈ s, T 1 ^ (Fintype.card (Fin K.numCrossings × Fin N × Fin N) - B.card) *
    T (-1) ^ B.card * circleValue ^ K.outerCircles B, hinj ?_⟩
  rw [map_mul, K.coloredBracket_eq_eval hK (Equiv.refl _)
      (fun x => (UnorientedDiagram.closeEdge_cutAt hK x).symm) φ rfl rfl rfl hu,
    CutDiagram.strand.coloredBracket_eq_eval hone (Equiv.refl _) (fun x => x.1.elim0)
      φ rfl rfl rfl hu, hs fun i => (TL.isJonesWenzl_jonesWenzl hu).e_mul i]
  simp only [map_sum, map_mul, map_pow]
  rw [mul_comm]

end LinkDiagram

end Canon
