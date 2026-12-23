import Canon.Other.Proofs.FiniteType.CircleConnectSum

/-!
# Connected sum of unframed chord diagrams

Diagrams with an isolated chord form an ideal for connected sum, so the connected sum of framed
chord diagrams on the circle descends to the diagrams modulo 4T and 1T.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {n i j k : ℕ}

theorem ChordDiagram.hasIsolatedChord_stack_left {D : ChordDiagram Skeleton.interval i}
    (hD : D.HasIsolatedChord) (E : ChordDiagram Skeleton.interval j) :
    (D.stack E).HasIsolatedChord := by
  obtain ⟨u, rfl⟩ := mk_surjective D
  obtain ⟨v, rfl⟩ := mk_surjective E
  obtain ⟨a, c, p, q, r, hc, hq⟩ := hD
  rcases c with c | c
  · exact c.elim0
  let e : Fin i ⊕ Fin j ≃ Fin (i + j) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨e (.inl a), .inr c, (v.word (.inr c)).map (e ∘ .inr) ++ p.map (e ∘ .inl),
    q.map (e ∘ .inl), r.map (e ∘ .inl), .of_eq ?_, ?_⟩
  · have hc' : u.word (.inr c) = p ++ [a] ++ q ++ [a] ++ r := hc
    simp [ChordWord.stack, hc', List.map_map, Function.comp_def, e]
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    rw [List.count_map_of_injective _ _ (e.injective.comp Sum.inl_injective)]
    exact hq x hx

namespace FramedChordSpace

theorem ofFramed_connectSum_isolated {D : ChordDiagram Skeleton.circle i}
    (hD : D.HasIsolatedChord) (b : FramedChordSpace R Skeleton.circle j) :
    ChordSpace.ofFramed R (connectSum (ofDiagram R D) b) = 0 := by
  induction b using induction_on with
  | diagram E =>
    obtain ⟨D', hD', hD''⟩ := ChordDiagram.cutClass_eq_isolated (R := R) hD
    obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
    rw [connectSum_apply, closeUpEquiv_symm_ofDiagram, closeUpEquiv_symm_ofDiagram, hD'',
      ChordDiagram.cutClass_mk, stack_ofDiagram, closeUpEquiv_ofDiagram,
      ChordSpace.ofFramed_ofDiagram]
    exact ChordSpace.satisfiesOneTerm_ofDiagram R _
      (ChordDiagram.hasIsolatedChord_closeUp (ChordDiagram.hasIsolatedChord_stack_left hD' _))
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | smul r x hx => simp only [map_smul, hx, smul_zero]

end FramedChordSpace

namespace ChordSpace

open FramedChordSpace (degreeCast)

theorem ofFramed_degreeCast_eq_zero {X : Skeleton} (h : i = j) {x : FramedChordSpace R X i}
    (hx : ofFramed R x = 0) : ofFramed R (degreeCast h x) = 0 := by
  subst h
  exact hx

theorem oneTerm_connectSum_right (a : FramedChordSpace R Skeleton.circle i)
    {E : ChordDiagram Skeleton.circle j} (hE : E.HasIsolatedChord) :
    ofFramed R (FramedChordSpace.connectSum a (FramedChordSpace.ofDiagram R E)) = 0 := by
  rw [← FramedChordSpace.connectSum_comm (FramedChordSpace.ofDiagram R E) a]
  exact ofFramed_degreeCast_eq_zero _ (FramedChordSpace.ofFramed_connectSum_isolated hE a)

/-- The connected sum with the class of one diagram on the left, on unframed diagrams. -/
def connectSumLeft (D : ChordDiagram Skeleton.circle i) :
    ChordSpace R Skeleton.circle j →ₗ[R] ChordSpace R Skeleton.circle (i + j) :=
  lift
    (fun E => ofFramed R (FramedChordSpace.connectSum (FramedChordSpace.ofDiagram R D)
      (FramedChordSpace.ofDiagram R E)))
    (fun T => by
      simpa only [map_sum, map_sub, map_zero] using congrArg
        (fun x => ofFramed R (FramedChordSpace.connectSum (FramedChordSpace.ofDiagram R D) x))
        (FramedChordSpace.satisfiesFourTerm_ofDiagram R T))
    fun _ hE => oneTerm_connectSum_right _ hE

theorem connectSumLeft_ofDiagram (D : ChordDiagram Skeleton.circle i)
    (E : ChordDiagram Skeleton.circle j) :
    connectSumLeft D (ofDiagram R E) = ofFramed R
      (FramedChordSpace.connectSum (FramedChordSpace.ofDiagram R D)
        (FramedChordSpace.ofDiagram R E)) :=
  lift_ofDiagram _ _ _ E

/-- The connected sum of unframed chord diagrams on the circle, induced from the framed one: the
product of the quotient of the framed algebra by the ideal of the diagram with one chord.


-/
def connectSum : ChordSpace R Skeleton.circle i →ₗ[R]
    ChordSpace R Skeleton.circle j →ₗ[R] ChordSpace R Skeleton.circle (i + j) :=
  lift connectSumLeft
    (fun T => linearMap_ext fun E => by
      simp only [LinearMap.sum_apply, LinearMap.sub_apply, connectSumLeft_ofDiagram,
        LinearMap.zero_apply]
      simpa only [map_sum, map_sub, map_zero, LinearMap.sum_apply, LinearMap.sub_apply,
        LinearMap.zero_apply] using congrArg
          (fun x => ofFramed R (FramedChordSpace.connectSum x (FramedChordSpace.ofDiagram R E)))
          (FramedChordSpace.satisfiesFourTerm_ofDiagram R T))
    fun D hD => linearMap_ext fun E =>
      (connectSumLeft_ofDiagram D E).trans (FramedChordSpace.ofFramed_connectSum_isolated hD _)

@[simp] theorem connectSum_ofFramed (a : FramedChordSpace R Skeleton.circle i)
    (b : FramedChordSpace R Skeleton.circle j) :
    connectSum (ofFramed R a) (ofFramed R b) =
      ofFramed R (FramedChordSpace.connectSum a b) := by
  induction a using FramedChordSpace.induction_on with
  | diagram D =>
    induction b using FramedChordSpace.induction_on with
    | diagram E =>
      rw [ofFramed_ofDiagram, ofFramed_ofDiagram]
      exact (LinearMap.congr_fun (lift_ofDiagram _ _ _ D) _).trans (connectSumLeft_ofDiagram D E)
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end ChordSpace

end Canon.FiniteType
