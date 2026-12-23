import Canon.Other.Proofs.FiniteType.Deframing
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Vanishing
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.ChordWord

/-!
# The strut and the single chord

The wheeling map fixes a strut, the symmetrisation of a strut is the circle with one chord, and
diagrams with chords have vertices on the skeleton.

## Main results

* `Canon.FiniteType.chi_wheelingMap_strutClass`
* `Canon.FiniteType.pointFreePart_toClosedJacobiSpace`
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace OpenJacobiSpace

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ}

/-- A chord diagram with chords has vertices on the skeleton. -/
theorem pointFreePart_toClosedJacobiSpace (hn : n ≠ 0) (a : FramedChordSpace R X n) :
    pointFreePart R (FramedChordSpace.toClosedJacobiSpace R a) = 0 := by
  refine LinearMap.congr_fun (f := pointFreePart R ∘ₗ FramedChordSpace.toClosedJacobiSpace R)
    (g := 0) (FramedChordSpace.linearMap_ext fun D => ?_) a
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, FramedChordSpace.toClosedJacobiSpace_mk,
    pointFreePart_cls w.hasNoClosedComponent_toJacobiDiagram, LinearMap.zero_apply]
  obtain ⟨c, hc⟩ : ∃ c, (w.word c).count (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ≠ 0 := by
    by_contra h
    push Not at h
    simpa [h] using w.count_eq_two ⟨0, Nat.pos_of_ne_zero hn⟩
  refine forgetClass_of_not R (D := w.toJacobiDiagram) (x := c) fun h => hc ?_
  exact List.count_eq_zero_of_not_mem
    (List.eq_nil_of_length_eq_zero (show (w.word c).length = 0 from h) ▸ List.not_mem_nil)

variable [Algebra ℚ R]

/-- The wheeling map fixes a strut. -/
theorem wheelingMap_strutClass :
    wheelingMap R () (strutClass R () ()) = strutClass R () () := by
  have hs : (strutClass R () () : OpenJacobiSpace R Unit) ∈ legsBelow R Unit 3 :=
    mk_mem_legsBelow _ (show 1 + 1 < 3 by omega)
  have hL : wheelsLogOperator R () (strutClass R () ()) = 0 := by
    rw [wheelsLogOperator_eq_sum hs]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp [show modifiedBernoulli 0 = 0 by simp [modifiedBernoulli]]
    · simp [show modifiedBernoulli 1 = 0 by
        simp [modifiedBernoulli, sinhHalfDivHalf]]
    refine (congrArg _ ?_).trans (smul_zero _)
    rw [strutClass, diagrammaticOperator_mk, gluingSum]
    refine Finset.sum_eq_zero fun s _ => ?_
    refine gluingTerm_of_not fun h => ?_
    have hf : (glueLegs (wheel 2) (struts () () 1) s.1).numLegs = 0 := by
      show (freeLegs (wheel 2) (struts () () 1) s.1).card = 0
      refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun b hb => ?_)
      exact (Finset.mem_filter.1 hb).2
        ((Finite.injective_iff_surjective (f := (s.1 : Fin 2 → Fin 2))).1 s.1.injective b)
    have hv : (wheel 2).numVertices + (struts () () 1).numVertices = 0 :=
      numVertices_eq_zero_of_numLegs_eq_zero (D := glueLegs (wheel 2) (struts () () 1) s.1)
        h.2 hf
    simp [wheel] at hv
  rw [wheelingMap_eq_sum hs, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [pow_succ, Module.End.mul_apply, hL, map_zero, smul_zero]]
  simp

/-- The symmetrisation of a strut is the circle with one chord. -/
theorem chi_strutClass :
    chi R (strutClass R () ()) = FramedChordSpace.toClosedJacobiSpace R
      (FramedChordSpace.ofDiagram R ChordDiagram.theta) := by
  let w : ChordWord Skeleton.circle (Fin 1) :=
    { word := fun _ => [0, 0], count_eq_two := fun a => by simp [Subsingleton.elim a 0] }
  let D : JacobiDiagram (Skeleton.circles 0) Unit := struts () () 1
  have hcard : (attachedLegs (fun _ : Unit => (none : Option Empty)) D.colour).card = 2 := by
    rw [show attachedLegs (fun _ : Unit => (none : Option Empty)) D.colour = Finset.univ from
      Finset.filter_eq_self.2 fun _ _ => rfl]
    exact Finset.card_fin 2
  have hterm : ∀ o, cls R (D.attachLegs (fun _ : Unit => (none : Option Empty)) o) =
      cls R w.toJacobiDiagram := fun o => by
    let A := D.attachLegs (fun _ : Unit => (none : Option Empty)) o
    have hk : A.numPoints = fun c => (w.word c).length := funext fun c => by
      rcases c with c | c
      · obtain rfl : c = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
        show attachPoints D.numPoints
          (attachedLegs (fun _ : Unit => (none : Option Empty)) D.colour).card (.inl (Fin.last _))
            = 2
        rw [attachPoints, Sum.elim_inl, Fin.snoc_last, hcard]
      · exact c.elim0
    refine cls_eq_of_iso (Classical.choice
      (w.nonempty_iso_toJacobiDiagram A rfl hk fun a => ?_))
    have hlab : ∀ a : A.Ends, ChordWord.valLabel w.word (endVal a) = some 0 := by
      rintro (⟨v, _⟩ | ⟨c, p⟩ | j)
      · exact v.elim0
      · show [(0 : Fin 1), 0][(p : ℕ)]? = some 0
        have h2 : (p : ℕ) < 2 := p.isLt.trans_eq (congrFun hk c)
        rcases (by omega : (p : ℕ) = 0 ∨ (p : ℕ) = 1) with h | h <;> rw [h] <;> rfl
      · exact (Fin.cast (numLegs_eq_zero A) j).elim0
    exact (hlab _).trans (hlab a).symm
  rw [strutClass, chi, symmetrizeLegs_mk, attachMean, attachSum,
    Finset.sum_congr rfl fun o _ => hterm o, Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (Finset.equivFin _).symm, Fintype.card_fin, orderWeight, hcard,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  refine Eq.trans ?_ (FramedChordSpace.toClosedJacobiSpace_mk w).symm
  norm_num

variable [Invertible (2 : R)]

/-- Symmetrisation after the wheeling map takes a strut to the closed interval with one chord. -/
theorem chi_wheelingMap_strutClass :
    chi R (wheelingMap R () (strutClass R () ())) =
      closingEquiv R (FramedChordSpace.toClosedJacobiSpace R
        (FramedChordSpace.closeUpEquiv.symm
          (FramedChordSpace.ofDiagram R ChordDiagram.theta))) := by
  rw [wheelingMap_strutClass, chi_strutClass, ← FramedChordSpace.toClosedJacobiSpace_closeUpEquiv,
    LinearEquiv.apply_symm_apply]

end Canon.FiniteType
