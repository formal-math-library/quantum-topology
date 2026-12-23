import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DoubleSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.KinkEdges

/-!
# Saddles about a surface that caps two pairs of crossings

Let a surface join the marks of two crossings at each of its ends to each other and no end to the
other. Between two saddles from an oriented state into its lower end and two out of its upper end
into one, a seam closes below and one above, and the true degree is its own less eight.

## Main results

* `ClarkMorrisonWalker.seamedColour_cappedPair_stack`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Function Sum DisorientedSurface

variable {D D' : LinkDiagram} {k : PointColouring D} {k' : PointColouring D'}
  {O E N : Finset (Fin D.numCrossings)} {N' T O' : Finset (Fin D'.numCrossings)}
  {a c : Fin D.numCrossings} {a' c' : Fin D'.numCrossings}

/-- **Two saddles below and two above** a surface of true degree eight that caps the marks of two
crossings at each end: the value is the product of the signs of the two seams closed. -/
theorem seamedColour_cappedPair_stack
    {G : DisorientedSurface (disorientedSmoothing D N) (disorientedSmoothing D' N')}
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hne : ∀ x, x = a ∨ x = c → k (inl (x, 0)) ≠ k (inl (x, 2)))
    (hne' : ∀ x, x = a' ∨ x = c' → k' (inl (x, 0)) ≠ k' (inl (x, 2)))
    (hac : a ≠ c) (hac' : a' ≠ c')
    [IsEmpty (StateMark D O)] [IsEmpty (StateMark D' O')]
    (hO : ∀ x, ¬IsDisorientedAt D O x) (hE : ∀ x, IsDisorientedAt D E x ↔ x = a)
    (hN : ∀ x, IsDisorientedAt D N x ↔ x = a ∨ x = c)
    (hN' : ∀ x, IsDisorientedAt D' N' x ↔ x = a' ∨ x = c')
    (hT : ∀ x, IsDisorientedAt D' T x ↔ x = c') (hO' : ∀ x, ¬IsDisorientedAt D' O' x)
    (hG : G.HasWeight (stateColour k N) (stateColour k' N') 1 8) (hGu : G.IsUndotted)
    (hGs : G.SpansFromBelow)
    (hlow : ∀ t, G.mate (inl (⟨a, (hN a).2 (.inl rfl)⟩, t)) =
      inl (⟨c, (hN c).2 (.inr rfl)⟩, !t))
    (hupp : ∀ t, G.mate (inr (⟨a', (hN' a').2 (.inl rfl)⟩, t)) =
      inr (⟨c', (hN' c').2 (.inr rfl)⟩, !t)) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
    ((((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E N) (samePoint D))).stack G).stack
      ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) N' T) (samePoint D')).stack
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T O')
            (samePoint D')))).seamedColour
        (fun s => stateColour k O (inl s)) (fun s => stateColour k' O' (inl s)) =
      markSign k ((hE a).2 rfl) * markSign k' ((hT c').2 rfl) := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  have : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
  set f₁ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)
  set f₂ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E N) (samePoint D)
  set g₁ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) N' T) (samePoint D')
  set g₂ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T O') (samePoint D')
  set X := (f₁.stack f₂).stack G
  set Y := g₁.stack g₂
  -- the saddles
  have w₁ : f₁.HasWeight (stateColour k O) (stateColour k E) 1 (-2) :=
    hasWeight_saddle_of_ne hk (fun x hx => hne x (.inl ((hE x).1 (hx.resolve_left (hO x)))))
      (c := a) fun x => by simp [hO x, hE]
  have w₂ : f₂.HasWeight (stateColour k E) (stateColour k N) 1 (-2) :=
    hasWeight_saddle_of_ne hk
      (fun x hx => hne x (hx.elim (fun h => .inl ((hE x).1 h)) (hN x).1)) (c := c) fun x => by
      rw [hE, hN]
      rcases em (x = c) with rfl | hx <;> simp_all [hac.symm]
  have v₁ : g₁.HasWeight (stateColour k' N') (stateColour k' T) 1 (-2) :=
    hasWeight_saddle_of_ne hk'
      (fun x hx => hne' x (hx.elim (hN' x).1 fun h => .inr ((hT x).1 h))) (c := a') fun x => by
      rw [hN', hT]
      rcases em (x = a') with rfl | hx <;> simp_all
  have v₂ : g₂.HasWeight (stateColour k' T) (stateColour k' O') 1 (-2) :=
    hasWeight_saddle_of_ne hk' (fun x hx => hne' x (.inr ((hT x).1 (hx.resolve_right (hO' x)))))
      (c := c') fun x => by simp [hO' x, hT]
  have sX : X.SpansFromBelow := (spansFromBelow_saddle.stack spansFromBelow_saddle).stack hGs
  have sY : Y.SpansFromBelow := spansFromBelow_saddle.stack spansFromBelow_saddle
  -- below: the seams at the lower end close to one
  have capL : (f₁.stack f₂).IsCapped := isCapped_crossingMate.stack
  have wL : (f₁.stack f₂).HasWeight (stateColour k O) (stateColour k N) 1 (-4) := by
    have h := w₁.stack_crossings isCapped_crossingMate w₂
      (spansFromBelow_saddle.stack spansFromBelow_saddle).spans
    rw [Finset.filter_eq_empty_iff.2 (fun r _ e => e.2 ((hN r.1.1).2 (.inl ((hE r.1.1).1 r.1.2)))),
      Finset.prod_empty, one_mul, one_mul] at h
    exact h
  have hlow' : ∀ t, G.mate (inl (⟨c, (hN c).2 (.inr rfl)⟩, t)) =
      inl (⟨a, (hN a).2 (.inl rfl)⟩, !t) := fun t => by
    have e := congrArg G.mate (hlow (!t))
    rw [G.mate_mate, Bool.not_not] at e
    exact e.symm
  let Φ : (f₁.stack f₂).StackedSeam G → Bool := Quot.lift
    (Sum.elim (fun _ => true) fun z => decide (∃ m, G.seamOf (inl m) = z)) (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact (decide_eq_true ⟨m, rfl⟩).symm)
  have hΦ : ∀ m, G.seamOf (inr m) ∉ Set.range fun n => G.seamOf (inl n) := by
    rintro ⟨⟨x, hx⟩, t⟩ ⟨⟨⟨y, hy⟩, s⟩, e⟩
    rcases G.seamOf_eq_iff.1 e with e | e
    · exact Sum.inl_ne_inr e
    · rcases (hN' x).1 hx with rfl | rfl
      · exact Sum.inl_ne_inr (e.trans (hupp t))
      · have e' := congrArg G.mate (hupp (!t))
        rw [G.mate_mate, Bool.not_not] at e'
        exact Sum.inl_ne_inr (e.trans e'.symm)
  have wX : X.HasWeight (stateColour k O) (stateColour k' N') (markSign k ((hE a).2 rfl)) 4 := by
    have h := wL.stack hG sX.spans {(⟨a, (hN a).2 (.inl rfl)⟩, true)}
      (fun r _ o => ?_) (fun r hr r' hr' _ =>
        (Finset.mem_singleton.1 hr).trans (Finset.mem_singleton.1 hr').symm) fun m => ?_
    · rw [one_mul, one_mul] at h
      erw [Finset.prod_singleton] at h
      have e : fringeSign (stateColour k N (inr ((⟨a, (hN a).2 (.inl rfl)⟩, true), true))) =
          markSign k ((hE a).2 rfl) := congrArg fringeSign (stateColour_eq hk (liesOn_markSlot _))
      exact Eq.mp (congrArg (fun s => X.HasWeight _ _ s _) e) h
    · rcases o with o | o
      · exact isEmptyElim (α := StateMark D O) o
      · intro e
        refine hΦ o ?_
        exact of_decide_eq_true ((congrArg Φ e).trans rfl)
    · refine .inr ⟨_, Finset.mem_singleton_self _, ?_⟩
      have cap : ∀ y : StateMark D N, stackedSeamAt (f₁.stack f₂) G (inl (inr (y.1, !y.2))) =
          stackedSeamAt (f₁.stack f₂) G (inl (inr y)) := fun y =>
        congrArg (fun z => (Quot.mk _ (inl z) : (f₁.stack f₂).StackedSeam G)) (capL.seamOf_eq y)
      obtain ⟨⟨x, hx⟩, t⟩ := m
      rcases (hN x).1 hx with rfl | rfl
      · cases t
        · exact cap (⟨x, hx⟩, false)
        · rfl
      · have hmove : ∀ s, stackedSeamAt (f₁.stack f₂) G (inl (inr (⟨a, (hN a).2 (.inl rfl)⟩, !s))) =
            stackedSeamAt (f₁.stack f₂) G (inl (inr (⟨x, hx⟩, s))) := fun s =>
          (stackedSeamAt_otherCopy (f₁.stack f₂) G _).symm.trans
            ((stackedSeamAt_mate_upper (hlow' s)).symm.trans
              (stackedSeamAt_otherCopy (f₁.stack f₂) G (inl (inr (⟨x, hx⟩, s)))))
        cases t
        · exact hmove false
        · exact (cap (⟨a, (hN a).2 (.inl rfl)⟩, false)).trans (hmove true)
  -- above: no seam closes in the saddles
  have wY : Y.HasWeight (stateColour k' N') (stateColour k' O') 1 (-4) := by
    have h := v₁.stack v₂ sY.spans ∅ (fun r hr => absurd hr (Finset.notMem_empty r))
      (fun r hr => absurd hr (Finset.notMem_empty r)) fun m => ?_
    · rw [Finset.prod_empty, one_mul, one_mul] at h
      exact h
    · obtain ⟨⟨x, hx⟩, t⟩ := m
      obtain rfl := (hT x).1 hx
      exact .inl ⟨inl (⟨x, (hN' x).2 (.inr rfl)⟩, t),
        stackedSeamAt_lower (crossingMate_inl_of_dis ((hN' x).2 (.inr rfl)) hx t)⟩
  have sW : (X.stack Y).SpansFromBelow := sX.stack sY
  have wW := wX.stack wY sW.spans {(⟨c', (hN' c').2 (.inr rfl)⟩, true)}
    (fun r _ o => o.elim (isEmptyElim (α := StateMark D O)) (isEmptyElim (α := StateMark D' O')))
    (fun r hr r' hr' _ => (Finset.mem_singleton.1 hr).trans (Finset.mem_singleton.1 hr').symm)
    fun m => .inr ⟨_, Finset.mem_singleton_self _, ?_⟩
  swap
  · set at' := fun y : StateMark D' N' => stackedSeamAt X Y (inl (inr y))
    show at' _ = at' m
    have hA : ∀ t, at' (⟨a', (hN' a').2 (.inl rfl)⟩, t) = at' (⟨c', (hN' c').2 (.inr rfl)⟩, !t) :=
      fun t => congrArg (fun z => (Quot.mk _ (inl z) : X.StackedSeam Y))
        (stackedSeamAt_mate_upper (hupp t))
    have hB : ∀ t, at' (⟨a', (hN' a').2 (.inl rfl)⟩, t) = at' (⟨a', (hN' a').2 (.inl rfl)⟩, !t) :=
      fun t => (stackedSeamAt_otherCopy X Y _).symm.trans
        ((congrArg (fun z => (Quot.mk _ (inr z) : X.StackedSeam Y))
          (stackedSeamAt_lower (crossingMate_inl_of_not ((hN' a').2 (.inl rfl))
            (fun e => hac' ((hT a').1 e)) t))).trans
          (stackedSeamAt_otherCopy X Y (inl (inr (⟨a', (hN' a').2 (.inl rfl)⟩, !t)))))
    obtain ⟨⟨x, hx⟩, t⟩ := m
    rcases (hN' x).1 hx with rfl | rfl
    · cases t
      · exact (hA false).symm
      · exact (hA false).symm.trans (hB false)
    · cases t
      · exact ((hA false).symm.trans (hB false)).trans (hA true)
      · rfl
  erw [Finset.prod_singleton] at wW
  have e : fringeSign (stateColour k' N' (inr ((⟨c', (hN' c').2 (.inr rfl)⟩, true), true))) =
      markSign k' ((hT c').2 rfl) := congrArg fringeSign (stateColour_eq hk' (liesOn_markSlot _))
  obtain ⟨n, hn, hv⟩ := wW.seamedColour_eq
    (((((isUndotted_ofLinks _ _).stack (isUndotted_ofLinks _ _)).stack hGu)).stack
      ((isUndotted_ofLinks _ _).stack (isUndotted_ofLinks _ _))) sW.spans
  obtain rfl : n = 0 := by omega
  refine hv.trans ?_
  rw [zpow_zero, mul_one, mul_one]
  exact congrArg _ e

end Canon.ClarkMorrisonWalker

end
