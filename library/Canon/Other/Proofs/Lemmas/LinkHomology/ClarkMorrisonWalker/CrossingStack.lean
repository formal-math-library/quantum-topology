import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateCylinder

/-!
# Stacks of surfaces with seams at the crossings

When seams follow bijections of crossings and no crossing changes its resolution twice, the seams
of a stack follow the composite bijection and each has an end.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface CategoryTheory

variable {D D' D'' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {B'' : Finset (Fin D''.numCrossings)}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {τ : Fin D'.numCrossings ≃ Fin D''.numCrossings}

/-- The seams of a surface given by a pairing join the paired marks. -/
theorem mate_stateSurface
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) (m : StateMark D B ⊕ StateMark D' B') :
    (stateSurface h join).mate m = mate m := by
  have hne : mate m ≠ m := fun e => by
    have := h.2 m
    rw [e] at this
    revert this
    cases isEntry (disorientedSmoothing D B) (disorientedSmoothing D' B') m <;> decide
  exact (((stateSurface h join).seamOf_eq_iff).1 (h.seamOf_mate m)).resolve_left hne |>.symm

theorem crossingMate_inl_of_dis {c : Fin D.numCrossings} (hc : IsDisorientedAt D B c)
    (hd : IsDisorientedAt D' B' (σ c)) (t : Bool) :
    crossingMate σ B B' (inl (⟨c, hc⟩, t)) = inr (⟨σ c, hd⟩, t) :=
  dif_pos hd

theorem crossingMate_inl_of_not {c : Fin D.numCrossings} (hc : IsDisorientedAt D B c)
    (hd : ¬IsDisorientedAt D' B' (σ c)) (t : Bool) :
    crossingMate σ B B' (inl (⟨c, hc⟩, t)) = inl (⟨c, hc⟩, !t) :=
  dif_neg hd

theorem crossingMate_inr_of_dis {c : Fin D.numCrossings} (hc : IsDisorientedAt D' B' (σ c))
    (hd : IsDisorientedAt D B c) (t : Bool) :
    crossingMate σ B B' (inr (⟨σ c, hc⟩, t)) = inl (⟨c, hd⟩, t) := by
  simp [crossingMate, hd]

theorem crossingMate_inr_of_not {c : Fin D.numCrossings} (hc : IsDisorientedAt D' B' (σ c))
    (hd : ¬IsDisorientedAt D B c) (t : Bool) :
    crossingMate σ B B' (inr (⟨σ c, hc⟩, t)) = inr (⟨σ c, hc⟩, !t) := by
  simp [crossingMate, hd]

variable {join : EndPoint D D' → EndPoint D D' → Prop}
  {join' : EndPoint D' D'' → EndPoint D' D'' → Prop}

/-- The seam of a stack goes on along a seam of the lower surface. -/
theorem stackedSeamAt_lower {a b : StateMark D B ⊕ StateMark D' B'}
    (h : crossingMate σ B B' a = b) :
    stackedSeamAt (stateSurface (isSeamPairing_crossingMate σ B B') join)
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inl a) =
    stackedSeamAt (stateSurface (isSeamPairing_crossingMate σ B B') join)
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inl b) :=
  (stackedSeamAt_stackMate (stateSurface (isSeamPairing_crossingMate σ B B') join)
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inl a)).symm.trans
    (congrArg (fun x => stackedSeamAt (stateSurface (isSeamPairing_crossingMate σ B B') join)
        (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inl x))
      ((mate_stateSurface (isSeamPairing_crossingMate σ B B') join a).trans h))

/-- The seam of a stack goes on along a seam of the upper surface. -/
theorem stackedSeamAt_upper {a b : StateMark D' B' ⊕ StateMark D'' B''}
    (h : crossingMate τ B' B'' a = b) :
    stackedSeamAt (stateSurface (isSeamPairing_crossingMate σ B B') join)
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inr a) =
    stackedSeamAt (stateSurface (isSeamPairing_crossingMate σ B B') join)
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inr b) :=
  (stackedSeamAt_stackMate (stateSurface (isSeamPairing_crossingMate σ B B') join)
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inr a)).symm.trans
    (congrArg (fun x => stackedSeamAt (stateSurface (isSeamPairing_crossingMate σ B B') join)
        (stateSurface (isSeamPairing_crossingMate τ B' B'') join') (inr x))
      ((mate_stateSurface (isSeamPairing_crossingMate τ B' B'') join' a).trans h))

/-- No crossing changes its resolution twice. -/
def ChangesOnce (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (τ : Fin D'.numCrossings ≃ Fin D''.numCrossings) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) (B'' : Finset (Fin D''.numCrossings)) : Prop :=
  ∀ c, (IsDisorientedAt D B c ↔ IsDisorientedAt D' B' (σ c)) ∨
    (IsDisorientedAt D' B' (σ c) ↔ IsDisorientedAt D'' B'' (τ (σ c)))

variable (hmid : ChangesOnce σ τ B B' B'')
include hmid

/-- Every seam of the stack has an end. -/
theorem surjective_stackedSeamOf_stateSurface :
    Surjective (stackedSeamOf (stateSurface (isSeamPairing_crossingMate σ B B') join)
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join')) := by
  set f := stateSurface (isSeamPairing_crossingMate σ B B') join
  set g := stateSurface (isSeamPairing_crossingMate τ B' B'') join'
  have middle : ∀ m : StateMark D' B',
      ∃ o, stackedSeamAt f g (inl (inr m)) = stackedSeamOf f g o := by
    rintro ⟨⟨c', hc'⟩, t⟩
    obtain ⟨c, rfl⟩ := σ.surjective c'
    rcases (hmid c).imp (fun h => h.2 hc') (fun h => h.1 hc') with hB | hB
    · exact ⟨inl (⟨c, hB⟩, t), stackedSeamAt_lower (crossingMate_inr_of_dis hc' hB t)⟩
    · exact ⟨inr (⟨τ (σ c), hB⟩, t), (stackedSeamAt_otherCopy f g _).symm.trans
        (stackedSeamAt_upper (crossingMate_inl_of_dis hc' hB t))⟩
  have key : ∀ x, ∃ o, stackedSeamAt f g x = stackedSeamOf f g o := by
    rintro ((m | m) | (m | m))
    · exact ⟨inl m, rfl⟩
    · exact middle m
    · obtain ⟨o, ho⟩ := middle m
      exact ⟨o, (stackedSeamAt_otherCopy f g (inl (inr m))).trans ho⟩
    · exact ⟨inr m, rfl⟩
  intro z
  induction z using Quot.ind with | mk z => ?_
  rcases z with z | z
  · obtain ⟨o, ho⟩ := key (inl z.1)
    exact ⟨o, ho.symm.trans (congrArg (fun z => Quot.mk _ (inl z))
      (((isSeamPairing_crossingMate σ B B').seamOf_eq_iff z.1 z).2 (.inl rfl)))⟩
  · obtain ⟨o, ho⟩ := key (inr z.1)
    exact ⟨o, ho.symm.trans (congrArg (fun z => Quot.mk _ (inr z))
      (((isSeamPairing_crossingMate τ B' B'').seamOf_eq_iff z.1 z).2 (.inl rfl)))⟩

/-- The seams of the stack follow the composite bijection. -/
theorem mate_stack_stateSurface (m : StateMark D B ⊕ StateMark D'' B'') :
    ((stateSurface (isSeamPairing_crossingMate σ B B') join).stack
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join')).mate m =
      crossingMate (σ.trans τ) B B'' m := by
  set f := stateSurface (isSeamPairing_crossingMate σ B B') join
  set g := stateSurface (isSeamPairing_crossingMate τ B' B'') join'
  have copy : ∀ n : StateMark D' B',
      stackedSeamAt f g (inl (inr n)) = stackedSeamAt f g (inr (inl n)) := fun n =>
    (stackedSeamAt_otherCopy f g (inl (inr n))).symm
  -- the seam from a mark reaches its partner
  have lower : ∀ n : StateMark D B, stackedSeamOf f g (inl n) =
      stackedSeamOf f g (crossingMate (σ.trans τ) B B'' (inl n)) := by
    rintro ⟨⟨c, hc⟩, t⟩
    by_cases h₁ : IsDisorientedAt D' B' (σ c)
    · have e₁ : stackedSeamOf f g (inl (⟨c, hc⟩, t)) =
          stackedSeamAt f g (inr (inl (⟨σ c, h₁⟩, t))) :=
        (stackedSeamAt_lower (crossingMate_inl_of_dis hc h₁ t)).trans (copy _)
      refine e₁.trans ?_
      by_cases h₂ : IsDisorientedAt D'' B'' (τ (σ c))
      · exact (stackedSeamAt_upper (crossingMate_inl_of_dis h₁ h₂ t)).trans (congrArg
          (stackedSeamOf f g) (crossingMate_inl_of_dis (σ := σ.trans τ) hc h₂ t).symm)
      · exact (stackedSeamAt_upper (crossingMate_inl_of_not h₁ h₂ t)).trans ((copy _).symm.trans
          ((stackedSeamAt_lower (crossingMate_inr_of_dis h₁ hc (!t))).trans (congrArg
            (stackedSeamOf f g) (crossingMate_inl_of_not (σ := σ.trans τ) hc h₂ t).symm)))
    · by_cases h₂ : IsDisorientedAt D'' B'' (τ (σ c))
      · exact ((hmid c).elim (fun h => h₁ (h.1 hc)) fun h => h₁ (h.2 h₂)).elim
      · exact (stackedSeamAt_lower (crossingMate_inl_of_not hc h₁ t)).trans (congrArg
          (stackedSeamOf f g) (crossingMate_inl_of_not (σ := σ.trans τ) hc h₂ t).symm)
  have upper : ∀ n : StateMark D'' B'', stackedSeamOf f g (inr n) =
      stackedSeamOf f g (crossingMate (σ.trans τ) B B'' (inr n)) := by
    rintro ⟨⟨c'', hc⟩, t⟩
    obtain ⟨c', rfl⟩ := τ.surjective c''
    obtain ⟨c, rfl⟩ := σ.surjective c'
    by_cases h₁ : IsDisorientedAt D' B' (σ c)
    · have e₁ : stackedSeamOf f g (inr (⟨τ (σ c), hc⟩, t)) =
          stackedSeamAt f g (inl (inr (⟨σ c, h₁⟩, t))) :=
        (stackedSeamAt_upper (crossingMate_inr_of_dis hc h₁ t)).trans (copy _).symm
      refine e₁.trans ?_
      by_cases h₀ : IsDisorientedAt D B c
      · exact (stackedSeamAt_lower (crossingMate_inr_of_dis h₁ h₀ t)).trans (congrArg
          (stackedSeamOf f g) (crossingMate_inr_of_dis (σ := σ.trans τ) hc h₀ t).symm)
      · exact (stackedSeamAt_lower (crossingMate_inr_of_not h₁ h₀ t)).trans ((copy _).trans
          ((stackedSeamAt_upper (crossingMate_inl_of_dis h₁ hc (!t))).trans (congrArg
            (stackedSeamOf f g) (crossingMate_inr_of_not (σ := σ.trans τ) hc h₀ t).symm)))
    · by_cases h₀ : IsDisorientedAt D B c
      · exact ((hmid c).elim (fun h => h₁ (h.1 h₀)) fun h => h₁ (h.2 hc)).elim
      · exact (stackedSeamAt_upper (crossingMate_inr_of_not hc h₁ t)).trans (congrArg
          (stackedSeamOf f g) (crossingMate_inr_of_not (σ := σ.trans τ) hc h₀ t).symm)
  have hseam : stackedSeamOf f g (crossingMate (σ.trans τ) B B'' m) = stackedSeamOf f g m := by
    rcases m with n | n
    exacts [(lower n).symm, (upper n).symm]
  have hne : crossingMate (σ.trans τ) B B'' m ≠ m := fun e => by
    have := (isSeamPairing_crossingMate (σ.trans τ) B B'').2 m
    rw [e] at this
    revert this
    cases isEntry (disorientedSmoothing D B) (disorientedSmoothing D'' B'') m <;> decide
  exact ((((f.stack g).seamOf_eq_iff).1 hseam).resolve_left hne).symm

omit hmid in
/-- Surfaces that agree on marks in pairing them have the same seams at their ends. -/
theorem seamOf_iff_of_mate {S T : DisorientedSmoothing} {Y Y' : DisorientedSurface S T}
    (h : ∀ m, Y.mate m = Y'.mate m) (m m' : S.Mark ⊕ T.Mark) :
    Y.seamOf m = Y.seamOf m' ↔ Y'.seamOf m = Y'.seamOf m' := by
  rw [Y.seamOf_eq_iff, Y'.seamOf_eq_iff, h]

variable {E : Type} [Fintype E] {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)}
  {r : E → Option (MarkedPoint D''.toUnorientedDiagram)} {j j' : Setoid E} {w w' : E → ℤ}

/-- Surfaces with seams at the crossings stack on common points. -/
theorem isPointSurface_stack_stateSurface
    (hf : IsPointSurface (stateSurface (isSeamPairing_crossingMate σ B B') join) p q j w)
    (hg : IsPointSurface (stateSurface (isSeamPairing_crossingMate τ B' B'') join') q r j' w')
    (hq : ∀ e, q e = none →
      (p e = none ∧ ∀ e', j e e' → e' = e) ∨ (r e = none ∧ ∀ e', j' e e' → e' = e))
    (hout : ∀ e, q e ≠ none → ∃ e', (j ⊔ j') e e' ∧ (p e' ≠ none ∨ r e' ≠ none)) :
    IsPointSurface ((stateSurface (isSeamPairing_crossingMate σ B B') join).stack
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join')) p r (j ⊔ j') (w + w') :=
  hf.stack hg (surjective_stackedSeamOf_stateSurface hmid) hq hout

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A composite of such surfaces is the surface along the composite bijection with the same
points, classes and weights. -/
theorem stateHom_comp_eq_single {join'' : EndPoint D D'' → EndPoint D D'' → Prop}
    (hst : IsPointSurface ((stateSurface (isSeamPairing_crossingMate σ B B') join).stack
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join')) p r j w)
    {ρ : Fin D.numCrossings ≃ Fin D''.numCrossings} (hρ : σ.trans τ = ρ)
    (hh : IsPointSurface (stateSurface (isSeamPairing_crossingMate ρ B B'') join'') p r j' w')
    (hj : j = j') (hw : w = w') :
    stateHom R ω (isSeamPairing_crossingMate σ B B') join ≫
        stateHom R ω (isSeamPairing_crossingMate τ B' B'') join' =
      stateHom R ω (isSeamPairing_crossingMate ρ B B'') join'' := by
  subst hρ
  refine Subtype.ext ((DisorientedLocalCob.ofSurface_comp _ _).trans ?_)
  refine congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2
      (hst.isHomeomorphic hh hj hw (seamOf_iff_of_mate ?_)))
  exact fun m => (mate_stack_stateSurface hmid m).trans (mate_stateSurface _ _ m).symm

omit hmid in
/-- Two composites of such surfaces with the same composite bijection, points, classes and weights
are equal. -/
theorem stateHom_comp_eq_comp {D₁ : LinkDiagram} {B₁ : Finset (Fin D₁.numCrossings)}
    {σ' : Fin D.numCrossings ≃ Fin D₁.numCrossings}
    {τ' : Fin D₁.numCrossings ≃ Fin D''.numCrossings}
    {join₁ : EndPoint D D₁ → EndPoint D D₁ → Prop}
    {join₂ : EndPoint D₁ D'' → EndPoint D₁ D'' → Prop}
    (hmid : ChangesOnce σ τ B B' B'') (hmid' : ChangesOnce σ' τ' B B₁ B'')
    (hst : IsPointSurface ((stateSurface (isSeamPairing_crossingMate σ B B') join).stack
      (stateSurface (isSeamPairing_crossingMate τ B' B'') join')) p r j w)
    (hst' : IsPointSurface ((stateSurface (isSeamPairing_crossingMate σ' B B₁) join₁).stack
      (stateSurface (isSeamPairing_crossingMate τ' B₁ B'') join₂)) p r j' w')
    (hστ : σ.trans τ = σ'.trans τ') (hj : j = j') (hw : w = w') :
    stateHom R ω (isSeamPairing_crossingMate σ B B') join ≫
        stateHom R ω (isSeamPairing_crossingMate τ B' B'') join' =
      stateHom R ω (isSeamPairing_crossingMate σ' B B₁) join₁ ≫
        stateHom R ω (isSeamPairing_crossingMate τ' B₁ B'') join₂ := by
  refine Subtype.ext ((DisorientedLocalCob.ofSurface_comp _ _).trans
    (Eq.trans ?_ (DisorientedLocalCob.ofSurface_comp _ _).symm))
  refine congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2
      (hst.isHomeomorphic hst' hj hw (seamOf_iff_of_mate ?_)))
  exact fun m => ((mate_stack_stateSurface hmid m).trans
    (congrArg (fun ρ => crossingMate ρ B B'' m) hστ)).trans (mate_stack_stateSurface hmid' m).symm

end Canon.ClarkMorrisonWalker
