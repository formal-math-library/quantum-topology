import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DoubleSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.JoinedColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StackValues
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces

/-!
# Relations between saddles

Let `E` be disoriented at one crossing and `O` at none. Between the saddle from `O` to `E` and
saddles to an end without marks, relations between morphisms out of `E` become relations between
values at the colours of the circles: a saddle and the saddle back keep the colours, and saddles
at crossings with equal colours on the two sides are worth nothing.

## Main results

* `ClarkMorrisonWalker.scalar_eq_of_bigon`, `ClarkMorrisonWalker.scalar_mul_eq_of_row`,
  `ClarkMorrisonWalker.values_of_chain`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open Sum DisorientedSurface

section
variable {X E S E' O A Z : UndottedDisorientedCob GaussianInt gaussianUnitI}
  [IsEmpty X.smoothing.Mark] [IsEmpty O.smoothing.Mark] [IsEmpty Z.smoothing.Mark]
  {q₁ : X ⟶ E} {q₂ : E ⟶ S} {q₃ : S ⟶ O} {p₂ : E ⟶ O} {q₄ : O ⟶ A} {q₅ : A ⟶ Z}

/-- The values of a relation between composites through a markless diagram. -/
theorem homColour_eq_neg_of_smul_eq_neg {r : GaussianInt}
    (eq : r • (q₂ ≫ q₃ ≫ q₄) = -(p₂ ≫ q₄)) (x : X.smoothing.Circle → Bool)
    (z : Z.smoothing.Circle → Bool) :
    GaussianInt.toComplex r *
        ∑ y, homColour x y (q₁ ≫ q₂ ≫ q₃) * homColour y z (q₄ ≫ q₅) =
      -∑ y, homColour x y (q₁ ≫ p₂) * homColour y z (q₄ ≫ q₅) := by
  have v := congrArg (fun q => homColour x z (q₁ ≫ q ≫ q₅)) eq
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.neg_comp, Preadditive.comp_neg,
    homColour_smul, map_neg] at v
  rw [← homColour_comp, ← homColour_comp]
  simp only [Category.assoc] at v ⊢
  exact v

/-- A scalar in the middle comes out. -/
theorem homColour_comp_smul_comp (c : GaussianInt) (f : X ⟶ E) (g : E ⟶ S) (q : S ⟶ Z)
    (x : X.smoothing.Circle → Bool) (z : Z.smoothing.Circle → Bool) :
    homColour x z (f ≫ (c • g) ≫ q) = GaussianInt.toComplex c * homColour x z ((f ≫ g) ≫ q) := by
  rw [Linear.smul_comp, Linear.comp_smul, homColour_smul, Category.assoc]

/-- A scalar at the end comes out. -/
theorem homColour_comp_comp_smul (c : GaussianInt) (f : X ⟶ E) (g : S ⟶ Z) (q : E ⟶ S)
    (x : X.smoothing.Circle → Bool) (z : Z.smoothing.Circle → Bool) :
    homColour x z (f ≫ q ≫ (c • g)) = GaussianInt.toComplex c * homColour x z ((f ≫ q) ≫ g) := by
  rw [Linear.comp_smul, Linear.comp_smul, homColour_smul, Category.assoc]

variable {R₁ R₂ : E ⟶ Z} {q : S ⟶ Z} {p : O ⟶ Z}

/-- The values of a chain rule whose further terms have value zero. -/
theorem homColour_eq_of_chain {r c : GaussianInt}
    (eq : p₂ ≫ p + r • (q₂ ≫ q₃ ≫ p) = c • (q₂ ≫ q) + R₁ - R₂) (x : X.smoothing.Circle → Bool)
    (z : Z.smoothing.Circle → Bool) (h₁ : homColour x z (q₁ ≫ R₁) = 0)
    (h₂ : homColour x z (q₁ ≫ R₂) = 0) :
    (∑ y, homColour x y (q₁ ≫ p₂) * homColour y z p) +
        GaussianInt.toComplex r * ∑ y, homColour x y (q₁ ≫ q₂ ≫ q₃) * homColour y z p =
      GaussianInt.toComplex c * homColour x z (q₁ ≫ q₂ ≫ q) := by
  have v := congrArg (fun w => homColour x z (q₁ ≫ w)) eq
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Linear.comp_smul, map_add, map_sub,
    homColour_smul, h₁, h₂, add_zero, sub_zero] at v
  rw [← homColour_comp, ← homColour_comp]
  simp only [Category.assoc] at v ⊢
  exact v

variable {P Q : UndottedDisorientedCob GaussianInt gaussianUnitI} {a₁ : E ⟶ P} {a₂ : P ⟶ Q}
  {a₃ : Q ⟶ A}

/-- The values of a relation between composites, one through a markless diagram. -/
theorem homColour_eq_of_smul_eq {c : GaussianInt}
    (eq : c • (q₂ ≫ q₃ ≫ q₄) = a₁ ≫ a₂ ≫ a₃) (x : X.smoothing.Circle → Bool)
    (z : Z.smoothing.Circle → Bool) :
    GaussianInt.toComplex c *
        ∑ y, homColour x y (q₁ ≫ q₂ ≫ q₃) * homColour y z (q₄ ≫ q₅) =
      homColour x z ((q₁ ≫ a₁ ≫ a₂) ≫ a₃ ≫ q₅) := by
  have v := congrArg (fun q => homColour x z (q₁ ≫ q ≫ q₅)) eq
  simp only [Linear.smul_comp, Linear.comp_smul, homColour_smul] at v
  rw [← homColour_comp]
  simp only [Category.assoc] at v ⊢
  exact v

end

section
variable {X Y Y' Z : UndottedDisorientedCob GaussianInt gaussianUnitI} [IsEmpty X.smoothing.Mark]
  [IsEmpty Z.smoothing.Mark]

/-- The value of a composite of two surfaces. -/
theorem homColour_ofSurface_comp₂ {f : DisorientedSurface X.smoothing Y.smoothing}
    {g : DisorientedSurface Y.smoothing Z.smoothing} (hf : f.IsUndotted) (hg : g.IsUndotted)
    (x : X.smoothing.Circle → Bool) (z : Z.smoothing.Circle → Bool) :
    homColour x z (UndottedDisorientedCob.ofSurface f hf ≫ UndottedDisorientedCob.ofSurface g hg) =
      (f.stack g).seamedColour x z := by
  rw [ofSurface_comp_ofSurface, homColour_ofSurface]

/-- The value of a composite of three surfaces. -/
theorem homColour_ofSurface_comp₃ {f : DisorientedSurface X.smoothing Y.smoothing}
    {g : DisorientedSurface Y.smoothing Y'.smoothing}
    {k : DisorientedSurface Y'.smoothing Z.smoothing} (hf : f.IsUndotted) (hg : g.IsUndotted)
    (hk : k.IsUndotted) (x : X.smoothing.Circle → Bool) (z : Z.smoothing.Circle → Bool) :
    homColour x z (UndottedDisorientedCob.ofSurface f hf ≫ UndottedDisorientedCob.ofSurface g hg ≫
        UndottedDisorientedCob.ofSurface k hk) = ((f.stack g).stack k).seamedColour x z := by
  rw [← Category.assoc, ofSurface_comp_ofSurface, ofSurface_comp_ofSurface, homColour_ofSurface]

variable {P Q : UndottedDisorientedCob GaussianInt gaussianUnitI}
  {f : DisorientedSurface X.smoothing Y.smoothing}
  {g : DisorientedSurface Y.smoothing Y'.smoothing}
  {k : DisorientedSurface Y'.smoothing P.smoothing}
  {m : DisorientedSurface P.smoothing Q.smoothing}
  {n : DisorientedSurface Q.smoothing Z.smoothing}

/-- The value of a composite of five surfaces. -/
theorem homColour_ofSurface_comp₅ (hf : f.IsUndotted) (hg : g.IsUndotted) (hk : k.IsUndotted)
    (hm : m.IsUndotted) (hn : n.IsUndotted) (x : X.smoothing.Circle → Bool)
    (z : Z.smoothing.Circle → Bool) :
    homColour x z ((UndottedDisorientedCob.ofSurface f hf ≫ UndottedDisorientedCob.ofSurface g hg ≫
        UndottedDisorientedCob.ofSurface k hk) ≫ UndottedDisorientedCob.ofSurface m hm ≫
        UndottedDisorientedCob.ofSurface n hn) =
      (((f.stack g).stack k).stack (m.stack n)).seamedColour x z := by
  rw [← Category.assoc (UndottedDisorientedCob.ofSurface f hf), ofSurface_comp_ofSurface,
    ofSurface_comp_ofSurface, ofSurface_comp_ofSurface, ofSurface_comp_ofSurface,
    homColour_ofSurface]

end

variable {D D' : LinkDiagram} {O E S AO X : Finset (Fin D.numCrossings)} {k : PointColouring D}
  {a b z : Fin D.numCrossings}

/-- No colours extend false ones past a saddle to a state with a mark. -/
theorem not_isColouredBy_saddle_upper {cS cT} (m : StateMark D X)
    (he : ∀ t e, LiesOn D E (inl (markSlot D X m t)) e → cS e = false) :
    ¬(stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E X) (samePoint D)).IsColouredBy
      cS cT :=
  not_isColouredBy_of_joined_upper m (P := fun t => inl (markSlot D X m t))
    (fun _ => ⟨_, rfl, rfl⟩) (a := fun _ => (exists_liesOn E _).choose)
    (fun _ => (exists_liesOn E _).choose_spec)
    ((he true _ (exists_liesOn E _).choose_spec).trans
      (he false _ (exists_liesOn E _).choose_spec).symm)

/-- No colours extend false ones back past a saddle from a state with a mark. -/
theorem not_isColouredBy_saddle_lower {cS cT} (m : StateMark D X)
    (he : ∀ t e, LiesOn D E (inl (markSlot D X m t)) e → cT e = false) :
    ¬(stateSurface (isSeamPairing_crossingMate (Equiv.refl _) X E) (samePoint D)).IsColouredBy
      cS cT :=
  not_isColouredBy_of_joined_lower m (Q := fun t => inl (markSlot D X m t))
    (fun _ => ⟨_, rfl, rfl⟩) (a := fun _ => (exists_liesOn E _).choose)
    (fun _ => (exists_liesOn E _).choose_spec)
    ((he true _ (exists_liesOn E _).choose_spec).trans
      (he false _ (exists_liesOn E _).choose_spec).symm)

variable (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
  [IsEmpty (StateMark D O)] (hO : ∀ x, ¬IsDisorientedAt D O x)

include hk hO

/-- **A saddle and the saddle back** have value zero between colours and others. -/
theorem seamedColour_saddle_stack_saddle_eq_zero (hne : k (inl (a, 0)) ≠ k (inl (a, 2)))
    (hAO : ∀ x, IsDisorientedAt D AO x ↔ x = a)
    {y : (disorientedSmoothing D O).Circle → Bool} (hy : y ≠ fun s => stateColour k O (inl s)) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O AO) (samePoint D)).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) AO O) (samePoint D))).seamedColour
        (fun s => stateColour k O (inl s)) y = 0 := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  have hd : ∀ x, (IsDisorientedAt D O x ↔ IsDisorientedAt D AO x) ↔ x ≠ a := fun x => by
    simp [hO x, hAO]
  have hne' : ∀ x, IsDisorientedAt D O x ∨ IsDisorientedAt D AO x →
      k (inl (x, 0)) ≠ k (inl (x, 2)) := fun x hx => by
    obtain rfl := (hAO x).1 (hx.resolve_left (hO x))
    exact hne
  exact seamedColour_stack_eq_zero_of_ne (cS := stateColour k O)
    (cU := stateColour k O) (hasWeight_saddle_of_ne hk hne' hd).isColouredBy
    (hasWeight_saddle_of_ne hk (fun x hx => hne' x hx.symm)
      fun x => iff_comm.trans (hd x)).isColouredBy spansFromBelow_saddle spansFromBelow_saddle hy

omit hk hO in
/-- A saddle to a disoriented crossing and the saddle back have value zero from the false
colours. -/
theorem seamedColour_saddle_stack_saddle_false (hAO : IsDisorientedAt D AO a)
    (y : (disorientedSmoothing D O).Circle → Bool) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O AO) (samePoint D)).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) AO O) (samePoint D))).seamedColour
        (fun _ => false) y = 0 := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  by_contra h₀
  obtain ⟨cM, h₁, -⟩ := exists_isColouredBy_of_ne_zero h₀
  refine not_isColouredBy_saddle_upper (⟨a, hAO⟩, true) (fun t e _ => ?_) h₁
  rcases e with e | e
  · rfl
  · exact isEmptyElim e.1

/-- The bigon between saddles gives the value of the retraction at the colours. -/
theorem scalar_eq_of_bigon (hne : k (inl (a, 0)) ≠ k (inl (a, 2)))
    (hne' : k (inl (b, 0)) ≠ k (inl (b, 2))) (hE : ∀ x, IsDisorientedAt D E x ↔ x = b)
    (hAO : ∀ x, IsDisorientedAt D AO x ↔ x = a)
    {f : DisorientedSurface (disorientedSmoothing D S) (disorientedSmoothing D O)}
    {hf : f.IsUndotted} {r : GaussianInt}
    (eq : r • (stateHom GaussianInt gaussianUnitI
        (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D) ≫
        UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D S, stateShift D S⟩)
          (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) f hf ≫
        stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) O AO) (samePoint D)) =
      -(stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) E O) (samePoint D) ≫
        stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) O AO) (samePoint D)))
    (hsum : haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
      ∀ V : ((disorientedSmoothing D O).Circle → Bool) → ℂ,
      ∑ y, (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s)) y * V y =
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s))
            (fun s => stateColour k O (inl s)) * V (fun s => stateColour k O (inl s)) +
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s)) (fun _ => false) *
            V fun _ => false) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    GaussianInt.toComplex r *
      (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
        f).seamedColour (fun s => stateColour k O (inl s))
          (fun s => stateColour k O (inl s)) = -(markSign k ((hE b).2 rfl) * -Complex.I) := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  set x := fun s => stateColour k O (inl s)
  set h0 := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)
  set u := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) AO O) (samePoint D)
  have v := homColour_eq_neg_of_smul_eq_neg (q₁ := h0) (q₅ := u) eq x x
  have e₂ : ∀ {X : Finset (Fin D.numCrossings)} (y z : (disorientedSmoothing D O).Circle → Bool),
      homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y z
        (stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) O X) (samePoint D) ≫
          stateHom GaussianInt gaussianUnitI
            (isSeamPairing_crossingMate (Equiv.refl _) X O) (samePoint D)) =
        ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O X) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) X O) (samePoint D))).seamedColour
            y z := fun y z =>
    homColour_ofSurface_comp₂ (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Z := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) y z
  have l := (Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·)
      (homColour_ofSurface_comp₃ (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D E, stateShift D E⟩)
        (Y' := ⟨disorientedSmoothing D S, stateShift D S⟩)
        (Z := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D))
        (g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))
        (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) hf x y)
      (e₂ (X := AO) y x)).trans
    ((hsum _).trans (congrArg₂ (· + ·)
      (congrArg (_ * ·) (seamedColour_saddle_stack_saddle hk hne hO hAO))
      (mul_eq_zero_of_right _ (seamedColour_saddle_stack_saddle_false ((hAO a).2 rfl) x))))
  have rr := (Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (e₂ (X := E) x y)
      (e₂ (X := AO) y x)).trans
    ((Fintype.sum_eq_single x fun y hy => mul_eq_zero_of_left
      (seamedColour_saddle_stack_saddle_eq_zero hk hO hne' hE hy) _).trans (congrArg₂ (· * ·)
        (seamedColour_saddle_stack_saddle hk hne' hO hE)
        (seamedColour_saddle_stack_saddle hk hne hO hAO)))
  replace v := (congrArg (_ * ·) l).symm.trans (v.trans (congrArg Neg.neg rr))
  rw [add_zero] at v
  refine mul_right_cancel₀ (b := markSign k ((hAO a).2 rfl) * -Complex.I) ?_ ?_
  · exact mul_ne_zero (by unfold markSign fringeSign; split <;> norm_num)
      (neg_ne_zero.2 Complex.I_ne_zero)
  · rw [mul_assoc, v, neg_mul]

omit hk hO in
/-- The row between saddles gives the value of the component after the straight state. -/
theorem scalar_mul_eq_of_row {O' T' N' : Finset (Fin D'.numCrossings)}
    {N : Finset (Fin D.numCrossings)} {k' : PointColouring D'} {c : Fin D'.numCrossings}
    (hk' : IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hc : k' (inl (c, 0)) ≠ k' (inl (c, 2))) [IsEmpty (StateMark D' O')]
    (hO' : ∀ x, ¬IsDisorientedAt D' O' x) (hT' : ∀ x, IsDisorientedAt D' T' x ↔ x = c)
    {f₀ : DisorientedSurface (disorientedSmoothing D S) (disorientedSmoothing D' O')}
    {hf₀ : f₀.IsUndotted} {c₀ : GaussianInt} {W : ℂ}
    {G : DisorientedSurface (disorientedSmoothing D N) (disorientedSmoothing D' N')}
    {hG : G.IsUndotted}
    (eq : c₀ • (stateHom GaussianInt gaussianUnitI
        (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D) ≫
        UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D S, stateShift D S⟩)
          (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩) f₀ hf₀ ≫
        stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) O' T') (samePoint D')) =
      stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) E N) (samePoint D) ≫
        UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D N, stateShift D N⟩)
          (Y := ⟨disorientedSmoothing D' N', stateShift D' N'⟩) G hG ≫
        stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) N' T') (samePoint D'))
    (hW : haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
      haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
      ((((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E N) (samePoint D))).stack G).stack
        ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) N' T') (samePoint D')).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T' O')
            (samePoint D')))).seamedColour
          (fun s => stateColour k O (inl s)) (fun s => stateColour k' O' (inl s)) = W)
    (hsum : haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
      haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
      ∀ V : ((disorientedSmoothing D' O').Circle → Bool) → ℂ,
      ∑ y, (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f₀).seamedColour (fun s => stateColour k O (inl s)) y * V y =
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f₀).seamedColour (fun s => stateColour k O (inl s))
            (fun s => stateColour k' O' (inl s)) * V (fun s => stateColour k' O' (inl s)) +
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f₀).seamedColour (fun s => stateColour k O (inl s)) (fun _ => false) *
            V fun _ => false) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
    GaussianInt.toComplex c₀ *
      ((((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
        f₀).seamedColour (fun s => stateColour k O (inl s))
          (fun s => stateColour k' O' (inl s)) * (markSign k' ((hT' c).2 rfl) * -Complex.I)) =
      W := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  have : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
  set x := fun s => stateColour k O (inl s)
  set x' := fun s => stateColour k' O' (inl s)
  set h0 := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)
  set u := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) T' O') (samePoint D')
  have v := homColour_eq_of_smul_eq (q₁ := h0) (q₅ := u) eq x x'
  have l := (Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·)
      (homColour_ofSurface_comp₃ (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D E, stateShift D E⟩)
        (Y' := ⟨disorientedSmoothing D S, stateShift D S⟩)
        (Z := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
        (f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D))
        (g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))
        (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) hf₀ x y)
      (homColour_ofSurface_comp₂ (X := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
        (Y := ⟨disorientedSmoothing D' T', stateShift D' T'⟩)
        (Z := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
        (f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O' T') (samePoint D'))
        (g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T' O') (samePoint D'))
        (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) y x')).trans
    ((hsum _).trans (congrArg₂ (· + ·)
      (congrArg (_ * ·) (seamedColour_saddle_stack_saddle hk' hc hO' hT'))
      (mul_eq_zero_of_right _ (seamedColour_saddle_stack_saddle_false ((hT' c).2 rfl) x'))))
  replace v := (congrArg (_ * ·) l).symm.trans (v.trans ((homColour_ofSurface_comp₅
    (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (Z := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
    (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) hG (isUndotted_ofLinks _ _)
    (isUndotted_ofLinks _ _) x x').trans hW))
  rw [add_zero] at v
  exact v

/-- The chain rule between saddles at the colours and the false ones. -/
theorem values_of_chain {O' : Finset (Fin D'.numCrossings)} [IsEmpty (StateMark D' O')]
    (hne : k (inl (b, 0)) ≠ k (inl (b, 2))) (hE : ∀ x, IsDisorientedAt D E x ↔ x = b)
    {f : DisorientedSurface (disorientedSmoothing D S) (disorientedSmoothing D O)}
    {hf : f.IsUndotted}
    {f₀ : DisorientedSurface (disorientedSmoothing D S) (disorientedSmoothing D' O')}
    {hf₀ : f₀.IsUndotted} {r c₀ : GaussianInt}
    {V : StateHom GaussianInt gaussianUnitI O O'} {R₁ R₂ : StateHom GaussianInt gaussianUnitI E O'}
    (eq : stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) E O) (samePoint D) ≫ V +
        r • (stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D) ≫
          UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D S, stateShift D S⟩)
            (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) f hf ≫ V) =
      c₀ • (stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D) ≫
          UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D S, stateShift D S⟩)
            (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩) f₀ hf₀) + R₁ - R₂)
    (hR₁ : haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
      haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
      homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
        (fun s => stateColour k O (inl s)) (fun _ => false)
        (stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D) ≫ R₁) = 0)
    (hR₂ : haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
      haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
      homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
        (fun s => stateColour k O (inl s)) (fun _ => false)
        (stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D) ≫ R₂) = 0)
    (hsum : haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
      ∀ W : ((disorientedSmoothing D O).Circle → Bool) → ℂ,
      ∑ y, (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s)) y * W y =
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s))
            (fun s => stateColour k O (inl s)) * W (fun s => stateColour k O (inl s)) +
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s)) (fun _ => false) *
            W fun _ => false) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
    let Vx := homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
      (fun s => stateColour k O (inl s)) (fun _ => false) V
    markSign k ((hE b).2 rfl) * -Complex.I * Vx + GaussianInt.toComplex r *
      ((((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s))
            (fun s => stateColour k O (inl s)) * Vx +
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f).seamedColour (fun s => stateColour k O (inl s)) (fun _ => false) *
          homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
            (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
            (fun _ => false) (fun _ => false) V) =
      GaussianInt.toComplex c₀ *
        (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)).stack
          (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))).stack
          f₀).seamedColour (fun s => stateColour k O (inl s)) (fun _ => false) := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  have : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
  intro Vx
  set x := fun s => stateColour k O (inl s)
  have v := homColour_eq_of_chain (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (E := ⟨disorientedSmoothing D E, stateShift D E⟩)
    (S := ⟨disorientedSmoothing D S, stateShift D S⟩)
    (O := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (Z := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
    (q₁ := stateHom GaussianInt gaussianUnitI
      (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D)) eq x (fun _ => false) hR₁ hR₂
  have l₁ := (Finset.sum_congr rfl fun y _ => congrArg (· * homColour
      (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩) y (fun _ => false) V)
      (homColour_ofSurface_comp₂ (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D E, stateShift D E⟩)
        (Z := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D))
        (g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E O) (samePoint D))
        (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) x y)).trans
    ((Fintype.sum_eq_single x fun y hy => mul_eq_zero_of_left
      (seamedColour_saddle_stack_saddle_eq_zero hk hO hne hE hy) _).trans
      (congrArg (· * Vx) (seamedColour_saddle_stack_saddle hk hne hO hE)))
  have l₂ := (Finset.sum_congr rfl fun y _ => congrArg (· * homColour
      (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩) y (fun _ => false) V)
      (homColour_ofSurface_comp₃ (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D E, stateShift D E⟩)
        (Y' := ⟨disorientedSmoothing D S, stateShift D S⟩)
        (Z := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D))
        (g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E S) (samePoint D))
        (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) hf x y)).trans (hsum _)
  exact (congrArg₂ (· + ·) l₁.symm (congrArg (_ * ·) l₂.symm)).trans (v.trans (congrArg (_ * ·)
    (homColour_ofSurface_comp₃ (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Z := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
      (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) hf₀ x _)))

omit hk hO in
/-- Edges into a state without marks add nothing under false colours. -/
theorem homColour_comp_sum_edgeMap_eq_zero {O' : Finset (Fin D'.numCrossings)}
    [IsEmpty (StateMark D' O')] (hO' : ∀ x, ¬IsDisorientedAt D' O' x)
    (h0 : StateHom GaussianInt gaussianUnitI O E)
    (q : ∀ Y, StateHom GaussianInt gaussianUnitI E Y) :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
    ∀ x, homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩) x (fun _ => false)
      (h0 ≫ ∑ Y, q Y ≫ edgeMap gaussianUnitI D' Y O') = 0 := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  have : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
  intro x
  rw [Preadditive.comp_sum, _root_.map_sum]
  refine Finset.sum_eq_zero fun Y _ => ?_
  by_cases hY : IsEdge Y O'
  swap
  · rw [edgeMap, if_neg hY, Limits.comp_zero, Limits.comp_zero, map_zero]
  obtain ⟨c, hcY, hc⟩ := Finset.exists_eq_insert_iff.2 ⟨hY.1, hY.2.symm⟩
  have hdc : IsDisorientedAt D' Y c := by
    by_contra hd
    exact (isDisorientedAt_insert_iff hcY c).1 (iff_of_false hd (hc ▸ hO' c)) rfl
  rw [edgeMap_eq_smul hY]
  refine (homColour_comp_comp_smul _ _ _ _ _ _).trans (mul_eq_zero_of_right _ ?_)
  refine (homColour_comp_ofSurface_eq_zero _ (fun cT h => ?_) x _)
  refine not_isColouredBy_saddle_lower (⟨c, hdc⟩, true) (fun t e _ => ?_) h
  rcases e with e | e
  · rfl
  · exact isEmptyElim e.1

/-- Edges to states with a mark at which the colours are false add nothing at the colours. -/
theorem homColour_sum_edgeMap_comp_eq_zero {O' : Finset (Fin D'.numCrossings)}
    [IsEmpty (StateMark D' O')] (hne : k (inl (b, 0)) ≠ k (inl (b, 2)))
    (hE : ∀ x, IsDisorientedAt D E x ↔ x = b) {s : Finset (Finset (Fin D.numCrossings))}
    (hs : ∀ X ∈ s, IsEdge E X →
      ∃ m : StateMark D X, ∀ t, k (inl (markSlot D X m t)) = false)
    (q : ∀ X, StateHom GaussianInt gaussianUnitI X O') :
    haveI : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
    haveI : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
    ∀ y, homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D' O', stateShift D' O'⟩)
      (fun s => stateColour k O (inl s)) y
      (stateHom GaussianInt gaussianUnitI
        (isSeamPairing_crossingMate (Equiv.refl _) O E) (samePoint D) ≫
          ∑ X ∈ s, edgeMap gaussianUnitI D E X ≫ q X) = 0 := by
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  have : IsEmpty (disorientedSmoothing D' O').Mark := ‹IsEmpty (StateMark D' O')›
  intro y
  rw [Preadditive.comp_sum, _root_.map_sum]
  refine Finset.sum_eq_zero fun X hX => ?_
  by_cases hE' : IsEdge E X
  swap
  · rw [edgeMap, if_neg hE', Limits.zero_comp, Limits.comp_zero, map_zero]
  obtain ⟨m, hm⟩ := hs X hX hE'
  rw [edgeMap_eq_smul hE']
  refine (homColour_comp_smul_comp _ _ _ _ _ _).trans (mul_eq_zero_of_right _ ?_)
  refine ((congrArg (fun u => homColour _ _ (u ≫ q X))
    (ofSurface_comp_ofSurface (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Z := ⟨disorientedSmoothing D X, stateShift D X⟩) _ _)).trans
    (homColour_ofSurface_comp_eq_zero _ (fun cT h => ?_) y (q X)))
  obtain ⟨cM, h₁, h₂⟩ := h.exists_middle
  replace h₁ : (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O E)
      (samePoint D)).IsColouredBy (stateColour k O) cM := by
    rw [stateColour_eq_elim k]; exact h₁
  obtain rfl := spansFromBelow_saddle.eq_upper
    (hasWeight_saddle_of_ne hk (fun x hx => by
      obtain rfl := (hE x).1 (hx.resolve_left (hO x)); exact hne)
      (c := b) fun x => by simp [hO x, hE]).isColouredBy h₁
  exact not_isColouredBy_saddle_upper m (fun t e he => (stateColour_eq hk he).trans (hm t)) h₂

end Canon.ClarkMorrisonWalker

end
