import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.CableMatch

/-!
# The upper turns go into the box

Once the crossings of the clasp are in the box, what is left of the clasp outside are circles, one
at each crossing, and the upper turns between the middle lines. These turns move into the box as
nested caps above it.

## Main results

* `Canon.CutDiagram.boxEval_turns`
-/

noncomputable section

namespace Canon.CutDiagram

open Finset CategoryTheory WhiteheadDouble

variable (K : CutDiagram) {j : ℕ}

/-- The point of the stack at which a point of the picture lies, or the crossing of the clasp to
which it belongs. -/
def turnsPoint : K.DoublePoint j →
    (((Fin K.numCrossings × Fin (j + 0 + j) × Fin (j + 0 + j)) × Fin 4) ⊕ Empty) ⊕
      (Fin (j + 0 + j) ⊕ (Fin (j + (j + j) + j) ⊕ Fin (j + 0 + j))) ⊕ (Fin 2 × Fin j × Fin j)
  | .inl (.inl (.inl x, s)) => .inl (.inl (x, s))
  | .inl (.inl (.inr y, _)) => .inr (.inr y)
  | .inl (.inr e) => .inl (.inr e)
  | .inr (.inl u) => .inr (.inl (.inl u))
  | .inr (.inr i) => .inr (.inl (.inr (.inl i)))

/-- The upper turns join the middle clusters. -/
theorem middleCap_partner_turn (g : Fin 2) (p : Fin j) :
    (middleCup j).reflect.partner (.inl (clusterLine ((g, g.rev), p))) =
      .inl (clusterLine ((g.rev, g), p.rev)) := by
  show ((middleCup j).partner (.inr (clusterLine ((g, g.rev), p)))).swap = _
  rw [middleCup_partner_turn]
  rfl

/-- The outer lines leave the box at its top ends. -/
theorem middleCap_partner (u : Fin (j + 0 + j)) :
    (middleCup j).reflect.partner (.inr u) = .inl (outerLine u) := by
  show ((middleCup j).partner (.inl u)).swap = _
  rw [middleCup_partner]
  rfl

/-- A line is an outer one or one of a turn. -/
theorem cases_line (i : Fin (j + (j + j) + j)) :
    (∃ u, i = outerLine u) ∨ ∃ g p, i = clusterLine ((g, Fin.rev g), p) := by
  obtain ⟨⟨⟨g, h⟩, p⟩, rfl⟩ := clusterLine.surjective i
  by_cases hg : h = g
  · subst hg
    exact .inl ⟨boxEnd (h, p), by simp [outerLine]⟩
  · refine .inr ⟨g, p, ?_⟩
    rw [show h = g.rev by clear * - hg; revert h g; decide]

variable {r : Fin 4} {f : Equiv.Perm (K.DoublePoint j)}

/-- The circles of the picture with the clasp in the box are those of the cable with the caps
above the box, the loops of the stack and one at each crossing of the clasp. -/
theorem circles_turns (hcable : ∀ z, f (K.linePoint z) = K.linePoint (K.cableStep _ z))
    (hturn : ∀ g p, f (.inr (.inr (clusterLine ((g, Fin.rev g), p)))) =
      .inr (.inr (clusterLine ((Fin.rev g, g), p.rev))))
    (hclasp : ∀ y q, f (.inl (.inl (.inr y, q))) = .inl (.inl (.inr y, r + r + 3 - q)))
    (m : K.DoubleCrossing j → Fin 3) (hm : ∀ y, m (.inr y) = 2)
    (D : PlanarMatching (j + 0 + j) (j + (j + j) + j)) :
    BoxSum.circles (⇑f) m id D.partner =
      BoxSum.circles (⇑(K.cableEdge (j + 0 + j))) (fun x => m (.inl x)) id
          (D.comp (middleCup j).reflect).partner +
        D.loopCount (middleCup j).reflect + (j * j + j * j) := by
  classical
  set cap := (middleCup j).reflect
  set h := Sum.map (BoxSum.slotPairing fun x => m (.inl x)) (id : Empty → Empty)
  set B := StackedBox.setoid (K.cableStep (j + 0 + j)) h D cap
  set g := BoxSum.pairs m (id : Empty → Empty) D.partner
  set S := generatedSetoid (⇑f) g
  have hB : ∀ {u w}, (PlanarMatching.stackSetoid D cap).r u w → B (.inr u) (.inr w) :=
    fun huw => StackedBox.rel_stack huw
  let Ψ : K.DoublePoint j → Quotient B ⊕ (Fin 2 × Fin j × Fin j) := fun z =>
    match K.turnsPoint z with
    | .inl v => .inl (Quotient.mk B (.inl v))
    | .inr (.inl u) => .inl (Quotient.mk B (.inr u))
    | .inr (.inr y) => .inr y
  have hline : ∀ w, Ψ (K.linePoint w) = .inl (Quotient.mk B (StackedBox.outerPoint w)) := by
    rintro ((⟨x, s⟩ | e) | (u | u))
    · rfl
    · exact e.elim
    · rfl
    · refine congrArg Sum.inl (Quotient.sound (.symm _ _ ?_))
      have := PlanarMatching.stackSetoid_rel_upper D cap (.inr u)
      rw [show cap.partner (.inr u) = _ from middleCap_partner u] at this
      exact hB this
  have hall : ∀ z : K.DoublePoint j, (∃ w, z = K.linePoint w) ∨
      (∃ g p, z = .inr (.inr (clusterLine ((g, Fin.rev g), p)))) ∨
        ∃ y q, z = .inl (.inl (.inr y, q)) := by
    rintro ((⟨x | y, s⟩ | e) | (u | i))
    · exact .inl ⟨.inl (.inl (x, s)), rfl⟩
    · exact .inr (.inr ⟨y, s, rfl⟩)
    · exact e.elim
    · exact .inl ⟨.inr (.inl u), rfl⟩
    · rcases cases_line i with ⟨u, rfl⟩ | ⟨g, p, rfl⟩
      · exact .inl ⟨.inr (.inr u), rfl⟩
      · exact .inr (.inl ⟨g, p, rfl⟩)
  have hle : S ≤ Setoid.ker Ψ := by
    refine Setoid.eqvGen_le ?_
    rintro z w (rfl | rfl)
    · show Ψ z = Ψ (f z)
      rcases hall z with ⟨w, rfl⟩ | ⟨g, p, rfl⟩ | ⟨y, q, rfl⟩
      · rw [hcable, hline, hline]
        exact congrArg Sum.inl (Quotient.sound (StackedBox.rel_outside w))
      · rw [hturn]
        have := PlanarMatching.stackSetoid_rel_upper D cap (.inl (clusterLine ((g, g.rev), p)))
        rw [show cap.partner (.inl (clusterLine ((g, g.rev), p))) = _ from
          middleCap_partner_turn g p] at this
        exact congrArg Sum.inl (Quotient.sound (hB this))
      · rw [hclasp]
        rfl
    · show Ψ z = Ψ (g z)
      rcases z with (⟨x | y, s⟩ | e) | v
      · exact congrArg Sum.inl (Quotient.sound
          (StackedBox.rel_pairing (h := h) (Sum.inl (x, s))))
      · rfl
      · exact e.elim
      · have := hB (PlanarMatching.stackSetoid_rel_lower D cap v)
        rcases v with u | i
        · show Ψ (.inr (.inl u)) = Ψ (.inr (D.partner (.inl u)))
          cases hp : D.partner (.inl u) <;> rw [hp] at this <;>
            exact congrArg Sum.inl (Quotient.sound this)
        · show Ψ (.inr (.inr i)) = Ψ (.inr (D.partner (.inr i)))
          cases hp : D.partner (.inr i) <;> rw [hp] at this <;>
            exact congrArg Sum.inl (Quotient.sound this)
  let G : (((Fin K.numCrossings × Fin (j + 0 + j) × Fin (j + 0 + j)) × Fin 4) ⊕ Empty) ⊕
      (Fin (j + 0 + j) ⊕ (Fin (j + (j + j) + j) ⊕ Fin (j + 0 + j))) → K.DoublePoint j :=
    Sum.elim (Sum.elim (fun x => .inl (.inl (.inl x.1, x.2))) fun e => e.elim)
      (Sum.elim (fun u => .inr (.inl u))
        (Sum.elim (fun i => .inr (.inr i)) fun u => .inr (.inr (outerLine u))))
  have hGout : ∀ w, G (StackedBox.outerPoint w) = K.linePoint w := by
    rintro ((⟨x, s⟩ | e) | (u | u))
    · rfl
    · exact e.elim
    · rfl
    · rfl
  have sedge : ∀ z, S z (f z) := fun z => .rel _ _ (.inl rfl)
  have spair : ∀ z, S z (g z) := fun z => .rel _ _ (.inr rfl)
  have hGle : B ≤ S.comap G := by
    refine StackedBox.le_of_steps (fun w => ?_) (fun v => ?_) (fun u => ?_) (fun u => ?_)
    · show S (G _) (G _)
      rw [hGout, hGout, ← hcable]
      exact sedge _
    · rcases v with ⟨x, s⟩ | e
      · exact spair (.inl (.inl (.inl x, s)))
      · exact e.elim
    · show S (G _) (G _)
      rcases u with u | i | u
      · have := spair (.inr (.inl u))
        cases hp : D.partner (.inl u) <;>
          simpa [g, G, PlanarMatching.lowerStep, hp] using this
      · have := spair (.inr (.inr i))
        cases hp : D.partner (.inr i) <;>
          simpa [g, G, PlanarMatching.lowerStep, hp] using this
      · exact .refl _
    · show S (G _) (G _)
      rcases u with u | i | u
      · exact .refl _
      · rcases cases_line i with ⟨u, rfl⟩ | ⟨k, p, rfl⟩
        · have hp : cap.partner (.inl (outerLine u)) = .inr u := by
            rw [← middleCap_partner u]
            exact cap.partner_partner _
          simp only [G, PlanarMatching.upperStep, Sum.map_inr, hp, Sum.elim_inr, Sum.elim_inl]
          exact .refl _
        · have := sedge (.inr (.inr (clusterLine ((k, k.rev), p))))
          rw [hturn] at this
          simp only [G, cap, PlanarMatching.upperStep, Sum.map_inr, middleCap_partner_turn,
            Sum.elim_inr, Sum.elim_inl]
          exact this
      · simp only [G, cap, PlanarMatching.upperStep, Sum.map_inr, middleCap_partner, Sum.elim_inr,
          Sum.elim_inl]
        exact .refl _
  have inside : ∀ y q, S (.inl (.inl (.inr y, 0))) (.inl (.inl (.inr y, q))) := by
    intro y
    have s2 : ∀ q, S (.inl (.inl (.inr y, q))) (.inl (.inl (.inr y, q + 2))) := fun q => by
      simpa [g, BoxSum.slotPairing, hm, BoxSum.pairing_two] using
        spair (.inl (.inl (.inr y, q)))
    have s3 : ∀ q, S (.inl (.inl (.inr y, q))) (.inl (.inl (.inr y, r + r + 3 - q))) := fun q =>
      hclasp y q ▸ sedge _
    have hq : ∀ r q : Fin 4, q = 0 ∨ q = 2 ∨ q = r + r + 3 - 0 ∨ q = r + r + 3 - 0 + 2 := by
      decide
    intro q
    rcases hq r q with rfl | rfl | rfl | rfl
    · exact .refl _
    · simpa using s2 0
    · exact s3 0
    · exact .trans _ _ _ (s3 0) (s2 _)
  let e : Quotient S ≃ Quotient B ⊕ (Fin 2 × Fin j × Fin j) :=
    { toFun := Quotient.lift Ψ fun _ _ hab => hle hab
      invFun := Sum.elim (Quotient.map' G fun _ _ hab => hGle hab)
        fun y => Quotient.mk S (.inl (.inl (.inr y, 0)))
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with | _ z => ?_
        rcases z with (⟨x | y, s⟩ | e) | (u | i)
        · rfl
        · exact Quotient.sound (inside y s)
        · exact e.elim
        · rfl
        · rfl
      right_inv := by
        rintro (q | y)
        · induction q using Quotient.inductionOn with | _ a => ?_
          rcases a with (v | e) | (u | i | u)
          · rfl
          · exact e.elim
          · rfl
          · rfl
          · exact hline (.inr (.inr u))
        · rfl }
  rw [BoxSum.circles, Nat.card_congr e, Nat.card_sum, StackedBox.card_quotient_eq, BoxSum.circles,
    Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    show 2 * (j * j) = j * j + j * j by ring]
  rfl

variable {R : Type*} [CommRing R] {a b d : R}

/-- The picture with the clasp in the box evaluates as the cable with caps above the box, times a
circle for each crossing of the clasp. -/
theorem boxEval_turns (r : Fin 4) (f : Equiv.Perm (K.DoublePoint j))
    (hcable : ∀ z, f (K.linePoint z) = K.linePoint (K.cableStep _ z))
    (hturn : ∀ g p, f (.inr (.inr (clusterLine ((g, Fin.rev g), p)))) =
      .inr (.inr (clusterLine ((Fin.rev g, g), p.rev))))
    (hclasp : ∀ y q, f (.inl (.inl (.inr y, q))) = .inl (.inl (.inr y, r + r + 3 - q)))
    (v : TLCat.of d (j + 0 + j) ⟶ TLCat.of d (j + (j + j) + j)) :
    BoxSum.boxEval a b d (⇑f) (univ.image Sum.inr) id v =
      d ^ (j * j + j * j) *
        K.eval a b d (j + 0 + j) (v ≫ TL.diagram d (middleCup j).reflect) := by
  induction (TL.basis d (j + 0 + j) (j + (j + j) + j)).mem_span v using
      Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, Preadditive.add_comp, map_add, mul_add]
  | smul t x _ hx =>
    rw [map_smul, hx, Linear.smul_comp, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | mem _ hD =>
    obtain ⟨D, rfl⟩ := hD
    simp only [TL.basis_apply]
    rw [TL.diagram_comp, map_smul, eval, BoxSum.boxEval_diagram, BoxSum.boxEval_diagram,
      BoxSum.boxSum, BoxSum.boxSum, smul_eq_mul, mul_sum, mul_sum]
    set S : Finset (K.DoubleCrossing j) := univ.image Sum.inr
    have hS : ∀ c, c ∈ Sᶜ ↔ ∃ x, c = Sum.inl x := fun c => by
      rcases c with x | y <;> simp [S]
    refine sum_nbij' (fun B => B.toLeft) (fun B => B.image Sum.inl) (fun B _ => by simp)
      (fun B _ => ?_) (fun B hB => ?_) (fun B _ => by ext; simp) fun B hB => ?_
    · exact mem_powerset.2 fun c hc => by
        obtain ⟨x, -, rfl⟩ := mem_image.1 hc
        exact (hS _).2 ⟨x, rfl⟩
    · ext c
      constructor
      · intro hc
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
        exact mem_toLeft.1 hx
      · intro hc
        obtain ⟨x, rfl⟩ := (hS c).1 (mem_powerset.1 hB hc)
        exact mem_image.2 ⟨x, mem_toLeft.2 hc, rfl⟩
    · have hsub : ∀ c ∈ B, ∃ x, c = Sum.inl x := fun c hc =>
        (hS c).1 (mem_powerset.1 hB hc)
      have hcard : B.card = B.toLeft.card := by
        refine (card_nbij (fun x => Sum.inl x) (fun x hx => mem_toLeft.1 hx)
          (Sum.inl_injective.injOn) fun c hc => ?_).symm
        obtain ⟨x, rfl⟩ := hsub c hc
        exact ⟨x, mem_toLeft.2 hc, rfl⟩
      have hScard : Sᶜ.card = (∅ : Finset (Fin K.numCrossings × Fin (j + 0 + j) ×
          Fin (j + 0 + j)))ᶜ.card := by
        rw [show Sᶜ = univ.image Sum.inl by ext c; simp [hS c, eq_comm], compl_empty,
          card_image_of_injective _ Sum.inl_injective]
      have hmark : (fun x => BoxSum.stateMark S B (.inl x)) = BoxSum.stateMark ∅ B.toLeft := by
        funext x
        simp [BoxSum.stateMark, S]
      rw [K.circles_turns hcable hturn hclasp (BoxSum.stateMark S B)
        (fun y => by simp [BoxSum.stateMark, S]) D, hmark, hcard, hScard, pow_add, pow_add]
      ring

end Canon.CutDiagram

end
