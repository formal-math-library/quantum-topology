import Canon.Other.Proofs.FiniteType.Wheeling.LegGluing
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Invariance

/-!
# Glueing legs commutes with isomorphisms, AS moves and IHX moves
-/

namespace Canon.FiniteType.JacobiDiagram

variable {X : Skeleton} {C C' : Type*} {W : JacobiDiagram (Skeleton.circles 0) C'}
  {D : JacobiDiagram X C}

/-- A diagram is determined by its data. -/
theorem eq_rewire_of_mate {E : JacobiDiagram X C} (g : Equiv.Perm E.Ends)
    (m : E.Ends → E.Ends) (hi : Function.Involutive m) (hn : ∀ a, m a ≠ a)
    (h : ∀ a, m a = g (E.mate (g.symm a))) :
    ({ numVertices := E.numVertices, numPoints := E.numPoints, numLegs := E.numLegs,
       colour := E.colour, mate := m, mate_involutive := hi, mate_ne := hn } : JacobiDiagram X C) =
      E.rewire g := by
  obtain rfl : m = fun a ↦ g (E.mate (g.symm a)) := funext h
  rfl

/-- The free ends of a glueing as ends of the two diagrams. -/
abbrev freeEnd (s : Fin W.numLegs ↪ Fin D.numLegs) (a : (glueLegs W D s).Ends) :
    W.Ends ⊕ D.Ends :=
  (freeEnds W D s a : W.Ends ⊕ D.Ends)

theorem freeEnd_injective (s : Fin W.numLegs ↪ Fin D.numLegs) :
    Function.Injective (freeEnd s) :=
  Subtype.val_injective.comp (freeEnds W D s).injective

theorem freeEnd_vertexEnd_natAdd (s : Fin W.numLegs ↪ Fin D.numLegs) (w : Fin D.numVertices)
    (i : Fin 3) :
    freeEnd s (vertexEnd (w.natAdd W.numVertices) i) = .inr (vertexEnd w i) := by
  simp [freeEnd, freeEnds]

theorem freeEnd_vertexEnd_castAdd (s : Fin W.numLegs ↪ Fin D.numLegs) (w : Fin W.numVertices)
    (i : Fin 3) :
    freeEnd s (vertexEnd (w.castAdd D.numVertices) i) = .inl (vertexEnd w i) := by
  simp [freeEnd, freeEnds]

/-- The edge at a free end whose neighbour is free is kept. -/
theorem glueLegs_mate_of_free (s : Fin W.numLegs ↪ Fin D.numLegs) {a b : (glueLegs W D s).Ends}
    (h : arcs W D (freeEnd s a) = freeEnd s b) : (glueLegs W D s).mate a = b := by
  refine (freeEnds W D s).injective ?_
  exact ((freeEnds W D s).apply_symm_apply _).trans <|
    glueEnd_eq_of_forall (arcs_involutive W D) (gluing_involutive W D s) (k := 0)
      (freeEnds W D s b).2 (by simpa using h) (fun j hj ↦ absurd hj (Nat.not_lt_zero j))

section Rewire

variable {s : Fin W.numLegs ↪ Fin D.numLegs} {g : Equiv.Perm D.Ends}
  (hfix : ∀ b, g (legEnd b) = legEnd b)

include hfix

theorem gluing_rewire_comm (a : W.Ends ⊕ D.Ends) :
    Sum.map id g (gluing W D s a) = gluing W D s (Sum.map id g a) := by
  have hinv : ∀ a : D.Ends, (∀ b, a ≠ legEnd b) → ∀ b, g a ≠ legEnd b := fun a ha b h ↦
    ha b (g.injective (h.trans (hfix b).symm))
  have hnot : ∀ a : D.Ends, (∀ b, a ≠ legEnd b) → gluing W D s (.inr a) = .inr a := by
    rintro (a | a | b) ha
    · rfl
    · rfl
    · exact absurd rfl (ha b)
  rcases a with (a | a | j) | (a | a | b)
  · rfl
  · rfl
  · simp [gluing_apply, gluingMap, hfix]
  · rw [Sum.map_inr, hnot (Sum.inl a) (by simp), Sum.map_inr, hnot _ (hinv _ (by simp))]
  · rw [Sum.map_inr, hnot _ (by simp), Sum.map_inr, hnot _ (hinv _ (by simp))]
  · simp only [Sum.map_inr, hfix, gluing_apply, gluingMap]
    split <;> simp [hfix]

omit hfix in
theorem gluing_rewire_apply (g : Equiv.Perm D.Ends) (x : W.Ends ⊕ D.Ends) :
    gluing W (D.rewire g) s x = gluing W D s x := by
  rcases x with (x | x | x) | (x | x | x) <;> rfl

omit hfix in
theorem freeEnds_rewire_apply (g : Equiv.Perm D.Ends) (a : (glueLegs W D s).Ends) :
    (freeEnds W (D.rewire g) s a).1 = freeEnd s a := by
  rcases a with ⟨w, i⟩ | p | j
  · refine Fin.addCases (fun w ↦ ?_) (fun w ↦ ?_) w
    · exact (freeEnd_vertexEnd_castAdd (D := D.rewire g) s w i).trans
        (freeEnd_vertexEnd_castAdd (D := D) s w i).symm
    · exact (freeEnd_vertexEnd_natAdd (D := D.rewire g) s w i).trans
        (freeEnd_vertexEnd_natAdd (D := D) s w i).symm
  · rfl
  · rfl

theorem gluing_rewire (x : W.Ends ⊕ D.Ends) :
    Equiv.sumCongr (Equiv.refl W.Ends) g (gluing W D s x) =
      gluing W (D.rewire g) s (Equiv.sumCongr (Equiv.refl W.Ends) g x) :=
  (gluing_rewire_comm (s := s) hfix x).trans (gluing_rewire_apply g _).symm

omit hfix in
theorem arcs_rewire (g : Equiv.Perm D.Ends) (x : W.Ends ⊕ D.Ends) :
    Equiv.sumCongr (Equiv.refl W.Ends) g (arcs W D x) =
      arcs W (D.rewire g) (Equiv.sumCongr (Equiv.refl W.Ends) g x) := by
  rcases x with x | x
  · rfl
  · exact congrArg Sum.inr (congrArg (fun y ↦ g (D.mate y)) (g.symm_apply_apply x).symm)

/-- Glueing commutes with a rewiring that fixes the legs. -/
theorem glueLegs_rewire {ĝ : Equiv.Perm (glueLegs W D s).Ends}
    (hlift : ∀ a, freeEnd s (ĝ a) = Sum.map id g (freeEnd s a)) :
    glueLegs W (D.rewire g) s = (glueLegs W D s).rewire ĝ := by
  refine eq_rewire_of_mate (E := glueLegs W D s) ĝ _ _ _ fun a ↦ ?_
  obtain ⟨b, rfl⟩ := ĝ.surjective a
  rw [Equiv.symm_apply_apply]
  refine (freeEnds W D s).injective (Subtype.ext ?_)
  refine Eq.trans ?_ (hlift ((glueLegs W D s).mate b)).symm
  have hmap := glueArcs_map (arcs_involutive W D) (gluing_involutive W D s)
    (arcs_involutive W (D.rewire g)) (gluing_involutive W (D.rewire g) s)
    (Equiv.sumCongr (Equiv.refl W.Ends) g) (arcs_rewire g) (gluing_rewire hfix)
    (freeEnds W D s b)
  have hmate : freeEnds W D s ((glueLegs W D s).mate b) =
      glueArcs (arcs_involutive W D) (gluing_involutive W D s) (freeEnds W D s b) :=
    (freeEnds W D s).apply_symm_apply _
  rw [freeEnd, hmate]
  refine Eq.trans ?_ hmap
  refine ((freeEnds_rewire_apply g _).symm.trans
    (congrArg Subtype.val ((freeEnds W (D.rewire g) s).apply_symm_apply _))).trans ?_
  have hb : freeEnds W (D.rewire g) s (ĝ b) =
      (⟨Equiv.sumCongr (Equiv.refl W.Ends) g (freeEnd s b), by
        rw [← gluing_rewire hfix, (freeEnds W D s b).2]⟩ :
        {x // gluing W (D.rewire g) s x = x}) :=
    Subtype.ext ((freeEnds_rewire_apply g (ĝ b)).trans (hlift b))
  exact congrArg (fun p ↦ (glueArcs (arcs_involutive W (D.rewire g))
    (gluing_involutive W (D.rewire g) s) p).1) hb

theorem isGluingWithLegs_rewire {ĝ : Equiv.Perm (glueLegs W D s).Ends}
    (hlift : ∀ a, freeEnd s (ĝ a) = Sum.map id g (freeEnd s a))
    (hclosed : ((glueLegs W D s).rewire ĝ).HasNoClosedComponent ↔
      (glueLegs W D s).HasNoClosedComponent) :
    IsGluingWithLegs W (D.rewire g) s ↔ IsGluingWithLegs W D s := by
  refine and_congr ?_ (by rw [glueLegs_rewire hfix hlift]; exact hclosed)
  let e : Equiv.Perm (W.Ends ⊕ D.Ends) := Equiv.sumCongr (Equiv.refl W.Ends) g
  have hstep : ∀ x y, (e y = arcs W (D.rewire g) (e x) ∨ e y = gluing W (D.rewire g) s (e x)) ↔
      (y = arcs W D x ∨ y = gluing W D s x) := fun x y ↦
    or_congr (Iff.trans (by rw [← arcs_rewire g x]) e.injective.eq_iff)
      (Iff.trans (by rw [← gluing_rewire hfix x]) e.injective.eq_iff)
  constructor
  · intro h a ha
    obtain ⟨b, hb, hr⟩ := h (e a) (fun h' ↦ ha (e.injective ((gluing_rewire hfix a).trans h')))
    obtain ⟨b, rfl⟩ : ∃ b', e b' = b := e.surjective b
    refine ⟨b, e.injective ((gluing_rewire hfix b).trans hb), ?_⟩
    have := Relation.ReflTransGen.lift (p := fun p q ↦ q = arcs W D p ∨ q = gluing W D s p)
      e.symm (fun x y hxy ↦ ?_) (e b) (e a) hr
    · simpa only [Function.onFun, e.symm_apply_apply] using this
    · obtain ⟨x, rfl⟩ : ∃ x', e x' = x := e.surjective x
      obtain ⟨y, rfl⟩ : ∃ y', e y' = y := e.surjective y
      change e.symm (e y) = arcs W D (e.symm (e x)) ∨ e.symm (e y) = gluing W D s (e.symm (e x))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact (hstep x y).1 hxy
  · intro h a ha
    obtain ⟨a, rfl⟩ : ∃ a', e a' = a := e.surjective a
    obtain ⟨b, hb, hr⟩ := h a (fun h' ↦ ha ((gluing_rewire hfix a).symm.trans (congrArg e h')))
    exact ⟨e b, (gluing_rewire hfix b).symm.trans (congrArg e hb),
      Relation.ReflTransGen.lift e (fun x y hxy ↦ (hstep x y).2 hxy) b a hr⟩

end Rewire

theorem freeEnd_swap_vertexEnd {s : Fin W.numLegs ↪ Fin D.numLegs} (u w : Fin D.numVertices)
    (i j : Fin 3) (a : (glueLegs W D s).Ends) :
    freeEnd s (Equiv.swap (vertexEnd (u.natAdd W.numVertices) i)
        (vertexEnd (w.natAdd W.numVertices) j) a) =
      Sum.map id (Equiv.swap (vertexEnd u i : D.Ends) (vertexEnd w j)) (freeEnd s a) := by
  refine ((freeEnd_injective s).swap_apply _ _ _).symm.trans ?_
  refine (congrArg₂ (fun p q ↦ Equiv.swap p q (freeEnd s a)) (freeEnd_vertexEnd_natAdd s u i)
    (freeEnd_vertexEnd_natAdd s w j)).trans ?_
  rcases freeEnd s a with x | x
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · rw [Sum.map_inr, Sum.inr_injective.swap_apply]

/-- Glueing commutes with reversing a cyclic order of the diagram glued to. -/
theorem glueLegs_flipVertex (s : Fin W.numLegs ↪ Fin D.numLegs) (w : Fin D.numVertices) :
    glueLegs W (D.flipVertex w) s = (glueLegs W D s).flipVertex (w.natAdd W.numVertices) :=
  glueLegs_rewire (fun b ↦ Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
    (freeEnd_swap_vertexEnd w w 1 2)

theorem isGluingWithLegs_flipVertex (s : Fin W.numLegs ↪ Fin D.numLegs) (w : Fin D.numVertices) :
    IsGluingWithLegs W (D.flipVertex w) s ↔ IsGluingWithLegs W D s :=
  isGluingWithLegs_rewire (fun b ↦ Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
    (freeEnd_swap_vertexEnd w w 1 2) (hasNoClosedComponent_flipVertex _ _)

section IHX

variable (s : Fin W.numLegs ↪ Fin D.numLegs) (u : Fin D.numVertices) (i : Fin 3)
  (w : Fin D.numVertices) (j : Fin 3)

theorem ihxCycle_pow_legEnd (n : ℕ) (b : Fin D.numLegs) :
    (D.ihxCycle u i w j ^ n) (legEnd b) = legEnd b :=
  Equiv.Perm.pow_apply_eq_self_of_apply_eq_self
    (D.ihxCycle_apply_of_ne u i w j (by simp) (by simp) (by simp)) n

theorem freeEnd_ihxCycle_pow (n : ℕ) (a : (glueLegs W D s).Ends) :
    freeEnd s (((glueLegs W D s).ihxCycle (u.natAdd W.numVertices) i (w.natAdd W.numVertices) j
        ^ n) a) = Sum.map id (D.ihxCycle u i w j ^ n : Equiv.Perm D.Ends) (freeEnd s a) := by
  induction n with
  | zero =>
    change freeEnd s a = Sum.map id id (freeEnd s a)
    rw [Sum.map_id_id]
    rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply]
    refine (freeEnd_swap_vertexEnd (s := s) u u (i + 1) (i + 2) _).trans ?_
    refine (congrArg (Sum.map id _) ((freeEnd_swap_vertexEnd (s := s) u w (i + 2) (j + 1) _).trans
      (congrArg (Sum.map id _) ih))).trans ?_
    rcases freeEnd s a with x | x <;> rfl

/-- Glueing commutes with the IHX moves of the diagram glued to. -/
theorem glueLegs_ihxCycle_pow (n : ℕ) :
    glueLegs W (D.rewire (D.ihxCycle u i w j ^ n)) s = (glueLegs W D s).rewire
      ((glueLegs W D s).ihxCycle (u.natAdd W.numVertices) i (w.natAdd W.numVertices) j ^ n) :=
  glueLegs_rewire (ihxCycle_pow_legEnd u i w j n) (freeEnd_ihxCycle_pow s u i w j n)

variable {u i w j}

/-- The middle edge of an IHX move survives glueing. -/
theorem glueLegs_mate_middle (h : D.mate (vertexEnd u i) = vertexEnd w j) :
    (glueLegs W D s).mate (vertexEnd (u.natAdd W.numVertices) i) =
      vertexEnd (w.natAdd W.numVertices) j := by
  apply glueLegs_mate_of_free
  refine ((congrArg (arcs W D) (freeEnd_vertexEnd_natAdd s u i)).trans ?_).trans
    (freeEnd_vertexEnd_natAdd s w j).symm
  exact congrArg Sum.inr h

theorem isGluingWithLegs_ihxCycle_pow (huw : u ≠ w)
    (h : D.mate (vertexEnd u i) = vertexEnd w j) (n : ℕ) :
    IsGluingWithLegs W (D.rewire (D.ihxCycle u i w j ^ n)) s ↔ IsGluingWithLegs W D s :=
  isGluingWithLegs_rewire (ihxCycle_pow_legEnd u i w j n) (freeEnd_ihxCycle_pow s u i w j n)
    (hasNoClosedComponent_ihxCycle_pow _
      (fun h' ↦ huw ((Fin.natAdd_injective _ _) h'))
      (glueLegs_mate_middle s h) n)

end IHX

section Iso

variable {D' : JacobiDiagram X C} (e : D.Iso D') (s : Fin W.numLegs ↪ Fin D.numLegs)

/-- The injection of legs transported by an isomorphism. -/
abbrev Iso.transport : Fin W.numLegs ↪ Fin D'.numLegs := s.trans e.legEquiv.toEmbedding

theorem Iso.mem_freeLegs_iff (b : Fin D.numLegs) :
    e.legEquiv b ∈ freeLegs W D' (e.transport s) ↔ b ∈ freeLegs W D s := by
  simp [freeLegs, e.legEquiv.injective.eq_iff]

/-- The bijection of ends of `W` and `D` induced by an isomorphism of `D`. -/
noncomputable def Iso.sumEndEquiv : W.Ends ⊕ D.Ends ≃ W.Ends ⊕ D'.Ends :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective _ e.endMap_bijective)

theorem Iso.arcs_sumEndEquiv (x : W.Ends ⊕ D.Ends) :
    e.sumEndEquiv (arcs W D x) = arcs W D' (e.sumEndEquiv x) := by
  rcases x with x | x
  · rfl
  · exact congrArg Sum.inr (e.mate_comm x)

theorem Iso.gluing_sumEndEquiv (x : W.Ends ⊕ D.Ends) :
    e.sumEndEquiv (gluing W D s x) = gluing W D' (e.transport s) (e.sumEndEquiv x) := by
  rcases x with (a | a | j) | (a | a | b)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change e.sumEndEquiv (gluingMap W D s (.inr (legEnd b))) =
      gluingMap W D' (e.transport s) (.inr (legEnd (e.legEquiv b)))
    by_cases h : b ∈ Set.range s
    · obtain ⟨j, rfl⟩ := h
      have h₁ : gluingMap W D s (.inr (legEnd (s j))) = .inl (legEnd j) := by
        simp [gluingMap]
      have h₂ : gluingMap W D' (e.transport s) (.inr (legEnd (e.legEquiv (s j)))) =
          .inl (legEnd j) :=
        gluingMap_involutive W D' (e.transport s) (.inl (legEnd j))
      rw [h₁, h₂]
      rfl
    · have h' : e.legEquiv b ∉ Set.range (e.transport s) := by
        rintro ⟨j, hj⟩
        exact h ⟨j, e.legEquiv.injective hj⟩
      simp only [gluingMap, h, h', dite_false]
      rfl

/-- The bijection of the internal vertices of the glued diagrams. -/
abbrev Iso.glueVertexEquiv :
    Fin (W.numVertices + D.numVertices) ≃ Fin (W.numVertices + D'.numVertices) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl _) e.vertexEquiv).trans finSumFinEquiv)

/-- The bijection of the free legs of the glued diagrams. -/
abbrev Iso.glueLegEquiv :
    Fin (freeLegs W D s).card ≃ Fin (freeLegs W D' (e.transport s)).card :=
  ((freeLegs W D s).orderIsoOfFin rfl).toEquiv.trans
    ((e.legEquiv.subtypeEquiv fun b ↦ (e.mem_freeLegs_iff s b).symm).trans
      ((freeLegs W D' (e.transport s)).orderIsoOfFin rfl).symm.toEquiv)

/-- The map of free ends induced by an isomorphism. -/
abbrev Iso.glueEndMap :
    End (W.numVertices + D.numVertices) D.numPoints (freeLegs W D s).card →
      End (W.numVertices + D'.numVertices) D'.numPoints (freeLegs W D' (e.transport s)).card :=
  relabelEnd e.glueVertexEquiv (Fin.addCases (fun _ ↦ 0) e.rotation) e.numPoints_eq
    (fun x ↦ e.pointPerm x) (e.glueLegEquiv s)

theorem Iso.orderIsoOfFin_glueLegEquiv (j : Fin (freeLegs W D s).card) :
    ((freeLegs W D' (e.transport s)).orderIsoOfFin rfl (e.glueLegEquiv s j)).1 =
      e.legEquiv ((freeLegs W D s).orderIsoOfFin rfl j).1 :=
  congrArg Subtype.val
    (((freeLegs W D' (e.transport s)).orderIsoOfFin rfl).apply_symm_apply _)

theorem Iso.freeEnd_glueEndMap
    (a : End (W.numVertices + D.numVertices) D.numPoints (freeLegs W D s).card) :
    (freeEnds W D' (e.transport s) (e.glueEndMap s a)).1 =
      e.sumEndEquiv (freeEnds W D s a).1 := by
  rcases a with ⟨w, i⟩ | p | j
  · refine Fin.addCases (fun w ↦ ?_) (fun w ↦ ?_) w <;>
      simp [freeEnds, relabelEnd, Iso.sumEndEquiv, Iso.glueEndMap]
  · rfl
  · exact congrArg (fun b ↦ (Sum.inr (legEnd b) : W.Ends ⊕ D'.Ends))
      (e.orderIsoOfFin_glueLegEquiv s j)

/-- Glueing to isomorphic diagrams gives isomorphic diagrams. -/
noncomputable def Iso.glueLegs :
    (JacobiDiagram.glueLegs W D s).Iso (JacobiDiagram.glueLegs W D' (e.transport s)) where
  vertexEquiv := e.glueVertexEquiv
  rotation := Fin.addCases (fun _ ↦ 0) e.rotation
  numPoints_eq := e.numPoints_eq
  pointPerm := e.pointPerm
  isRenumbering := e.isRenumbering
  legEquiv := e.glueLegEquiv s
  colour_comp j := (congrArg D'.colour (e.orderIsoOfFin_glueLegEquiv s j)).trans (e.colour_comp _)
  mate_comm a := by
    refine (freeEnds W D' (e.transport s)).injective (Subtype.ext ?_)
    refine (e.freeEnd_glueEndMap s _).trans ?_
    refine Eq.trans ?_ (congrArg Subtype.val
      ((freeEnds W D' (e.transport s)).apply_symm_apply _).symm)
    have ha : freeEnds W D' (e.transport s) (e.glueEndMap s a) =
        (⟨e.sumEndEquiv (freeEnds W D s a).1, by
          rw [← e.gluing_sumEndEquiv, (freeEnds W D s a).2]⟩ :
          {x // gluing W D' (e.transport s) x = x}) :=
      Subtype.ext (e.freeEnd_glueEndMap s a)
    refine Eq.trans ?_ (congrArg (fun p ↦ (glueArcs (arcs_involutive W D')
      (gluing_involutive W D' (e.transport s)) p).1) ha.symm)
    refine Eq.trans ?_ (glueArcs_map (arcs_involutive W D) (gluing_involutive W D s)
      (arcs_involutive W D') (gluing_involutive W D' (e.transport s)) e.sumEndEquiv
      e.arcs_sumEndEquiv (e.gluing_sumEndEquiv s) (freeEnds W D s a)).symm
    exact congrArg (fun p : {x // gluing W D s x = x} ↦ e.sumEndEquiv p.1)
      ((freeEnds W D s).apply_symm_apply _)

theorem Iso.isGluingWithLegs_iff :
    IsGluingWithLegs W D' (e.transport s) ↔ IsGluingWithLegs W D s := by
  refine and_congr ?_ (e.glueLegs s).hasNoClosedComponent_iff
  let E := e.sumEndEquiv (W := W)
  have hstep : ∀ x y, (E y = arcs W D' (E x) ∨ E y = gluing W D' (e.transport s) (E x)) ↔
      (y = arcs W D x ∨ y = gluing W D s x) := fun x y ↦ by
    rw [← e.arcs_sumEndEquiv, ← e.gluing_sumEndEquiv, E.injective.eq_iff, E.injective.eq_iff]
  constructor
  · intro h a ha
    obtain ⟨b, hb, hr⟩ := h (E a) (fun h' ↦ ha (E.injective ((e.gluing_sumEndEquiv s a).trans h')))
    refine ⟨E.symm b, E.injective ?_, ?_⟩
    · rw [e.gluing_sumEndEquiv, E.apply_symm_apply]
      exact hb
    · have := Relation.ReflTransGen.lift (p := fun p q ↦ q = arcs W D p ∨ q = gluing W D s p)
        E.symm (fun x y hxy ↦ (hstep (E.symm x) (E.symm y)).1
          (by simpa only [E.apply_symm_apply] using hxy)) b (E a) hr
      simpa only [Function.onFun, E.symm_apply_apply] using this
  · intro h a ha
    obtain ⟨a, rfl⟩ := E.surjective a
    obtain ⟨b, hb, hr⟩ := h a (fun h' ↦ ha
      ((e.gluing_sumEndEquiv s a).symm.trans (congrArg E h')))
    exact ⟨E b, (e.gluing_sumEndEquiv s b).symm.trans (congrArg E hb),
      Relation.ReflTransGen.lift E (fun x y hxy ↦ (hstep x y).2 hxy) b a hr⟩

end Iso

end Canon.FiniteType.JacobiDiagram
