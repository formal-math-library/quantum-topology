import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchProjection

/-!
# Drawings of switched diagrams

A link with the shadow of a drawn link and the order of the heights reversed at some crossings is
drawn by the diagram with those crossings switched: the crossings are at the same places, the
slots are turned with them, and an edge keeps its course in the plane.

## Main definitions

* `LinkDiagram.Drawing.Switching`: such a link, with the correspondence of components;
* `LinkDiagram.Drawing.Switching.drawing`: its drawing by the switched diagram;
* `LinkDiagram.switchPoint`: the slot or free circle of the switched diagram at the place of one of
  the diagram.

## Main results

* `LinkDiagram.Drawing.Switching.liesOn_drawing`,
  `LinkDiagram.Drawing.Switching.edgeInside_drawing`;
* `LinkDiagram.Drawing.Switching.agreesOutside_drawing`.
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- The slot or free circle of the switched diagram at the place of one of the diagram: slots turn
with their crossings. -/
def switchPoint (T : Finset (Fin D.numCrossings)) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles ≃
      (Fin (D.switchSet T).numCrossings × Fin 4) ⊕ Fin (D.switchSet T).numFreeCircles :=
  (D.rotateSlots (D.switchTurn T)).symm.sumCongr (Equiv.refl _)

variable {D}

namespace Drawing

variable {L : Link} (V : D.Drawing L)

/-- A link with the shadow of a drawn one whose order of heights is reversed exactly at the
crossings in `T`. -/
structure Switching (T : Finset (Fin D.numCrossings)) (L' : Link) where
  /-- The correspondence of components. -/
  component : Fin L.numComponents ≃ Fin L'.numComponents
  shadow_eq : ∀ i, L'.shadow (component i) = L.shadow i
  lt : ∀ c, L'.curve (component (V.strand (switchVisits T (c, false))).1)
      (V.strand (switchVisits T (c, false))).2 2 <
    L'.curve (component (V.strand (switchVisits T (c, true))).1)
      (V.strand (switchVisits T (c, true))).2 2

namespace Switching

variable {V} {T : Finset (Fin D.numCrossings)} {L' : Link} (S : V.Switching T L')

include S in
/-- The switched link is in general position. -/
theorem isGeneric : L'.IsGeneric := by
  have key : ∀ j t, L'.shadow j t = L.shadow (S.component.symm j) t := fun j t => by
    rw [← S.shadow_eq, S.component.apply_symm_apply]
  have keyd : ∀ j t, deriv (L'.shadow j) t = deriv (L.shadow (S.component.symm j)) t := fun j t => by
    rw [← S.shadow_eq, S.component.apply_symm_apply]
  have back : ∀ {p q : Fin L'.numComponents × ℝ},
      (S.component.symm p.1, p.2) = (S.component.symm q.1, q.2) → p = q := fun h =>
    Prod.ext (S.component.symm.injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  refine ⟨fun j t => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩
  · rw [keyd]
    exact V.generic.immersed _ _
  · simp only [key] at h₁ h₂
    exact (V.generic.double (S.component.symm p.1, p.2) (S.component.symm q.1, q.2)
      (S.component.symm r.1, r.2) hp hq hr h₁ h₂).imp back (Or.imp back back)
  · simp only [key] at h
    rw [keyd, keyd]
    exact V.generic.transverse (S.component.symm p.1, p.2) (S.component.symm q.1, q.2) hp hq
      (fun e => hne (back e)) h

/-- Double points correspond. -/
theorem isDoublePoint_component_iff (i : Fin L.numComponents) (t : ℝ) :
    L'.IsDoublePoint (S.component i, t) ↔ L.IsDoublePoint (i, t) := by
  constructor
  · rintro ⟨⟨j, s⟩, hs, hne, he⟩
    obtain ⟨j, rfl⟩ := S.component.surjective j
    refine ⟨(j, s), hs, fun h => hne ⟨congrArg S.component h.1, h.2⟩, ?_⟩
    simpa only [S.shadow_eq] using he
  · rintro ⟨⟨j, s⟩, hs, hne, he⟩
    refine ⟨(S.component j, s), hs, fun h => hne ⟨S.component.injective h.1, h.2⟩, ?_⟩
    simpa only [S.shadow_eq] using he

/-- The strands of the switched diagram on the switched link. -/
def strand (x : Fin D.numCrossings × Bool) : Fin L'.numComponents × ℝ :=
  (S.component (V.strand (switchVisits T x)).1, (V.strand (switchVisits T x)).2)

theorem strand_injective : Function.Injective S.strand := fun _ _ h =>
  (switchVisits_involutive T).injective (V.injective
    (Prod.ext (S.component.injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2 :))

/-- A component meets no crossing exactly when its counterpart meets none. -/
theorem free_component_iff (i : Fin L.numComponents) :
    (∀ x, (V.strand x).1 ≠ i) ↔ ∀ x, (S.strand x).1 ≠ S.component i :=
  ⟨fun h x e => h _ (S.component.injective e), fun h x e => h (switchVisits T x) (by
    show S.component (V.strand (switchVisits T (switchVisits T x))).1 = _
    rw [switchVisits_involutive T x, e])⟩

/-- **The drawing of the switched diagram on the switched link.** -/
def drawing : (D.switchSet T).Drawing L' where
  generic := S.isGeneric
  strand := S.strand
  injective := S.strand_injective
  mem_range := by
    rintro ⟨j, t⟩
    obtain ⟨i, rfl⟩ := S.component.surjective j
    refine Iff.trans ?_ ((V.mem_range (i, t)).trans
      (and_congr_right fun _ => (S.isDoublePoint_component_iff i t).symm))
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact ⟨switchVisits T x, Prod.ext (S.component.injective (Prod.ext_iff.1 hx).1)
        (Prod.ext_iff.1 hx).2⟩
    · rintro ⟨x, hx⟩
      refine ⟨switchVisits T x, ?_⟩
      show (S.component (V.strand (switchVisits T (switchVisits T x))).1,
        (V.strand (switchVisits T (switchVisits T x))).2) = _
      rw [switchVisits_involutive T x, hx]
  meets (c : Fin D.numCrossings) := by
    simp only [strand, S.shadow_eq]
    by_cases hc : c ∈ T <;> simp [switchVisits, hc, V.meets c]
  higher c := S.lt c
  positive (c : Fin D.numCrossings) := by
    simp only [strand, S.shadow_eq, isPositive_switchSet]
    by_cases hc : c ∈ T
    · have hmem : ∀ b, (V.strand (c, b)).2 ∈ Set.Ico (0 : ℝ) 1 := fun b =>
        ((V.mem_range _).1 ⟨_, rfl⟩).1
      have hne := V.generic.transverse (V.strand (c, true)) (V.strand (c, false)) (hmem _) (hmem _)
        (V.injective.ne (by simp)) (V.meets c)
      have hanti : ∀ u v : ℝ × ℝ, Link.planeCross v u = -Link.planeCross u v :=
        fun u v => by simp [Link.planeCross]; ring
      simp only [switchVisits, hc, if_true, Bool.not_true, Bool.not_false]
      rw [hanti, Left.neg_pos_iff, Bool.not_eq_true', ← Bool.not_eq_true, V.positive c, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
    · simp only [switchVisits, hc, if_false]
      exact V.positive c
  next (c : Fin D.numCrossings) b := by
    obtain ⟨c', b', he, h₁, δ, hδ, hδ', hk, hfree⟩ := V.next c (switchVisits T (c, b)).2
    refine ⟨c', (switchVisits T (c', b')).2, ?_, ?_⟩
    · show (D.rotateSlots (D.switchTurn T)).symm
          (D.edge (D.rotateSlots (D.switchTurn T) (c, (D.switchSet T).outSlot c b))) =
        (c', (D.switchSet T).inSlot c' (switchVisits T (c', b')).2)
      rw [Equiv.symm_apply_eq]
      show D.edge (c, (D.switchSet T).outSlot c b + D.switchTurn T c) =
        (c', (D.switchSet T).inSlot c' (switchVisits T (c', b')).2 + D.switchTurn T c')
      refine ((congrArg (fun x => D.edge (c, x)) (outSlot_switchSet T c b)).trans he).trans ?_
      refine Prod.ext rfl ((inSlot_switchSet T c' _).trans (congrArg (D.inSlot c') ?_)).symm
      exact congrArg Prod.snd (switchVisits_involutive T (c', b'))
    · have key : switchVisits T (c', (switchVisits T (c', b')).2) = (c', b') :=
        switchVisits_involutive T (c', b')
      show (S.component (V.strand (switchVisits T (c', (switchVisits T (c', b')).2))).1 =
          S.component (V.strand (switchVisits T (c, b))).1) ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∃ k : ℤ, (V.strand (switchVisits T (c, b))).2 + δ =
          (V.strand (switchVisits T (c', (switchVisits T (c', b')).2))).2 + k) ∧ _
      rw [key]
      exact ⟨congrArg S.component h₁, δ, hδ, hδ', hk,
        fun u hu h => hfree u hu ((S.isDoublePoint_component_iff _ u).1 h)⟩
  free := V.free.trans (Nat.card_congr (S.component.subtypeEquiv S.free_component_iff))
  freeCircle := V.freeCircle.trans (S.component.subtypeEquiv S.free_component_iff)

theorem drawing_freeCircle (k : Fin D.numFreeCircles) :
    (S.drawing.freeCircle k).1 = S.component (V.freeCircle k).1 :=
  rfl

/-- Switching keeps the places of the crossings. -/
theorem crossingPoint_drawing (c : Fin D.numCrossings) :
    S.drawing.crossingPoint c = V.crossingPoint c := by
  show L'.shadow (S.component (V.strand (switchVisits T (c, true))).1)
    (V.strand (switchVisits T (c, true))).2 = L.shadow (V.strand (c, true)).1 (V.strand (c, true)).2
  rw [S.shadow_eq]
  by_cases hc : c ∈ T <;> simp [switchVisits, hc, V.meets c]

/-- Switching keeps the course of each edge and free circle. -/
theorem liesOn_drawing (r : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    (i : Fin L.numComponents) (t : ℝ) :
    S.drawing.LiesOn (D.switchPoint T r) (S.component i, t) ↔ V.LiesOn r (i, t) := by
  rcases r with ⟨c, s⟩ | k
  · obtain ⟨s, rfl⟩ : ∃ s', s' + D.switchTurn T c = s := ⟨s - D.switchTurn T c, sub_add_cancel _ _⟩
    have hpt : D.switchPoint T (.inl (c, s + D.switchTurn T c)) = .inl (c, s) :=
      congrArg Sum.inl ((D.rotateSlots (D.switchTurn T)).symm_apply_apply (c, s))
    rw [hpt]
    set b : Bool := decide (s + D.switchTurn T c = 1 ∨ s + D.switchTurn T c = 3) with hb
    set b' : Bool := decide (s = 1 ∨ s = 3) with hb'
    have hswap : switchVisits T (c, b') = (c, b) := by
      rw [switchVisits, hb, hb']
      by_cases hc : c ∈ T
      · rcases hp : D.isPositive c <;> fin_cases s <;> simp [switchTurn, hc, hp]
      · simp [switchTurn, hc]
    have hdir : s = (D.switchSet T).outSlot c b' ↔
        s + D.switchTurn T c = D.outSlot c b := by
      rw [← add_left_inj (D.switchTurn T c), outSlot_switchSet,
        show (if c ∈ T then !b' else b') = b from congrArg Prod.snd hswap]
    show (S.component i = S.component (V.strand (switchVisits T (c, b'))).1 ∧ ∃ δ : ℝ, 0 < δ ∧
      (∃ k : ℤ, t = (V.strand (switchVisits T (c, b'))).2 +
        (if s = (D.switchSet T).outSlot c b' then 1 else -1) * δ + k) ∧ ∀ ε ∈ Set.Ioc 0 δ,
          ¬L'.IsDoublePoint (S.component i, (V.strand (switchVisits T (c, b'))).2 +
            (if s = (D.switchSet T).outSlot c b' then 1 else -1) * ε)) ↔
      (i = (V.strand (c, b)).1 ∧ ∃ δ : ℝ, 0 < δ ∧
      (∃ k : ℤ, t = (V.strand (c, b)).2 +
        (if s + D.switchTurn T c = D.outSlot c b then 1 else -1) * δ + k) ∧ ∀ ε ∈ Set.Ioc 0 δ,
          ¬L.IsDoublePoint (i, (V.strand (c, b)).2 +
            (if s + D.switchTurn T c = D.outSlot c b then 1 else -1) * ε))
    simp only [hswap, hdir, EmbeddingLike.apply_eq_iff_eq]
    exact and_congr_right fun _ => exists_congr fun δ => and_congr_right fun _ =>
      and_congr_right fun _ => forall₂_congr fun ε _ =>
        not_congr (S.isDoublePoint_component_iff _ _)
  · show S.component i = S.component (V.freeCircle k).1 ↔ i = (V.freeCircle k).1
    exact S.component.injective.eq_iff

/-- Switching keeps edges inside a set of the plane. -/
theorem edgeInside_drawing (x : Fin D.numCrossings × Fin 4) (U : Set (ℝ × ℝ)) :
    S.drawing.EdgeInside ((D.rotateSlots (D.switchTurn T)).symm x) U ↔ V.EdgeInside x U := by
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · have := h _ ((S.liesOn_drawing (.inl x) p.1 p.2).2 hp)
    rwa [S.shadow_eq] at this
  · obtain ⟨i, hi⟩ := S.component.surjective p.1
    obtain ⟨j, t⟩ := p
    obtain rfl : S.component i = j := hi
    rw [S.shadow_eq]
    exact h (i, t) ((S.liesOn_drawing (.inl x) i t).1 hp)

/-- Switched drawings of drawings that agree outside a set agree there, if the switched links
have the same points over its complement and agree where the first two do. -/
theorem agreesOutside_drawing {E : LinkDiagram} {M M' : Link} {W : E.Drawing M}
    {U : Finset (Fin E.numCrossings)} (S' : W.Switching U M') {O : Set (ℝ × ℝ)}
    {s : Finset (Fin D.numCrossings)} {s' : Finset (Fin E.numCrossings)}
    {e : Fin D.numCrossings → Fin E.numCrossings}
    {f : Fin D.numFreeCircles → (Fin E.numCrossings × Fin 4) ⊕ Fin E.numFreeCircles}
    (h : V.AgreesOutside W O s s' e f)
    (himage : L'.image \ cylinderOver O = M'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin M.numComponents × ℝ), L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = M.curve q.1 q.2 →
      L'.curve (S.component p.1) p.2 = M'.curve (S'.component q.1) q.2) :
    S.drawing.AgreesOutside S'.drawing O s s' e (fun k => E.switchPoint U (f k)) := by
  obtain ⟨hcross, hs, hs', hcircle, -⟩ := h
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun k => ?_, himage⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hcross c hc
    exact ⟨h₁, fun hmem => h₂ (S.crossingPoint_drawing c ▸ hmem),
      (S'.crossingPoint_drawing (e c)).trans (h₃.trans (S.crossingPoint_drawing c).symm)⟩
  · exact (S.crossingPoint_drawing c).symm ▸ hs c hc
  · exact (S'.crossingPoint_drawing c).symm ▸ hs' c hc
  · obtain ⟨p, q, hp, hq, hout, heq⟩ := hcircle k
    exact ⟨(S.component p.1, p.2), (S'.component q.1, q.2),
      (S.liesOn_drawing (.inr k) p.1 p.2).2 hp, (S'.liesOn_drawing _ q.1 q.2).2 hq,
      by rwa [S.shadow_eq], hpoint p q hout heq⟩

end Switching

end Drawing

end Canon.LinkDiagram

end
