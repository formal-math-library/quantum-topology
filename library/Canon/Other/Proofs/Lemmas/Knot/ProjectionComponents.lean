import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Slots

/-!
# Components of a diagram and of the link

A diagram of a link has as many components as the link: the visits of one component of the link
to crossings form one cycle of edges and opposite slots.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram}

/-- Whether a slot lies on the upper strand. -/
def isUpper (x : Fin D.numCrossings × Fin 4) : Bool := ![false, true, false, true] x.2

lemma isUpper_outSlot (c : Fin D.numCrossings) (b : Bool) :
    isUpper (c, D.outSlot c b) = b := by
  unfold isUpper outSlot
  cases b <;> cases D.isPositive c <;> rfl

lemma isUpper_inSlot (c : Fin D.numCrossings) (b : Bool) :
    isUpper (c, D.inSlot c b) = b := by
  unfold isUpper inSlot
  cases b <;> cases D.isPositive c <;> rfl

lemma isUpper_opposite (x : Fin D.numCrossings × Fin 4) :
    isUpper (D.opposite x) = isUpper x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> rfl

lemma opposite_inSlot (c : Fin D.numCrossings) (b : Bool) :
    D.opposite (c, D.inSlot c b) = (c, D.outSlot c b) := by
  unfold UnorientedDiagram.opposite inSlot outSlot
  cases b <;> cases D.isPositive c <;> rfl

lemma eq_outSlot_of_isOutgoing {x : Fin D.numCrossings × Fin 4} (h : D.isOutgoing x = true) :
    x = (x.1, D.outSlot x.1 (isUpper x)) := by
  obtain ⟨c, s⟩ := x
  unfold isOutgoing at h
  unfold isUpper outSlot
  fin_cases s <;> rcases hb : D.isPositive c <;> simp_all

/-- The slots on one strand of a crossing are joined through the crossing. -/
lemma eq_or_eq_opposite_of_isUpper {x : Fin D.numCrossings × Fin 4} :
    x = (x.1, D.outSlot x.1 (isUpper x)) ∨ x = D.opposite (x.1, D.outSlot x.1 (isUpper x)) := by
  obtain ⟨c, s⟩ := x
  unfold UnorientedDiagram.opposite isUpper outSlot
  fin_cases s <;> rcases hb : D.isPositive c <;> simp

namespace IsProjectionOf

variable {L : Link} {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}

/-- A strand of a crossing reaches every strand on the same component by edges and crossings. -/
lemma rel_of_component_eq (hinj : Function.Injective strand)
    (hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hedge : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      (strand (c', b')).1 = (strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
        ∀ u ∈ Set.Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
          ¬ L.IsDoublePoint ((strand (c, b)).1, u))
    {x y : Fin D.numCrossings × Bool} (h : (strand x).1 = (strand y).1) :
    generatedSetoid D.edge D.opposite (x.1, D.outSlot x.1 x.2) (y.1, D.outSlot y.1 y.2) := by
  classical
  let G := generatedSetoid D.edge D.opposite
  -- the visits met going forwards from `x` until the parameter of `y` is reached
  suffices key : ∀ (n : ℕ) (x : Fin D.numCrossings × Bool) (b : ℝ),
      (strand x).1 = (strand y).1 → (∃ k : ℤ, b = (strand y).2 + k) → (strand x).2 < b →
      b ≤ (strand x).2 + 1 →
      (Finset.univ.filter fun z => (strand z).1 = (strand y).1 ∧
        ∃ k : ℤ, (strand z).2 + k ∈ Set.Ioo (strand x).2 b).card ≤ n →
      G (x.1, D.outSlot x.1 x.2) (y.1, D.outSlot y.1 y.2) by
    have h₁ := Int.lt_floor_add_one ((strand x).2 - (strand y).2)
    have h₂ := Int.floor_le ((strand x).2 - (strand y).2)
    exact key _ x _ h ⟨⌊(strand x).2 - (strand y).2⌋ + 1, rfl⟩ (by push_cast; linarith)
      (by push_cast; linarith) le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x b hx hb hlt hb₁ hn
    obtain ⟨c', b', he, hc, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := hedge x.1 x.2
    have hstep : G (x.1, D.outSlot x.1 x.2) (c', D.outSlot c' b') :=
      .trans _ _ _ (.rel _ _ (Or.inl he)) (.rel _ _ (Or.inr (opposite_inSlot c' b')))
    have hδb : (strand x).2 + δ ≤ b := by
      by_contra hcon
      obtain ⟨m, hm⟩ := hb
      refine hgap b ⟨hlt, lt_of_not_ge hcon⟩ ?_
      rw [hm]
      refine ((L.isDoublePoint_iff_of_eq_add_int _ _ m).2 ?_)
      rw [hx]
      exact ((hrange (strand y)).1 ⟨y, rfl⟩).2
    rcases hδb.eq_or_lt with heq | hlt'
    · obtain ⟨m, hm⟩ := hb
      obtain ⟨h₁, h₂⟩ := ((hrange (strand (c', b'))).1 ⟨_, rfl⟩).1
      obtain ⟨h₃, h₄⟩ := ((hrange (strand y)).1 ⟨_, rfl⟩).1
      have hkm : (m : ℝ) - k = (strand (c', b')).2 - (strand y).2 := by linarith
      have hz : m - k = 0 := by
        have l₁ : ((m - k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
        have l₂ : ((-1 : ℤ) : ℝ) < (m - k : ℤ) := by push_cast; linarith
        have := Int.cast_lt.1 l₁
        have := Int.cast_lt.1 l₂
        omega
      have hzr : (m : ℝ) - k = 0 := by exact_mod_cast hz
      obtain rfl : (c', b') = y := hinj (Prod.ext (hc.trans hx) (by linarith))
      exact hstep
    · let S := fun (a b : ℝ) => Finset.univ.filter fun z => (strand z).1 = (strand y).1 ∧
        ∃ k : ℤ, (strand z).2 + k ∈ Set.Ioo a b
      have hlt'' : (strand (c', b')).2 < b - k := by linarith
      have hsub : S (strand (c', b')).2 (b - k) ⊆ (S (strand x).2 b).erase (c', b') := by
        intro z hz
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨hz₁, m, hm₁, hm₂⟩ := hz
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · rintro rfl
          -- a copy of the same visit would lie beyond one period
          have h₁ := Int.cast_lt.1 (show ((0 : ℤ) : ℝ) < m by push_cast; linarith)
          have h₂ := Int.cast_lt.1 (show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
          omega
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hz₁, m + k, by push_cast; linarith, by push_cast; linarith⟩
      have hmem : (c', b') ∈ S (strand x).2 b := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc.trans hx, k, by linarith, by linarith⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at hcard
      have hpos := Finset.card_pos.2 ⟨_, hmem⟩
      obtain ⟨m, hm⟩ := hb
      have hn' : (S (strand x).2 b).card ≤ n := hn
      exact .trans _ _ _ hstep (ih (n - 1) (by omega) (c', b') (b - k) (hc.trans hx)
        ⟨m - k, by push_cast; linarith⟩ hlt'' (by linarith)
        (show (S (strand (c', b')).2 (b - k)).card ≤ n - 1 by omega))

/-- The component of the link that the strand through a slot lies on. -/
def component (strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ)
    (x : Fin D.numCrossings × Fin 4) : Fin L.numComponents :=
  (strand (x.1, isUpper x)).1

/-- Slots joined by edges and straight passage lie on one component of the link. -/
lemma component_eq_of_rel
    (hedge : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      (strand (c', b')).1 = (strand (c, b)).1)
    {x y : Fin D.numCrossings × Fin 4} (h : generatedSetoid D.edge D.opposite x y) :
    component strand x = component strand y := by
  have hout : ∀ x, D.isOutgoing x = true →
      component strand (D.edge x) = component strand x := by
    intro x hx
    obtain ⟨c', b', he, hc⟩ := hedge x.1 (isUpper x)
    rw [← eq_outSlot_of_isOutgoing hx] at he
    simpa only [he, component, isUpper_inSlot] using hc
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · by_cases hx : D.isOutgoing x = true
      · exact (hout x hx).symm
      · have h := hout (D.edge x) (by rw [isOutgoing_edge]; simpa using hx)
        rwa [D.edge_edge] at h
    · show _ = (strand (x.1, isUpper (D.opposite x))).1
      rw [isUpper_opposite]
      rfl
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The two strands at a crossing lie on one component of the diagram exactly when they lie on
one component of the link. -/
lemma componentSetoid_crossing_iff (hinj : Function.Injective strand)
    (hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hedge : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      (strand (c', b')).1 = (strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
        ∀ u ∈ Set.Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
          ¬ L.IsDoublePoint ((strand (c, b)).1, u))
    (c : Fin D.numCrossings) :
    generatedSetoid D.edge D.opposite (c, 0) (c, 1) ↔ (strand (c, false)).1 = (strand (c, true)).1 := by
  constructor
  · intro h
    simpa [component, isUpper] using component_eq_of_rel (strand := strand) (fun c b =>
      let ⟨c', b', he, hc, _⟩ := hedge c b
      ⟨c', b', he, hc⟩) h
  · intro h
    have h1 := rel_of_component_eq hinj hrange hedge (x := (c, false)) (y := (c, true)) h
    have e0 : generatedSetoid D.edge D.opposite (c, 0) (c, D.outSlot c false) :=
      .rel _ _ (Or.inr (by simp [UnorientedDiagram.opposite, outSlot]))
    have e1 : generatedSetoid D.edge D.opposite (c, D.outSlot c true) (c, 1) := by
      cases hp : D.isPositive c
      · exact .rel _ _ (Or.inr (by simp [UnorientedDiagram.opposite, outSlot, hp]))
      · simp [outSlot, hp]
    exact .trans _ _ _ e0 (.trans _ _ _ h1 e1)

/-- A diagram of a link has the same number of components as the link. -/
theorem numComponents_eq (hD : D.IsProjectionOf L) : D.numComponents = L.numComponents := by
  classical
  obtain ⟨-, strand, hinj, hrange, -, hedge, hfree⟩ := hD
  let G := generatedSetoid D.edge D.opposite
  have hinv : ∀ x y, G x y → component strand x = component strand y := fun x y =>
    component_eq_of_rel fun c b =>
      let ⟨c', b', he, hc, _⟩ := hedge c b
      ⟨c', b', he, hc⟩
  have hto : ∀ x, G x (x.1, D.outSlot x.1 (isUpper x)) := fun x =>
    eq_or_eq_opposite_of_isUpper.elim (fun h => h ▸ .refl _)
      fun h => .rel _ _ (Or.inr (by rw [h, D.opposite_involutive, ← h]))
  let f : Quotient G → {i : Fin L.numComponents // ∃ x, (strand x).1 = i} :=
    Quotient.lift (fun x => ⟨component strand x, _, rfl⟩) fun x y h => Subtype.ext (hinv x y h)
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, ?_⟩
    · induction p using Quotient.inductionOn with | _ x => ?_
      induction q using Quotient.inductionOn with | _ y => ?_
      exact Quotient.sound (.trans _ _ _ (hto x) (.trans _ _ _
        (rel_of_component_eq hinj hrange hedge (x := (x.1, isUpper x)) (y := (y.1, isUpper y))
          (congrArg Subtype.val h)) (.symm _ _ (hto y))))
    · rintro ⟨i, x, rfl⟩
      exact ⟨Quotient.mk G (x.1, D.outSlot x.1 x.2),
        Subtype.ext (show (strand (x.1, isUpper (x.1, D.outSlot x.1 x.2))).1 = (strand x).1 by
          rw [isUpper_outSlot])⟩
  have hopp : Function.Injective D.opposite :=
    D.opposite_involutive.injective
  rw [UnorientedDiagram.numComponents, numClassesUnder_eq_card_quotient D.edge_injective hopp,
    Nat.card_eq_of_bijective f hf, hfree, ← Nat.card_sum]
  refine (Nat.card_congr ?_).trans (Nat.card_fin _)
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => not_exists.symm)).trans
    (Equiv.sumCompl fun i => ∃ x, (strand x).1 = i)

end IsProjectionOf

/-- A diagram that represents a link has the same number of components. -/
theorem Represents.numComponents_eq {L : Link} (hD : D.Represents L) :
    D.numComponents = L.numComponents := by
  obtain ⟨M, ⟨e, -⟩, hM⟩ := hD
  rw [hM.numComponents_eq]
  simpa using (Fintype.card_congr e).symm

/-- The diagrams of knots are knot diagrams. -/
theorem Represents.isKnotDiagram_iff {L : Link} (hD : D.Represents L) :
    D.IsKnotDiagram ↔ L.IsKnot := by
  rw [UnorientedDiagram.IsKnotDiagram, hD.numComponents_eq, Link.IsKnot]

end LinkDiagram

end Canon
