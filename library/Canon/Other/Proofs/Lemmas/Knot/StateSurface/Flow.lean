import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sides

/-!
# Flows on the state graph and their potentials

A circulation on the edges of a planar code flows through the band of each crossing from one arc
of the `A`-smoothing to the other, and its potential is a function of the faces of any set of
bands outside which the band flows vanish. So a side of a circle gives a function of the regions,
and two bands on one side whose far ends are joined avoiding the circle give a function that
changes at these two bands only.
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The flow out of the arc of the `A`-smoothing through a slot. -/
def arcFlow (z : Fin D.numCrossings × Fin 4 → ℝ) (x : Fin D.numCrossings × Fin 4) : ℝ :=
  z x + z (D.arcPartner false x)

/-- The indicator of the two slots of an arc. -/
def arcIndicator (a x : Fin D.numCrossings × Fin 4) : ℝ :=
  (if x = a then 1 else 0) + (if x = D.arcPartner false a then 1 else 0)

variable {D} {S : Finset (Fin D.numCrossings)}

/-- The arc partner is an involution. -/
theorem arcPartner_false_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.arcPartner false x = y ↔ x = D.arcPartner false y :=
  (Function.Involutive.eq_iff (D.arcPartner_arcPartner false))

/-- A circulation with no band flow outside `S` has a potential on the faces of `S`, which changes
along a side by the flows of the bands on that side. -/
theorem IsPlanar.exists_facePotential (hD : D.IsPlanar) {z : Fin D.numCrossings × Fin 4 → ℝ}
    (hz : ∀ x, z (D.edge x) = -z x) (hbal : ∀ c, D.arcFlow z (c, 0) + D.arcFlow z (c, 2) = 0)
    (hS : ∀ c ∉ S, D.arcFlow z (c, 0) = 0) :
    ∃ ψ : D.GluedFace S → ℝ, (∀ x, ψ (D.leftFace S x) - ψ (Quotient.mk _ x) = z x) ∧
      ∀ x, D.FacesBand (D.nextSlot x) →
        ψ (D.leftFace S (D.nextSlot x)) - ψ (D.leftFace S x) = D.arcFlow z (D.nextSlot x) := by
  have hsum : ∀ c, ∑ s, z (c, s) = 0 := fun c => by
    have := hbal c
    simp only [arcFlow, arcPartner_false_apply] at this
    rw [Fin.sum_univ_four]
    simp at this
    linarith
  obtain ⟨ψ, h1, h2⟩ := hD.exists_potential hz hsum
  have hturn : ∀ x, ψ (D.turn x) = ψ x + z x := fun x => by
    have := h1 (D.edge x)
    rw [D.edge_edge] at this
    rw [this, ← h2]; ring
  have hresp : ∀ a b, D.faceGlueSetoid S a b → ψ a = ψ b := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      rcases hr with rfl | ⟨c, hc, rfl, rfl⟩
      · exact (h1 a).symm
      · have e0 : ψ (c, 1) = ψ (c, 0) + z (c, 0) := hturn (c, 0)
        have e1 : ψ (c, 2) = ψ (c, 1) + z (c, 1) := hturn (c, 1)
        have := hS c hc
        simp [arcFlow, arcPartner_false_apply] at this
        linarith
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ i1 i2 => exact i1.trans i2
  refine ⟨Quotient.lift ψ hresp, fun x => ?_, fun x hx => ?_⟩
  · show ψ (D.turn x) - ψ x = z x
    rw [hturn]; ring
  · rw [leftFace_eq_edge S x]
    show ψ (D.turn (D.nextSlot x)) - ψ (D.edge x) = _
    rw [nextSlot_apply] at hx ⊢
    generalize D.edge x = y at hx ⊢
    obtain ⟨c, s⟩ := y
    fin_cases s <;> simp [FacesBand, arcPartner_false_apply, arcFlow] at hx ⊢
    · rw [hturn, show ψ (c, 1) = ψ (c, 0) + z (c, 0) from hturn (c, 0)]; ring
    · rw [hturn, show ψ (c, 3) = ψ (c, 2) + z (c, 2) from hturn (c, 2)]; ring

open scoped Classical in
/-- Each side has a function of the regions that is greater by one on that side than behind it,
and jumps across no other circle. -/
theorem IsPlanar.exists_sidePotential (hD : D.IsPlanar) (O : D.Side) :
    ∃ ψ : D.GluedFace ∅ → ℝ, ∀ x, ψ (D.leftFace ∅ x) - ψ (Quotient.mk _ x) =
      (if D.side x = O then 1 else 0) - (if D.side (D.edge x) = O then 1 else 0) := by
  let z : Fin D.numCrossings × Fin 4 → ℝ := fun x =>
    (if D.side x = O then 1 else 0) - (if D.side (D.edge x) = O then 1 else 0)
  have hflow : ∀ x, D.arcFlow z x = 0 := fun x => by
    have h : D.side x = D.side (D.edge (D.arcPartner false x)) := by
      rw [← side_arcPartner, D.arcPartner_arcPartner]
    simp only [arcFlow, z, side_arcPartner x, ← h]
    ring
  obtain ⟨ψ, hψ, -⟩ := hD.exists_facePotential (S := ∅) (z := z)
    (fun x => by simp only [z, D.edge_edge]; ring)
    (fun c => by simp [hflow]) fun c _ => hflow _
  exact ⟨ψ, hψ⟩

/-- Two slots on one circle are joined by a flow along it. -/
theorem exists_transport {a b : Fin D.numCrossings × Fin 4} (h : D.circleAt a = D.circleAt b) :
    ∃ z : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, z (D.edge x) = -z x) ∧
      ∀ x, D.arcFlow z x = D.arcIndicator a x - D.arcIndicator b x := by
  have key : ∀ k a, ∃ z : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, z (D.edge x) = -z x) ∧
      ∀ x, D.arcFlow z x = D.arcIndicator a x - D.arcIndicator (D.nextSlot^[k] a) x := by
    intro k
    induction k with
    | zero => exact fun a => ⟨0, by simp, fun x => by simp [arcFlow]⟩
    | succ k ih =>
      intro a
      obtain ⟨z, hz, hz'⟩ := ih (D.nextSlot a)
      obtain ⟨δ, hδ⟩ : ∃ δ : (Fin D.numCrossings × Fin 4) → (Fin D.numCrossings × Fin 4) → ℝ,
          ∀ a x, δ a x = if x = a then 1 else 0 := ⟨_, fun _ _ => rfl⟩
      have hP : ∀ a x, δ a (D.arcPartner false x) = δ (D.arcPartner false a) x := fun a x => by
        rw [hδ, hδ]; exact if_congr arcPartner_false_eq_iff rfl rfl
      have hE : ∀ a x, δ a (D.edge x) = δ (D.edge a) x := fun a x => by
        rw [hδ, hδ]
        exact if_congr ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩ rfl rfl
      have hI : ∀ a x, D.arcIndicator a x = δ a x + δ (D.arcPartner false a) x := fun a x => by
        rw [arcIndicator, hδ, hδ]
      refine ⟨fun x => z x + (δ a x - δ (D.edge a) x), fun x => ?_, fun x => ?_⟩
      · simp only [hz, hE, D.edge_edge]
        ring
      · have := hz' x
        simp only [arcFlow, hI, hP, nextSlot_apply, D.arcPartner_arcPartner,
          Function.iterate_succ_apply] at this ⊢
        linarith
  rcases circleAt_eq_iff.1 h with h | h
  · obtain ⟨k, hk⟩ := exists_iterate_eq h.symm
    exact hk ▸ key k a
  · obtain ⟨k, hk⟩ := exists_iterate_eq
      ((side_arcPartner a).trans h.symm : D.side (D.arcPartner false a) = D.side b)
    obtain ⟨z, hz, hz'⟩ := key k (D.arcPartner false a)
    refine ⟨z, hz, fun x => ?_⟩
    rw [hz', hk]
    simp [arcIndicator, D.arcPartner_arcPartner, add_comm]

/-- The indicator of an arc adds up to one over the two arcs of its crossing and to zero over
those of another. -/
theorem arcIndicator_add (a : Fin D.numCrossings × Fin 4) (c : Fin D.numCrossings) :
    D.arcIndicator a (c, 0) + D.arcIndicator a (c, 2) = if a.1 = c then 1 else 0 := by
  obtain ⟨d, s⟩ := a
  by_cases h : d = c
  · subst h; fin_cases s <;> simp [arcIndicator, arcPartner_false_apply]
  · fin_cases s <;> simp [arcIndicator, arcPartner_false_apply, h, Ne.symm h]

/-- The indicator of an arc vanishes away from its two slots. -/
theorem arcIndicator_ne_zero {a x : Fin D.numCrossings × Fin 4} (h : D.arcIndicator a x ≠ 0) :
    x = a ∨ x = D.arcPartner false a := by
  by_contra hc
  push Not at hc
  simp [arcIndicator, hc.1, hc.2] at h

/-- Slots that are linked avoiding a circle `v`: on one circle, or at the two ends of a band of
`S` that does not reach `v`. -/
def Linked (S : Finset (Fin D.numCrossings)) (v : Sym2 D.Side) :
    (Fin D.numCrossings × Fin 4) → (Fin D.numCrossings × Fin 4) → Prop :=
  Relation.EqvGen fun a b => D.circleAt a = D.circleAt b ∨
    (b = D.arcPartner true a ∧ a.1 ∈ S ∧ D.circleAt a ≠ v ∧ D.circleAt b ≠ v)

/-- Linked slots are joined by a flow through the bands of `S` that do not reach `v`. -/
theorem Linked.exists_flow {v : Sym2 D.Side} {a b : Fin D.numCrossings × Fin 4}
    (h : Linked S v a b) :
    ∃ z β : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, z (D.edge x) = -z x) ∧
      (∀ x, D.arcFlow z x = D.arcIndicator a x - D.arcIndicator b x + β x) ∧
      (∀ c, β (c, 0) + β (c, 2) = 0) ∧ ∀ x, β x ≠ 0 → x.1 ∈ S ∧ D.circleAt x ≠ v := by
  induction h with
  | rel a b hr =>
    rcases hr with hr | ⟨rfl, ha, hav, hbv⟩
    · obtain ⟨z, hz, hz'⟩ := exists_transport hr
      exact ⟨z, 0, hz, fun x => by simp [hz'], by simp, by simp⟩
    · refine ⟨0, fun x => D.arcIndicator (D.arcPartner true a) x - D.arcIndicator a x, by simp,
        fun x => by simp [arcFlow], fun c => ?_, fun x hx => ?_⟩
      · have := arcIndicator_add a c
        have := arcIndicator_add (D.arcPartner true a) c
        rw [D.arcPartner_fst] at this
        linarith
      · have h' : D.arcIndicator (D.arcPartner true a) x ≠ 0 ∨ D.arcIndicator a x ≠ 0 := by
          by_contra hc
          push Not at hc
          simp [hc.1, hc.2] at hx
        rcases h' with h' | h' <;> rcases arcIndicator_ne_zero h' with rfl | rfl <;>
          simp [circleAt_arcPartner, arcPartner_fst, ha, hav, hbv]
  | refl a => exact ⟨0, 0, by simp, fun x => by simp [arcFlow], by simp, by simp⟩
  | symm a b _ ih =>
    obtain ⟨z, β, hz, hz', hb, hs⟩ := ih
    exact ⟨-z, -β, fun x => by simp [hz], fun x => by
      have := hz' x; simp [arcFlow] at this ⊢; linarith,
      fun c => by have := hb c; simp; linarith, fun x hx => hs x (by simpa using hx)⟩
  | trans a b c _ _ i1 i2 =>
    obtain ⟨z, β, hz, hz', hb, hs⟩ := i1
    obtain ⟨z₂, β₂, hz₂, hz₂', hb₂, hs₂⟩ := i2
    exact ⟨z + z₂, β + β₂, fun x => by simp [hz, hz₂]; ring, fun x => by
      have := hz' x; have := hz₂' x; simp [arcFlow] at *; linarith,
      fun d => by have := hb d; have := hb₂ d; simp; linarith, fun x hx => by
      by_cases h : β x = 0
      · exact hs₂ x (by simpa [h] using hx)
      · exact hs x h⟩

/-- Two bands of `S` on one side with far ends linked avoiding the circle give a function of the
faces of `S` that changes along this side at these two bands only. -/
theorem IsPlanar.exists_potential_of_linked (hD : D.IsPlanar) (hA : D.IsAAdequate)
    {i w : Fin D.numCrossings × Fin 4} (hi : D.FacesBand i) (hw : D.FacesBand w)
    (hiS : i.1 ∈ S) (hwS : w.1 ∈ S) (hs : D.side i = D.side w)
    (hl : Linked S (D.circleAt i) (D.arcPartner true i) (D.arcPartner true w)) :
    ∃ ψ : D.GluedFace S → ℝ, ∀ y, D.side y = D.side i →
      ψ (D.leftFace S (D.nextSlot y)) - ψ (D.leftFace S y) =
        (if D.nextSlot y = w then 1 else 0) - if D.nextSlot y = i then 1 else 0 := by
  obtain ⟨zl, β, hzl, hzl', hb, hβ⟩ := hl.exists_flow
  obtain ⟨zt, hzt, hzt'⟩ := exists_transport (circleAt_eq_of_side_eq hs.symm)
  let Q := D.arcPartner true
  have hflow : ∀ x, D.arcFlow (zl + zt) x = (D.arcIndicator (Q i) x - D.arcIndicator i x) +
      (D.arcIndicator w x - D.arcIndicator (Q w) x) + β x := fun x => by
    have := hzl' x; have := hzt' x; simp [arcFlow] at *; linarith
  obtain ⟨ψ, -, hψ⟩ := hD.exists_facePotential (S := S) (z := zl + zt)
    (fun x => by simp [hzl, hzt]; ring)
    (fun c => by
      rw [hflow, hflow]
      have h1 := arcIndicator_add i c; have h2 := arcIndicator_add w c
      have h3 := arcIndicator_add (Q i) c; have h4 := arcIndicator_add (Q w) c; have h5 := hb c
      rw [show (Q i).1 = i.1 from rfl] at h3
      rw [show (Q w).1 = w.1 from rfl] at h4
      linarith)
    fun c hc => by
      have hz : ∀ a, a.1 ≠ c → D.arcIndicator a (c, 0) = 0 := fun a ha => by
        by_contra h
        rcases arcIndicator_ne_zero h with h | h
        · exact ha (congrArg Prod.fst h).symm
        · exact ha (congrArg Prod.fst h).symm
      have hβ0 : β (c, 0) = 0 := by_contra fun h => hc (hβ _ h).1
      have h1 : i.1 ≠ c := fun h => hc (h ▸ hiS)
      have h2 : w.1 ≠ c := fun h => hc (h ▸ hwS)
      rw [hflow, hz i h1, hz w h2, hz (Q i) h1, hz (Q w) h2, hβ0]
      ring
  refine ⟨ψ, fun y hy => ?_⟩
  have hside : D.side (D.nextSlot y) = D.side i := (side_nextSlot y).trans hy
  by_cases hf : D.FacesBand (D.nextSlot y)
  · rw [hψ y hf, hflow]
    generalize D.nextSlot y = u at hf hside ⊢
    have hu : D.circleAt u = D.circleAt i := circleAt_eq_of_side_eq hside
    have hQ : ∀ a, D.circleAt a = D.circleAt i → D.arcIndicator (Q a) u = 0 := fun a ha => by
      by_contra h
      refine hA.circleAt_ne a ?_
      rcases arcIndicator_ne_zero h with h | h <;> rw [h] at hu
      · exact hu.trans ha.symm
      · rw [circleAt_arcPartner] at hu
        exact hu.trans ha.symm
    have hown : ∀ a, D.FacesBand a → D.arcIndicator a u = if u = a then 1 else 0 := fun a ha => by
      have : u ≠ D.arcPartner false a := fun h => (facesBand_arcPartner a).1 (h ▸ hf) ha
      simp [arcIndicator, this]
    have hβ0 : β u = 0 := by_contra fun h => (hβ _ h).2 hu
    rw [hQ i rfl, hQ w (circleAt_eq_of_side_eq hs.symm), hown i hi, hown w hw, hβ0]
    ring
  · have h1 : D.nextSlot y ≠ w := fun h => hf (by rwa [h])
    have h2 : D.nextSlot y ≠ i := fun h => hf (by rwa [h])
    rw [leftFace_nextSlot y fun h => hf h.1, sub_self, if_neg h1, if_neg h2, sub_self]

end Canon.UnorientedDiagram

end
