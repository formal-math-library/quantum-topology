import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction

/-!
# State circles of a diagram with one crossing smoothed

The circles of a state of the smoothed diagram are the circles of the corresponding state of the
diagram itself: those that lie wholly at the smoothed crossing have become free circles.
-/

open Finset

namespace Canon

variable {α : Type*} {f h k : α → α}

/-- Two maps that agree on the whole class of a point give it the same class. -/
theorem generatedSetoid_iff_of_eqOn {P : α → Prop} (hk : k.Involutive)
    (heq : ∀ y, P y → h y = k y) {x : α} (hall : ∀ y, generatedSetoid f h x y → P y)
    {y : α} : generatedSetoid f h x y ↔ generatedSetoid f k x y := by
  constructor
  · intro hy
    have key : ∀ a b, generatedSetoid f h a b → generatedSetoid f h x a →
        generatedSetoid f k a b := by
      intro a b hab
      induction hab with
      | rel a b r =>
        intro ha
        rcases r with rfl | rfl
        · exact .rel _ _ (.inl rfl)
        · exact .rel _ _ (.inr (heq a (hall a ha)).symm)
      | refl a => exact fun _ => .refl _
      | symm a b hab ih => exact fun hb => .symm _ _ (ih (.trans _ _ _ hb (.symm _ _ hab)))
      | trans a b c hab _ i1 i2 => exact fun ha => .trans _ _ _ (i1 ha) (i2 (.trans _ _ _ ha hab))
    exact key x y hy (.refl x)
  · intro hy
    have key : ∀ a b, generatedSetoid f k a b →
        (generatedSetoid f h x a ↔ generatedSetoid f h x b) := by
      intro a b hab
      induction hab with
      | rel a b r =>
        rcases r with rfl | rfl
        · exact ⟨fun ha => .trans _ _ _ ha (.rel _ _ (.inl rfl)),
            fun hb => .trans _ _ _ hb (.symm _ _ (.rel _ _ (.inl rfl)))⟩
        · exact ⟨fun ha => .trans _ _ _ ha (.rel _ _ (.inr (heq a (hall a ha)))),
            fun hb => .trans _ _ _ hb (.rel _ _ (.inr (by rw [heq _ (hall _ hb), hk])))⟩
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ i1 i2 => exact i1.trans i2
    exact (key x y hy).1 (.refl x)

namespace UnorientedDiagram

variable (D : UnorientedDiagram) (c : Fin D.numCrossings) (b : Bool)

/-- The state of `D` that restricts to `B'` away from `c` and smooths `c` as `b` says. -/
def extendState (B' : Finset (Fin (D.numCrossings - 1))) : Finset (Fin D.numCrossings) :=
  univ.filter fun d => if h : d = c then b = true else skipEquiv c ⟨d, h⟩ ∈ B'

theorem mem_extendState_self (B' : Finset (Fin (D.numCrossings - 1))) :
    c ∈ D.extendState c b B' ↔ b = true := by simp [extendState]

theorem mem_extendState (B' : Finset (Fin (D.numCrossings - 1))) {d : Fin D.numCrossings}
    (hd : d ≠ c) : d ∈ D.extendState c b B' ↔ skipEquiv c ⟨d, hd⟩ ∈ B' := by
  simp [extendState, hd]

/-- Smoothing `c` first or in the state gives the same circles. -/
theorem stateCircles_smooth (B' : Finset (Fin (D.numCrossings - 1))) :
    (D.smooth c b).stateCircles B' = D.stateCircles (D.extendState c b B') := by
  set B := D.extendState c b B'
  set g := D.smoothPartner B
  let ι : Fin (D.numCrossings - 1) × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun y => ((D.slotsAway c).symm y : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c})
  have hι : ι.Injective := Subtype.val_injective.comp (D.slotsAway c).symm.injective
  have hrange : ∀ x, x ∈ Set.range ι ↔ x.1 ≠ c := fun x =>
    ⟨fun ⟨y, hy⟩ => hy ▸ ((D.slotsAway c).symm y).2, fun hx => ⟨D.slotsAway c ⟨x, hx⟩, by simp [ι]⟩⟩
  let h : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun x => if x.1 = c then g x else x
  have H : IsStopAt g h ι :=
    { kept := fun y => if_neg ((D.slotsAway c).symm y).2
      other := fun x hx => if_pos (not_not.1 (mt (hrange x).2 hx))
      map_kept := fun y => (hrange _).2 ((D.slotsAway c).symm y).2 }
  have harc : ∀ x, x.1 = c → g x = D.arcPartner b x := by
    rintro ⟨d, s⟩ rfl
    refine D.smoothPartner_of_iff ?_
    show d ∈ B ↔ _
    rw [D.mem_extendState_self d b B']
    cases b <;> simp
  have hh : ∀ x, x.1 = c → h x = D.arcPartner b x := fun x hx => (if_pos hx).trans (harc x hx)
  -- the new edges follow runs of edges and arcs at `c`
  have hrun : ∀ x, x.1 ≠ c → generatedSetoid D.edge h x (D.bypass c b x) := by
    intro x _
    have step : ∀ u, u.1 = c → generatedSetoid D.edge h u (D.edge (D.arcPartner b u)) :=
      fun u hu => .trans _ _ _ (.rel _ _ (.inr (hh _ hu))) (.rel _ _ (.inl rfl))
    simp only [bypass]
    split_ifs with h₁ h₂
    · exact .rel _ _ (.inl rfl)
    · exact .trans _ _ _ (.rel _ _ (.inl rfl)) (step _ (not_not.1 h₁))
    · exact .trans _ _ _ (.rel _ _ (.inl rfl))
        (.trans _ _ _ (step _ (not_not.1 h₁)) (step _ (not_not.1 h₂)))
  -- the counting
  have hcount := H.card_quotient_eq hι D.edge_edge D.edge_ne (D.smoothPartner_involutive B)
    (D.smoothPartner_ne B) (f' := (D.smooth c b).edge) (g' := (D.smooth c b).smoothPartner B')
    (fun y => by
      show generatedSetoid D.edge h (ι y) (ι (D.slotsAway c (D.bypassPerm c b ((D.slotsAway c).symm y))))
      simp only [ι, Equiv.symm_apply_apply]
      exact hrun _ ((D.slotsAway c).symm y).2)
    (D.smooth c b).edge_ne
    (fun y => by
      obtain ⟨z, rfl⟩ := (D.slotsAway c).surjective y
      obtain ⟨⟨d, s⟩, hd⟩ := z
      have hmem := D.mem_extendState c b B' hd
      have e1 : ι ((D.smooth c b).smoothPartner B' (D.slotsAway c ⟨(d, s), hd⟩)) =
          (d, if skipEquiv c ⟨d, hd⟩ ∈ B' then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s) := by
        simp [ι, smoothPartner, slotsAway, Equiv.prodSubtypeFstEquivSubtypeProd]
        rfl
      simp only [ι, Equiv.symm_apply_apply] at e1 ⊢
      rw [e1]
      exact Prod.ext rfl (by simp [g, B, smoothPartner, hmem]))
  have hlost : H.numLost D.edge = D.loopsAt c b := by
    classical
    have hP : ∀ x, (∀ y, ¬ generatedSetoid D.edge h x (ι y)) ↔
        ∀ z, generatedSetoid D.edge h x z → z.1 = c := fun x =>
      ⟨fun hx z hz => not_not.1 fun hne => by
          obtain ⟨y, rfl⟩ := (hrange z).2 hne
          exact hx y hz,
        fun hx y hy => ((D.slotsAway c).symm y).2 (hx _ hy)⟩
    have hmem : ∀ {x z}, z ∈ closureUnder D.edge (D.arcPartner b) x ↔
        generatedSetoid D.edge (D.arcPartner b) x z :=
      mem_closureUnder_iff D.edge.injective (Function.Involutive.injective (D.arcPartner_arcPartner b))
    have same : ∀ x, (∀ z, generatedSetoid D.edge h x z → z.1 = c) →
        ∀ z, generatedSetoid D.edge h x z ↔ generatedSetoid D.edge (D.arcPartner b) x z :=
      fun x hx z => generatedSetoid_iff_of_eqOn (D.arcPartner_arcPartner b) hh hx
    have same' : ∀ x, (∀ z, generatedSetoid D.edge (D.arcPartner b) x z → z.1 = c) →
        ∀ z, generatedSetoid D.edge (D.arcPartner b) x z ↔ generatedSetoid D.edge h x z :=
      fun x hx z => generatedSetoid_iff_of_eqOn (P := fun y => y.1 = c) (H.involutive
        (D.smoothPartner_involutive B)) (fun y hy => (hh y hy).symm) hx
    let L := {q : Quotient (generatedSetoid D.edge h) // ∀ y, q ≠ Quotient.mk _ (ι y)}
    let S := (univ.image (closureUnder D.edge (D.arcPartner b))).filter fun C => ∀ x ∈ C, x.1 = c
    let F : L → S := fun q => ⟨closureUnder D.edge (D.arcPartner b) q.1.out, mem_filter.2
      ⟨mem_image_of_mem _ (mem_univ _), fun z hz => by
        have hx : ∀ z, generatedSetoid D.edge h q.1.out z → z.1 = c :=
          (hP _).1 fun y hy => q.2 y (by rw [← Quotient.out_eq q.1]; exact Quotient.sound hy)
        exact hx z ((same _ hx z).2 (hmem.1 hz))⟩⟩
    have hbij : Function.Bijective F := by
      constructor
      · intro p q hpq
        have hx : ∀ z, generatedSetoid D.edge h p.1.out z → z.1 = c :=
          (hP _).1 fun y hy => p.2 y (by rw [← Quotient.out_eq p.1]; exact Quotient.sound hy)
        have : q.1.out ∈ closureUnder D.edge (D.arcPartner b) p.1.out := by
          rw [show closureUnder D.edge (D.arcPartner b) p.1.out =
            closureUnder D.edge (D.arcPartner b) q.1.out from congrArg Subtype.val hpq]
          exact hmem.2 (.refl _)
        apply Subtype.ext
        rw [← Quotient.out_eq p.1, ← Quotient.out_eq q.1]
        exact Quotient.sound ((same _ hx _).2 (hmem.1 this))
      · rintro ⟨C, hC⟩
        obtain ⟨hC, hall⟩ := mem_filter.1 hC
        obtain ⟨x, -, rfl⟩ := mem_image.1 hC
        have hx' : ∀ z, generatedSetoid D.edge (D.arcPartner b) x z → z.1 = c :=
          fun z hz => hall z (hmem.2 hz)
        have hx : ∀ z, generatedSetoid D.edge h x z → z.1 = c :=
          fun z hz => hx' z ((same' x hx' z).2 hz)
        refine ⟨⟨Quotient.mk _ x, fun y hy => (hP x).2 hx y (Quotient.exact hy)⟩, Subtype.ext ?_⟩
        have hout : generatedSetoid D.edge (D.arcPartner b) x
            (Quotient.mk (generatedSetoid D.edge h) x).out :=
          (same x hx _).1 ((generatedSetoid D.edge h).symm' (Quotient.mk_out x))
        ext z
        show z ∈ closureUnder D.edge (D.arcPartner b) _ ↔ z ∈ closureUnder D.edge (D.arcPartner b) x
        simp only [hmem]
        exact ⟨fun hz => .trans _ _ _ hout hz, fun hz => .trans _ _ _ (.symm _ _ hout) hz⟩
    rw [IsStopAt.numLost, Nat.card_eq_of_bijective F hbij, Nat.card_eq_fintype_card,
      Fintype.card_coe]
    rfl
  have hg' := (D.smooth c b).smoothPartner_involutive B'
  refine ((D.smooth c b).stateCircles_eq B').trans (Eq.trans ?_ (D.stateCircles_eq B).symm)
  show _ + (D.numFreeCircles + D.loopsAt c b) = Nat.card (Quotient (generatedSetoid D.edge g)) + _
  rw [hcount, hlost]
  generalize hm : Nat.card (Quotient ((D.smooth c b).stateSetoid B')) = m
  have hm' : Nat.card (Quotient (generatedSetoid (D.smooth c b).edge
      ((D.smooth c b).smoothPartner B'))) = m := hm
  erw [hm']
  ring

end UnorientedDiagram

end Canon
