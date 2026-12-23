import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SpliceClasses
import Mathlib.Data.Fintype.EquivFin

/-!
# Cutting some crossings out of a tangle code

A code that contains a local code, whose ends lead to crossings, is the splice of that code into
the outside part. If the crossings of the local code are erased, the result is the splice of the
straight strands that the local code leaves; if the slots of the local code are permuted, the
splice of the permuted local code.
-/

namespace Canon.VirtualTangleDiagram

open Sum Function

variable {b m : ℕ} {D : VirtualTangleDiagram b} {O : VirtualTangleDiagram (b + m)}
  {L : VirtualTangleDiagram m}

/-- The number of components, as a number of classes of places. -/
lemma numComponents_eq_card_wiredSetoid (K : VirtualTangleDiagram b) : K.numComponents =
    Nat.card (Quotient (K.wiredSetoid (· + 2) fun _ _ => False)) + K.numFreeCircles := by
  have hop : Injective K.opposite := Involutive.injective
    (by rintro (⟨c, s⟩ | i) <;> simp [UnorientedVirtualTangleDiagram.opposite, add_assoc])
  rw [UnorientedVirtualTangleDiagram.numComponents,
    numClassesUnder_eq_card_quotient K.edge.injective hop]
  congr 2
  refine congrArg Quotient ?_
  refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_)
  · rintro x y (rfl | rfl)
    · exact wiredSetoid_edge K _ _ x
    · refine .rel _ _ (.inl (.inr ?_))
      rcases x with ⟨c, s⟩ | i <;> rfl
  · rintro x y ((rfl | rfl) | ⟨i, j, hij, -, -⟩)
    · exact .rel _ _ (.inl rfl)
    · refine .rel _ _ (.inr ?_)
      rcases x with ⟨c, s⟩ | i <;> rfl
    · exact hij.elim

/-- Maps inverse to one another up to the equivalences give as many classes. -/
lemma card_quotient_eq_of_maps {α β : Type*} (R : Setoid α) (S : Setoid β) (φ : α → β) (ψ : β → α)
    (hφ : ∀ x y, R x y → S (φ x) (φ y)) (hψ : ∀ x y, S x y → R (ψ x) (ψ y))
    (hψφ : ∀ x, R (ψ (φ x)) x) (hφψ : ∀ y, S (φ (ψ y)) y) :
    Nat.card (Quotient R) = Nat.card (Quotient S) :=
  Nat.card_congr ⟨Quotient.map' φ hφ, Quotient.map' ψ hψ,
    fun q => Quotient.inductionOn' q fun x => Quotient.sound' (hψφ x),
    fun q => Quotient.inductionOn' q fun y => Quotient.sound' (hφψ y)⟩

/-- A place of the outside part in the code it is cut out of: a slot is the slot of its crossing,
a new end the slot at which the end of the local code arrives. -/
def outerPlace (g : Fin O.numCrossings → Fin D.numCrossings)
    (ψ : Fin L.numCrossings → Fin D.numCrossings) (z : Fin m → Fin L.numCrossings × Fin 4) :
    (Fin O.numCrossings × Fin 4) ⊕ Fin (b + m) → (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
  Sum.elim (fun y => inl (g y.1, y.2))
    (Fin.append (fun i => inr i) fun j => inl (ψ (z j).1, (z j).2))

/-- `O` is what is left of `D` when the crossings `ψ` of the local code `L` are cut out, the
crossings `g` staying. -/
structure IsOuterPart (D : VirtualTangleDiagram b) (O : VirtualTangleDiagram (b + m))
    (L : VirtualTangleDiagram m) (g : Fin O.numCrossings → Fin D.numCrossings)
    (ψ : Fin L.numCrossings → Fin D.numCrossings) (z : Fin m → Fin L.numCrossings × Fin 4) : Prop where
  bijective : Bijective (Sum.elim g ψ)
  end_edge : ∀ j, L.edge (inr j) = inl (z j)
  outer_edge : ∀ y, D.edge (outerPlace g ψ z y) = outerPlace g ψ z (O.edge y)
  inner_edge : ∀ a a', L.edge (inl a) = inl a' → D.edge (inl (ψ a.1, a.2)) = inl (ψ a'.1, a'.2)
  outer_sign : ∀ c, O.isPositive c = D.isPositive (g c)
  inner_sign : ∀ c, L.isPositive c = D.isPositive (ψ c)
  isInward_old : ∀ i, O.isInward (Fin.castAdd m i) = D.isInward i
  isInward_new : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j
  freeCircles_outer : O.numFreeCircles = D.numFreeCircles
  freeCircles_inner : L.numFreeCircles = 0

namespace IsOuterPart

variable {g : Fin O.numCrossings → Fin D.numCrossings}
  {ψ : Fin L.numCrossings → Fin D.numCrossings} {z : Fin m → Fin L.numCrossings × Fin 4}

/-- The crossings of the code as those of the two parts. -/
noncomputable def crossingEquiv (H : IsOuterPart D O L g ψ z) :
    Fin D.numCrossings ≃ Fin O.numCrossings ⊕ Fin L.numCrossings :=
  (Equiv.ofBijective _ H.bijective).symm

/-- The crossings outside go to those of the outer part. -/
lemma crossingEquiv_outer (H : IsOuterPart D O L g ψ z) (c : Fin O.numCrossings) :
    H.crossingEquiv (g c) = inl c :=
  (Equiv.symm_apply_eq _).2 rfl

/-- The crossings inside go to those of the local code. -/
lemma crossingEquiv_inner (H : IsOuterPart D O L g ψ z) (c : Fin L.numCrossings) :
    H.crossingEquiv (ψ c) = inr c :=
  (Equiv.symm_apply_eq _).2 rfl

/-- A place lies in the outside part, or is an inner slot of the local code. -/
lemma place_cases (H : IsOuterPart D O L g ψ z) (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (∃ y, outerPlace g ψ z y = x) ∨
      ∃ a a', x = inl (ψ a.1, a.2) ∧ L.edge (inl a) = inl a' := by
  rcases x with ⟨c, s⟩ | i
  · obtain ⟨u | u, rfl⟩ := H.bijective.surjective c
    · exact .inl ⟨inl (u, s), rfl⟩
    · rcases h : L.edge (inl (u, s)) with a' | j
      · exact .inr ⟨(u, s), a', rfl, h⟩
      · refine .inl ⟨inr (Fin.natAdd b j), ?_⟩
        have hz : z j = (u, s) := Sum.inl_injective
          ((H.end_edge j).symm.trans (by rw [← h, L.edge_edge]))
        simp [outerPlace, hz]
  · exact .inl ⟨inr (Fin.castAdd m i), by simp [outerPlace]⟩

/-- A code is the splice of a local code into what is left outside it. -/
theorem isIso (H : IsOuterPart D O L g ψ z) : D.IsIso (splice O L H.isInward_new) := by
  let Φ : (Fin D.numCrossings × Fin 4) ⊕ Fin b → SplicePlace O L :=
    Sum.elim (fun x => splicedPlace O L (H.crossingEquiv x.1) x.2)
      fun i => inl (inr (Fin.castAdd m i))
  let Ψ : SplicePlace O L → (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
    Sum.elim (outerPlace g ψ z) (Sum.elim (fun a => inl (ψ a.1, a.2))
      fun j => outerPlace g ψ z (inr (Fin.natAdd b j)))
  have hinner : ∀ a : Fin L.numCrossings × Fin 4, Φ (inl (ψ a.1, a.2)) = inr (inl a) := fun a => by
    simp [Φ, H.crossingEquiv_inner, splicedPlace]
  have houter : ∀ δ y, spliceSetoid O L δ (inl y) (Φ (outerPlace g ψ z y)) := fun δ y => by
    rcases y with ⟨c, s⟩ | i
    · simp [Φ, outerPlace, H.crossingEquiv_outer, splicedPlace]
    · induction i using Fin.addCases with
      | left i => simp [Φ, outerPlace]
      | right j =>
        rw [show outerPlace g ψ z (inr (Fin.natAdd b j)) = inl (ψ (z j).1, (z j).2) by
          simp [outerPlace], hinner]
        refine Setoid.trans' _ (spliceSetoid_wire δ j) ?_
        have := spliceSetoid_edge (O := O) (L := L) δ (inr (inr j))
        rwa [Equiv.sumCongr_apply, Sum.map_inr, H.end_edge] at this
  have hedge : ∀ δ x, spliceSetoid O L δ (Φ x) (Φ (D.edge x)) := fun δ x => by
    rcases H.place_cases x with ⟨y, rfl⟩ | ⟨a, a', rfl, ha⟩
    · rw [H.outer_edge]
      exact Setoid.trans' _ (Setoid.symm' _ (houter δ y))
        (Setoid.trans' _ (spliceSetoid_edge δ (inl y)) (houter δ (O.edge y)))
    · rw [H.inner_edge a a' ha, hinner, hinner]
      have := spliceSetoid_edge (O := O) (L := L) δ (inr (inl a))
      rwa [Equiv.sumCongr_apply, Sum.map_inr, ha] at this
  refine isIso_splice O L H.isInward_new H.crossingEquiv (fun c => ?_)
    (fun i => (H.isInward_old i).symm) (hedge id) ?_
  · obtain ⟨u | u, rfl⟩ := H.bijective.surjective c
    · simpa [H.crossingEquiv_outer] using H.outer_sign u
    · simpa [H.crossingEquiv_inner] using H.inner_sign u
  rw [numComponents_eq_card_wiredSetoid, H.freeCircles_outer, H.freeCircles_inner, add_zero]
  congr 1
  refine card_quotient_eq_of_maps _ _ Φ Ψ
    (fun x y => wiredSetoid_map _ Φ (hedge _) (fun y => ?_) fun _ _ => False.elim)
    (fun x y => spliceSetoid_map _ Ψ (fun y => ?_) (fun x => ?_) (fun y => ?_) (fun y => ?_)
      fun j => Setoid.refl' _ _)
    (fun x => ?_) fun y => ?_
  · obtain ⟨c, s⟩ := y
    obtain ⟨u | u, rfl⟩ := H.bijective.surjective c <;>
      simp [Φ, H.crossingEquiv_outer, H.crossingEquiv_inner, splicedPlace] <;>
        exact .rel _ _ (.inl (.inr rfl))
  · exact .rel _ _ (.inl (.inl (H.outer_edge y)))
  · rcases x with a | j
    · rcases h : L.edge (inl a) with a' | j
      · exact .rel _ _ (.inl (.inl (H.inner_edge a a' h)))
      · have hz : z j = a := Sum.inl_injective
          ((H.end_edge j).symm.trans (by rw [← h, L.edge_edge]))
        simp [Ψ, outerPlace, hz]
    · rw [H.end_edge]
      simp [Ψ, outerPlace]
  · exact .rel _ _ (.inl (.inr rfl))
  · exact .rel _ _ (.inl (.inr rfl))
  · rcases x with ⟨c, s⟩ | i
    · obtain ⟨u | u, rfl⟩ := H.bijective.surjective c
      · simp [Ψ, Φ, outerPlace, H.crossingEquiv_outer, splicedPlace]
      · simp [Ψ, Φ, H.crossingEquiv_inner, splicedPlace]
    · simp [Ψ, Φ, outerPlace]
  · rcases y with y | a | j
    · exact Setoid.symm' _ (houter _ y)
    · show spliceSetoid O L _ (Φ (inl (ψ a.1, a.2))) _
      rw [hinner]
    · exact Setoid.trans' _ (Setoid.symm' _ (houter _ _)) (spliceSetoid_wire _ j)

end IsOuterPart

section Exists

/-- Whatever stands at some crossings can be cut out. -/
theorem exists_isOuterPart (ψ : Fin L.numCrossings → Fin D.numCrossings) (hψ : Injective ψ)
    (z : Fin m → Fin L.numCrossings × Fin 4) (hz : ∀ j, L.edge (inr j) = inl (z j))
    (hinner : ∀ a a', L.edge (inl a) = inl a' → D.edge (inl (ψ a.1, a.2)) = inl (ψ a'.1, a'.2))
    (hsign : ∀ c, L.isPositive c = D.isPositive (ψ c)) (hfree : L.numFreeCircles = 0) :
    ∃ (O : VirtualTangleDiagram (b + m)) (g : Fin O.numCrossings → Fin D.numCrossings),
      IsOuterPart D O L g ψ z := by
  classical
  let e := (Fintype.equivFin {c : Fin D.numCrossings // c ∉ Set.range ψ}).symm
  let N := Fintype.card {c : Fin D.numCrossings // c ∉ Set.range ψ}
  let g : Fin N → Fin D.numCrossings := fun c => (e c).1
  let π : (Fin N × Fin 4) ⊕ Fin (b + m) → (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
    Sum.elim (fun y => inl (g y.1, y.2))
      (Fin.append (fun i => inr i) fun j => inl (ψ (z j).1, (z j).2))
  have hg : Injective g := Subtype.val_injective.comp e.injective
  have hzi : Injective z := fun j j' h => by
    have : L.edge (inr j) = L.edge (inr j') := by rw [hz, hz, h]
    exact Sum.inr_injective (L.edge.injective this)
  have hπ : Injective π := by
    have hne : ∀ c j, g c ≠ ψ (z j).1 := fun c j h => (e c).2 ⟨_, h.symm⟩
    rintro (⟨c, s⟩ | i) (⟨c', s'⟩ | i') h
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Sum.inl_injective h)
      exact congrArg inl (Prod.ext (hg h₁) h₂)
    · induction i' using Fin.addCases with
      | left i' => simp [π] at h
      | right j => simp [π] at h; exact absurd h.1 (hne c j)
    · induction i using Fin.addCases with
      | left i => simp [π] at h
      | right j => simp [π] at h; exact absurd h.1.symm (hne c' j)
    · induction i using Fin.addCases with
      | left i =>
        induction i' using Fin.addCases with
        | left i' => simp [π] at h; rw [h]
        | right j => simp [π] at h
      | right j =>
        induction i' using Fin.addCases with
        | left i' => simp [π] at h
        | right j' =>
          simp [π] at h
          exact congrArg inr (congrArg _ (hzi (Prod.ext (hψ h.1) h.2)))
  have hex : ∀ y, ∃ y', π y' = D.edge (π y) := by
    intro y
    rcases hx : D.edge (π y) with ⟨c, s⟩ | i
    · by_cases hc : c ∈ Set.range ψ
      · obtain ⟨u, rfl⟩ := hc
        rcases h : L.edge (inl (u, s)) with a' | j
        · exfalso
          have hd := hinner _ _ h
          rw [← hx, D.edge_edge] at hd
          rcases y with ⟨c, s'⟩ | i
          · exact (e c).2 ⟨a'.1, (congrArg Prod.fst (Sum.inl_injective hd)).symm⟩
          · induction i using Fin.addCases with
            | left i => simp [π] at hd
            | right j =>
              simp [π] at hd
              have hb : L.edge (inr j) = L.edge (inl (u, s)) := by
                rw [h, hz, Prod.ext (hψ hd.1) hd.2]
              exact Sum.inr_ne_inl (L.edge.injective hb)
        · refine ⟨inr (Fin.natAdd b j), ?_⟩
          have hj : z j = (u, s) :=
            Sum.inl_injective ((hz j).symm.trans (by rw [← h, L.edge_edge]))
          simp [π, hj]
      · exact ⟨inl (e.symm ⟨c, hc⟩, s), by simp [π, g]⟩
    · exact ⟨inr (Fin.castAdd m i), by simp [π]⟩
  choose edge hedge using hex
  have hinv : Involutive edge := fun y => hπ (by rw [hedge, hedge, D.edge_edge])
  let inward : Fin (b + m) → Bool := Fin.append D.isInward fun j => !L.isInward j
  have hout : ∀ y, Sum.elim
      (fun y => ![false, D.isPositive (g y.1), true, !D.isPositive (g y.1)] y.2) inward y =
        D.leaves (π y) := by
    rintro (⟨c, s⟩ | i)
    · rfl
    · induction i using Fin.addCases with
      | left i => simp [π, inward, leaves]
      | right j =>
        have h := L.edge_outgoing (inr j)
        rw [hz] at h
        simp [π, inward, leaves, hsign] at h ⊢
        cases hj : L.isInward j <;> simp_all
  refine ⟨{ numCrossings := N
            numFreeCircles := D.numFreeCircles
            edge := hinv.toPerm
            edge_edge := hinv
            edge_ne := fun y h => D.edge_ne (π y) ((hedge y).symm.trans (congrArg π h))
            isPositive := fun c => D.isPositive (g c)
            isInward := inward
            edge_outgoing := fun y => (hout (edge y)).trans
              ((congrArg D.leaves (hedge y)).trans
                ((D.edge_outgoing (π y)).trans (congrArg not (hout y).symm))) },
    g, ⟨?_, ?_⟩, hz, fun y => (hedge y).symm, hinner, fun c => rfl, hsign,
    fun i => by simp [inward], fun j => by simp [inward], rfl, hfree⟩
  · rintro (c | c) (c' | c') h
    · exact congrArg inl (hg h)
    · exact absurd ⟨c', h.symm⟩ (e c).2
    · exact absurd ⟨c, h⟩ (e c').2
    · exact congrArg inr (hψ h)
  · intro c
    by_cases hc : c ∈ Set.range ψ
    · obtain ⟨u, rfl⟩ := hc
      exact ⟨inr u, rfl⟩
    · exact ⟨inl (e.symm ⟨c, hc⟩), by simp [g]⟩

end Exists

end Canon.VirtualTangleDiagram
