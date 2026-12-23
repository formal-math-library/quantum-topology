import Canon.Other.Proofs.Knot.Diagram.Flype
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Unknot

/-!
# Flypes and mirror images

Switching every crossing carries flypes to flypes: the tangle constructions commute with
rotations of the slots at the crossings, and an odd rotation at each crossing is the mirror image
up to half turns. Flype equivalence also absorbs renumberings of the codes.

## Main results

* `Canon.UnorientedDiagram.IsFlype.mirror`
* `Canon.UnorientedDiagram.FlypeEquiv.mirror`
* `Canon.UnorientedDiagram.FlypeEquiv.of_isIso`
-/

namespace Canon

namespace UnorientedVirtualTangleDiagram

open Sum

variable {b b' : ℕ}

/-- The shift of the slots at each crossing `c` by `k c`; the ends are fixed. -/
def slotShift {n : ℕ} (k : Fin n → Fin 4) : Equiv.Perm ((Fin n × Fin 4) ⊕ Fin b) :=
  Equiv.sumCongr ((Equiv.refl (Fin n)).prodShear fun c => Equiv.addRight (k c)) (Equiv.refl _)

/-- The tangle with the slots at each crossing rotated. -/
def shiftSlots (T : UnorientedVirtualTangleDiagram b) (k : Fin T.numCrossings → Fin 4) :
    UnorientedVirtualTangleDiagram b where
  numCrossings := T.numCrossings
  numFreeCircles := T.numFreeCircles
  edge := (slotShift k).trans (T.edge.trans (slotShift k).symm)
  edge_edge x := by simp [T.edge_edge]
  edge_ne x h := T.edge_ne (slotShift k x) (by simpa [Equiv.symm_apply_eq] using h)

/-- Codes on the same crossings with the same edges are equal. -/
private theorem eq_of_edge {n f f' : ℕ} {e e' : Equiv.Perm ((Fin n × Fin 4) ⊕ Fin b)}
    {h₁ h₂ h₁' h₂'} (hf : f = f') (he : ∀ x, e x = e' x) :
    (⟨n, f, e, h₁, h₂⟩ : UnorientedVirtualTangleDiagram b) = ⟨n, f', e', h₁', h₂'⟩ := by
  obtain rfl := Equiv.ext he
  subst hf
  rfl

theorem turn_slotShift (T : UnorientedVirtualTangleDiagram b) (k : Fin T.numCrossings → Fin 4)
    (x : (Fin T.numCrossings × Fin 4) ⊕ Fin b) :
    slotShift k ((T.shiftSlots k).turn x) = T.turn (slotShift k x) := by
  rcases x with ⟨c, s⟩ | i
  · exact congrArg inl (Prod.ext rfl (add_right_comm s 1 (k c)))
  · rfl

/-- Rotating slots keeps planarity. -/
theorem IsPlanar.shiftSlots {T : UnorientedVirtualTangleDiagram b} (h : T.IsPlanar)
    (k : Fin T.numCrossings → Fin 4) : (T.shiftSlots k).IsPlanar := by
  have he : ∀ x, slotShift k ((T.shiftSlots k).edge x) = T.edge (slotShift k x) :=
    fun x => (slotShift k).apply_symm_apply _
  have hf : (T.shiftSlots k).numFaces = T.numFaces :=
    numClassesUnder_congr (slotShift k)
      (fun x => (T.turn_slotShift k _).trans (congrArg T.turn (he x))) fun _ => rfl
  have hc : numClassesUnder (T.shiftSlots k).edge (T.shiftSlots k).turn =
      numClassesUnder T.edge T.turn :=
    numClassesUnder_congr (slotShift k) he (T.turn_slotShift k)
  unfold IsPlanar at h ⊢
  rw [hf, hc]
  exact h

theorem keepEnds_slotShift {n : ℕ} (k : Fin n → Fin 4) (x : (Fin n × Fin 4) ⊕ Fin b) :
    keepEnds n (slotShift k x) = slotShift k (keepEnds n x) := by cases x <;> rfl

theorem dropEnds_slotShift {n : ℕ} (k : Fin n → Fin 4) (d : (Fin n × Fin 4) ⊕ Fin b)
    (z : (Fin n × Fin 4) ⊕ Fin (b + 2)) :
    dropEnds (slotShift k d) (slotShift k z) = slotShift k (dropEnds d z) := by
  rcases z with a | i
  · rfl
  · by_cases h : (i : ℕ) < b <;> simp [slotShift, dropEnds, h]

/-- Joining ends commutes with rotating slots. -/
theorem joinLastEnds_shiftSlots (T : UnorientedVirtualTangleDiagram (b + 2))
    (k : Fin T.numCrossings → Fin 4) :
    (T.shiftSlots k).joinLastEnds = T.joinLastEnds.shiftSlots k := by
  have hE : ∀ (j : Fin (b + 2)) (i : Fin (b + 2)),
      (T.shiftSlots k).edge (inr i) = inr j ↔ T.edge (inr i) = inr j := fun j i => by
    show (slotShift k).symm (T.edge (inr i)) = inr j ↔ _
    rw [Equiv.symm_apply_eq]
    rfl
  refine eq_of_edge (n := T.numCrossings) ?_ fun x => ?_
  · exact congrArg (T.numFreeCircles + ·) (if_congr (hE _ _) rfl rfl)
  · show dropEnds x ((T.shiftSlots k).throughJoin x) =
      (slotShift k).symm (dropEnds (slotShift k x) (T.throughJoin (slotShift k x)))
    refine (Equiv.eq_symm_apply _).2 ((dropEnds_slotShift k x _).symm.trans ?_)
    refine congrArg (dropEnds _) ?_
    have hk : slotShift k ((T.shiftSlots k).edge (keepEnds T.numCrossings x)) =
        T.edge (keepEnds T.numCrossings (slotShift k x)) := by
      rw [keepEnds_slotShift]
      exact (slotShift k).apply_symm_apply _
    have hiff : ∀ i, (T.shiftSlots k).edge (keepEnds T.numCrossings x) = inr i ↔
        T.edge (keepEnds T.numCrossings (slotShift k x)) = inr i := fun i => by
      rw [← hk]
      exact (slotShift k).apply_eq_iff_eq.symm
    exact (congrArg (slotShift k) (if_congr (hiff _) rfl (if_congr (hiff _) rfl rfl))).trans
      ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ((slotShift k).apply_symm_apply _)
        ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ((slotShift k).apply_symm_apply _) hk))))

/-- Renumbering ends commutes with rotating slots. -/
theorem renumberEnds_shiftSlots (T : UnorientedVirtualTangleDiagram b)
    (k : Fin T.numCrossings → Fin 4) (e : Fin b ≃ Fin b') :
    (T.shiftSlots k).renumberEnds e = (T.renumberEnds e).shiftSlots k := by
  refine eq_of_edge (n := T.numCrossings) rfl fun x => ?_
  have h : ∀ z, slotShift k (Sum.map id e z) = Sum.map id e (slotShift k z) := by
    rintro (a | i) <;> rfl
  refine (Equiv.eq_symm_apply _).2 ((h _).trans (congrArg (Sum.map id e)
    ((Equiv.apply_symm_apply _ _).trans (congrArg T.edge ?_))))
  rcases x with ⟨c, s⟩ | i <;> rfl

/-- Juxtaposition commutes with rotating slots. -/
theorem juxtapose_shiftSlots (T : UnorientedVirtualTangleDiagram b)
    (S : UnorientedVirtualTangleDiagram b') (k : Fin T.numCrossings → Fin 4)
    (l : Fin S.numCrossings → Fin 4) :
    (T.shiftSlots k).juxtapose (S.shiftSlots l) =
      (T.juxtapose S).shiftSlots (Fin.addCases k l) := by
  set J := juxtaposeEquiv T.numCrossings S.numCrossings b b'
  have hJ : ∀ y, slotShift (Fin.addCases k l) (J y) =
      J (Equiv.sumCongr (slotShift k) (slotShift l) y) := by
    rintro ((⟨c, s⟩ | i) | (⟨c, s⟩ | i)) <;> simp [J, juxtaposeEquiv, slotShift]
  refine eq_of_edge rfl fun x => ?_
  obtain ⟨y, rfl⟩ := J.surjective x
  apply (slotShift (Fin.addCases k l)).injective
  change slotShift (Fin.addCases k l)
      (J (Equiv.sumCongr (T.shiftSlots k).edge (S.shiftSlots l).edge (J.symm (J y)))) =
    slotShift (Fin.addCases k l) ((slotShift (Fin.addCases k l)).symm
      (J (Equiv.sumCongr T.edge S.edge (J.symm (slotShift (Fin.addCases k l) (J y))))))
  erw [Equiv.symm_apply_apply, hJ, hJ, Equiv.symm_apply_apply]
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine congrArg J ?_
  rcases y with y | y
  · exact congrArg inl ((slotShift k).apply_symm_apply _)
  · exact congrArg inr ((slotShift l).apply_symm_apply _)

/-- Two joins after a renumbering commute with rotating slots. -/
theorem joinTwice_shiftSlots (D : UnorientedVirtualTangleDiagram b')
    (k : Fin D.numCrossings → Fin 4) (e : Fin b' ≃ Fin (b + 2 + 2)) :
    ((D.shiftSlots k).renumberEnds e).joinLastEnds.joinLastEnds =
      (D.renumberEnds e).joinLastEnds.joinLastEnds.shiftSlots k := by
  rw [renumberEnds_shiftSlots]
  exact (congrArg joinLastEnds (joinLastEnds_shiftSlots (D.renumberEnds e) k)).trans
    (joinLastEnds_shiftSlots (D.renumberEnds e).joinLastEnds k)

/-- The sum of tangles commutes with rotating slots. -/
theorem sum_shiftSlots (T S : UnorientedVirtualTangleDiagram 4)
    (k : Fin T.numCrossings → Fin 4) (l : Fin S.numCrossings → Fin 4) :
    (T.shiftSlots k).sum (S.shiftSlots l) = (T.sum S).shiftSlots (Fin.addCases k l) := by
  have h := joinTwice_shiftSlots (b := 2 + 2) (T.juxtapose S) (Fin.addCases k l) sumOrder
  refine Eq.trans ?_ h
  exact (congrArg (fun D : UnorientedVirtualTangleDiagram (4 + 4) =>
    (D.renumberEnds sumOrder).joinLastEnds.joinLastEnds) (juxtapose_shiftSlots T S k l))

/-- Forgetting that there are no ends turns rotated slots into rotated slots. -/
theorem toUnorientedDiagram_shiftSlots (T : UnorientedVirtualTangleDiagram 0)
    (k : Fin T.numCrossings → Fin 4) :
    (T.shiftSlots k).toUnorientedDiagram = T.toUnorientedDiagram.rotate k := by
  refine UnorientedDiagram.mk.injEq .. ▸ ⟨rfl, rfl, heq_of_eq (Equiv.ext fun x => ?_)⟩
  obtain ⟨c, s⟩ := x
  apply (T.toUnorientedDiagram.rotateSlots k).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  show T.toUnorientedDiagram.rotateSlots k (Equiv.sumEmpty _ (Fin 0)
      ((slotShift k).symm (T.edge (inl (c, s + k c))))) =
    Equiv.sumEmpty _ (Fin 0) (T.edge (inl (c, s + k c)))
  cases T.edge (inl (c, s + k c)) with
  | inl y => exact Prod.ext rfl ((Equiv.addRight (k y.1)).apply_symm_apply y.2)
  | inr i => exact i.elim0

/-- Closing up twice turns rotated slots into rotated slots. -/
theorem closeUp_shiftSlots (T : UnorientedVirtualTangleDiagram (0 + 2 + 2))
    (k : Fin T.numCrossings → Fin 4) :
    (T.shiftSlots k).joinLastEnds.joinLastEnds.toUnorientedDiagram =
      T.joinLastEnds.joinLastEnds.toUnorientedDiagram.rotate k := by
  refine (congrArg
    (fun D : UnorientedVirtualTangleDiagram (0 + 2) => D.joinLastEnds.toUnorientedDiagram)
    (joinLastEnds_shiftSlots (b := 0 + 2) T k)).trans ?_
  exact (congrArg toUnorientedDiagram (joinLastEnds_shiftSlots (b := 0) T.joinLastEnds k)).trans
    (toUnorientedDiagram_shiftSlots T.joinLastEnds.joinLastEnds k)

/-- The numerator closure turns rotated slots into rotated slots. -/
theorem numeratorClosure_shiftSlots (T : UnorientedVirtualTangleDiagram 4)
    (k : Fin T.numCrossings → Fin 4) :
    (T.shiftSlots k).numeratorClosure = T.numeratorClosure.rotate k := by
  unfold numeratorClosure
  exact closeUp_shiftSlots T k

/-- Turning over negates the rotations. -/
theorem turnOver_shiftSlots (T : UnorientedVirtualTangleDiagram 4)
    (k : Fin T.numCrossings → Fin 4) :
    (T.shiftSlots k).turnOver = T.turnOver.shiftSlots fun c => -k c := by
  set φ : Equiv.Perm ((Fin T.numCrossings × Fin 4) ⊕ Fin 4) :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.subLeft 1)) Fin.revPerm
  have h : ∀ x, slotShift k (φ x) = φ (slotShift (fun c => -k c) x) := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg inl (Prod.ext rfl
        ((by decide : ∀ s j : Fin 4, 1 - s + j = 1 - (s + -j)) s (k c)))
    · rfl
  refine eq_of_edge rfl fun x => ?_
  show φ.symm ((slotShift k).symm (T.edge (slotShift k (φ x)))) =
    (slotShift fun c => -k c).symm (φ.symm (T.edge (φ (slotShift (fun c => -k c) x))))
  refine (Equiv.symm_apply_eq _).2 ((Equiv.symm_apply_eq _).2 ?_)
  refine Eq.trans ?_ (h _).symm
  refine Eq.trans ?_ (congrArg φ ((slotShift _).apply_symm_apply _)).symm
  exact Eq.trans (congrArg T.edge (h x)) (φ.apply_symm_apply _).symm

/-- A single crossing, switched. -/
theorem singleCrossing_shiftSlots (p : Bool) :
    (singleCrossing p).shiftSlots (fun _ => if p then 3 else 1) = singleCrossing (!p) :=
  eq_of_edge rfl fun x => by revert x; revert p; decide

end UnorientedVirtualTangleDiagram

open UnorientedVirtualTangleDiagram

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- Rotating every crossing by an odd amount gives the mirror image up to half turns. -/
theorem isIso_mirror_rotate (D : UnorientedDiagram) {k : Fin D.numCrossings → Fin 4}
    (hk : ∀ c, k c = 1 ∨ k c = 3) : D.mirror.IsIso (D.rotate k) :=
  D.isIso_rotate fun c => (hk c).imp id fun h => h.trans (by decide)

/-- Two odd rotations give an odd rotation of a sum. -/
private theorem odd_addCases {n m : ℕ} {k : Fin n → Fin 4} {l : Fin m → Fin 4}
    (hk : ∀ c, k c = 1 ∨ k c = 3) (hl : ∀ c, l c = 1 ∨ l c = 3) (c : Fin (n + m)) :
    (Fin.addCases k l c : Fin 4) = 1 ∨ (Fin.addCases k l c : Fin 4) = 3 := by
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c
  · simpa using hk c
  · simpa using hl c

/-- The mirror of a closure is the closure of the tangle with odd rotations. -/
private theorem isIso_mirror_numeratorClosure (T : UnorientedVirtualTangleDiagram 4)
    {k : Fin T.numCrossings → Fin 4} (hk : ∀ c, k c = 1 ∨ k c = 3) :
    T.numeratorClosure.mirror.IsIso (T.shiftSlots k).numeratorClosure := by
  rw [numeratorClosure_shiftSlots]
  exact T.numeratorClosure.isIso_mirror_rotate hk

/-- Switching every crossing carries a flype to a flype. -/
theorem IsFlype.mirror (h : D.IsFlype D') : D.mirror.IsFlype D'.mirror := by
  obtain ⟨T₁, T₂, p, h₁, h₂, hD, hD'⟩ := h
  let k₁ : Fin T₁.numCrossings → Fin 4 := fun _ => 1
  let k₂ : Fin T₂.numCrossings → Fin 4 := fun _ => 1
  let kc : Fin (singleCrossing p).numCrossings → Fin 4 := fun _ => if p then 3 else 1
  let k₂' : Fin T₂.turnOver.numCrossings → Fin 4 := fun c => -k₂ c
  have hk₁ : ∀ c, k₁ c = 1 ∨ k₁ c = 3 := fun _ => .inl rfl
  have hk₂ : ∀ c, k₂ c = 1 ∨ k₂ c = 3 := fun _ => .inl rfl
  have hk₂' : ∀ c, k₂' c = 1 ∨ k₂' c = 3 := fun _ => .inr rfl
  have hkc : ∀ c, kc c = 1 ∨ kc c = 3 := fun _ => by cases p <;> simp [kc]
  have hp : (singleCrossing p).shiftSlots kc = singleCrossing (!p) := singleCrossing_shiftSlots p
  refine ⟨T₁.shiftSlots k₁, T₂.shiftSlots k₂, !p, h₁.shiftSlots _, h₂.shiftSlots _, ?_, ?_⟩
  · have e : ((T₁.shiftSlots k₁).sum (singleCrossing (!p))).sum (T₂.shiftSlots k₂) =
        ((T₁.sum (singleCrossing p)).sum T₂).shiftSlots (Fin.addCases (Fin.addCases k₁ kc) k₂) :=
      hp ▸ (congrArg (fun S => UnorientedVirtualTangleDiagram.sum S (T₂.shiftSlots k₂))
        (sum_shiftSlots T₁ (singleCrossing p) k₁ kc)).trans (sum_shiftSlots _ T₂ _ k₂)
    rw [e]
    exact hD.mirror.trans
      (isIso_mirror_numeratorClosure _ (odd_addCases (odd_addCases hk₁ hkc) hk₂))
  · have e : ((T₁.shiftSlots k₁).sum (T₂.shiftSlots k₂).turnOver).sum (singleCrossing (!p)) =
        ((T₁.sum T₂.turnOver).sum (singleCrossing p)).shiftSlots
          (Fin.addCases (Fin.addCases k₁ k₂') kc) :=
      hp ▸ turnOver_shiftSlots T₂ k₂ ▸
        (congrArg (fun S => UnorientedVirtualTangleDiagram.sum S ((singleCrossing p).shiftSlots kc))
          (sum_shiftSlots T₁ T₂.turnOver k₁ k₂')).trans (sum_shiftSlots _ (singleCrossing p) _ kc)
    rw [e]
    exact hD'.mirror.trans
      (isIso_mirror_numeratorClosure _ (odd_addCases (odd_addCases hk₁ hk₂') hkc))

/-- Switching every crossing carries flype-related diagrams to flype-related ones. -/
theorem FlypeEquiv.mirror (h : D.FlypeEquiv D') : D.mirror.FlypeEquiv D'.mirror := by
  induction h with
  | rel a b h => exact .rel _ _ (h.imp (fun h => h.mirror) fun h => h.mirror)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Flype equivalence absorbs renumberings on both sides. -/
theorem FlypeEquiv.of_isIso {E E' : UnorientedDiagram} (hD : D.IsIso E) (hD' : D'.IsIso E')
    (h : D.FlypeEquiv D') : E.FlypeEquiv E' :=
  .trans _ _ _ (.symm _ _ (.rel _ _ (.inl hD))) (.trans _ _ _ h (.rel _ _ (.inl hD')))

end UnorientedDiagram

end Canon
