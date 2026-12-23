import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Transport
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# Diagrams with matched slots

A bijection of crossings, a rotation of the slots at each, and a bijection of free circles that
carry the edges of one diagram to those of another match the circles of corresponding states:
even rotations keep the smoothings and odd ones exchange them. Labellings of the circles are
carried along.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

/-- A bijection of crossings, slots and free circles that carries edges to edges, all rotations
of slots having one parity. -/
structure SlotMatch (D D' : UnorientedDiagram) where
  /-- The bijection of the crossings. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- The rotation of the slots at each crossing. -/
  shift : Fin D.numCrossings → Fin 4
  /-- The bijection of the free circles. -/
  free : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles
  /-- Whether the smoothings are exchanged. -/
  flips : Bool
  shift_mod : ∀ c, (shift c : ℕ) % 2 = if flips then 1 else 0
  edge_eq : ∀ x, (crossing (D.edge x).1, (D.edge x).2 + shift (D.edge x).1) =
    D'.edge (crossing x.1, x.2 + shift x.1)

namespace SlotMatch

/-- A diagram with rotated slots is matched with the diagram if the rotations have one parity. -/
def ofRotate (D : UnorientedDiagram) (k : Fin D.numCrossings → Fin 4) (flips : Bool)
    (hk : ∀ c, (k c : ℕ) % 2 = if flips then 1 else 0) : SlotMatch (D.rotate k) D where
  crossing := Equiv.refl _
  shift := k
  free := Equiv.refl _
  flips := flips
  shift_mod := hk
  edge_eq x := (D.rotateSlots k).apply_symm_apply (D.edge (D.rotateSlots k x))

variable {D D' : UnorientedDiagram} (M : SlotMatch D D')

/-- The bijection of slots. -/
def slot : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 where
  toFun x := (M.crossing x.1, x.2 + M.shift x.1)
  invFun y := (M.crossing.symm y.1, y.2 - M.shift (M.crossing.symm y.1))
  left_inv x := by
    obtain ⟨c, s⟩ := x
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
    generalize M.shift c = k
    revert s k
    decide
  right_inv y := by
    obtain ⟨c, s⟩ := y
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and]
    generalize M.shift (M.crossing.symm c) = k
    revert s k
    decide

theorem slot_apply (x : Fin D.numCrossings × Fin 4) :
    M.slot x = (M.crossing x.1, x.2 + M.shift x.1) := rfl

/-- The bijection of marked points. -/
def point : MarkedPoint D ≃ MarkedPoint D' := Equiv.sumCongr M.slot M.free

/-- The bijection of states. -/
def stateEquiv : Finset (Fin D.numCrossings) ≃ Finset (Fin D'.numCrossings) where
  toFun B := if M.flips then (B.map M.crossing.toEmbedding)ᶜ else B.map M.crossing.toEmbedding
  invFun B' := if M.flips then (B'ᶜ).map M.crossing.symm.toEmbedding
    else B'.map M.crossing.symm.toEmbedding
  left_inv B := by cases M.flips <;> simp [Finset.map_map]
  right_inv B' := by cases M.flips <;> simp [Finset.map_map]

theorem mem_stateEquiv (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    M.crossing c ∈ M.stateEquiv B ↔ (c ∈ B ↔ M.flips = false) := by
  cases h : M.flips <;> simp [stateEquiv, h]

theorem slot_smoothPartner (B : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    M.slot (D.smoothPartner B x) = D'.smoothPartner (M.stateEquiv B) (M.slot x) := by
  obtain ⟨c, s⟩ := x
  have hk := M.shift_mod c
  have key : ∀ (k v : Fin 4) (f : Bool), (k : ℕ) % 2 = (if f then 1 else 0) → ∀ b : Bool,
      (if b then ![3, 2, 1, 0] v else ![1, 0, 3, 2] v) + k =
        if (b == !f) then ![3, 2, 1, 0] (v + k) else ![1, 0, 3, 2] (v + k) := by decide
  refine Prod.ext rfl ?_
  have h := key (M.shift c) s M.flips hk (decide (c ∈ B))
  simp only [slot_apply, smoothPartner]
  simp only [mem_stateEquiv]
  convert h using 2 <;> by_cases hc : c ∈ B <;> cases M.flips <;> simp [hc]

theorem circleSlots_slot (B : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    (D.circleSlots B x).image M.slot = D'.circleSlots (M.stateEquiv B) (M.slot x) :=
  closureUnder_map M.slot (fun y => M.edge_eq y) (M.slot_smoothPartner B) x

theorem circleOf_point_iff (B : Finset (Fin D.numCrossings)) (z w : MarkedPoint D) :
    D'.circleSetoid (M.stateEquiv B) (M.point z) (M.point w) ↔ D.circleSetoid B z w := by
  show D'.circleOf _ _ = D'.circleOf _ _ ↔ D.circleOf B z = D.circleOf B w
  rcases z with x | i <;> rcases w with y | j
  · simp only [point, Equiv.sumCongr_apply, Sum.map_inl, circleOf, Sum.elim_inl, circleThrough,
      Sum.inl.injEq, Subtype.mk.injEq, ← M.circleSlots_slot]
    exact (Finset.image_injective M.slot.injective).eq_iff
  all_goals simp [point, circleOf, circleThrough]

/-- The bijection of the circles of corresponding states. -/
noncomputable def circleEquiv (B : Finset (Fin D.numCrossings)) :
    D.Circle B ≃ D'.Circle (M.stateEquiv B) :=
  Equiv.ofBijective
    (fun C => D'.circleOf _ (M.point (Function.surjInv (D.circleOf_surjective B) C)))
    ⟨fun C C' h => by
      have := (M.circleOf_point_iff B _ _).1 h
      exact (Function.surjInv_eq (D.circleOf_surjective B) C).symm.trans
        (this.trans (Function.surjInv_eq (D.circleOf_surjective B) C')),
    fun C => by
      obtain ⟨z, rfl⟩ := D'.circleOf_surjective _ C
      obtain ⟨w, rfl⟩ := M.point.surjective z
      exact ⟨D.circleOf B w, (M.circleOf_point_iff B _ _).2 (Function.surjInv_eq _ _)⟩⟩

theorem circleEquiv_circleOf (B : Finset (Fin D.numCrossings)) (z : MarkedPoint D) :
    M.circleEquiv B (D.circleOf B z) = D'.circleOf _ (M.point z) :=
  (M.circleOf_point_iff B _ _).2 (Function.surjInv_eq _ _)

variable (τ : Equiv.Perm KhovanovLabel)

/-- The bijection of generators that moves labels along, changed by a permutation. -/
noncomputable def generatorEquiv : KhovanovGenerator D ≃ KhovanovGenerator D' :=
  (equivSigma D).trans <|
    (Equiv.sigmaCongr M.stateEquiv fun B => Equiv.arrowCongr (M.circleEquiv B) τ).trans
      (equivSigma D').symm

theorem generatorEquiv_state (g : KhovanovGenerator D) :
    (M.generatorEquiv τ g).state = M.stateEquiv g.state := rfl

theorem generatorEquiv_label (g : KhovanovGenerator D) (z : MarkedPoint D) :
    (M.generatorEquiv τ g).label (D'.circleOf _ (M.point z)) =
      τ (g.label (D.circleOf g.state z)) := by
  show τ (g.label ((M.circleEquiv g.state).symm (D'.circleOf _ (M.point z)))) = _
  rw [← M.circleEquiv_circleOf, Equiv.symm_apply_apply]

theorem sum_degree_label (g : KhovanovGenerator D) :
    ∑ C, ((M.generatorEquiv τ g).label C).degree = ∑ C, (τ (g.label C)).degree :=
  Fintype.sum_equiv (M.circleEquiv g.state).symm _ _ fun _ => rfl

/-- The slots `0` and `2` of a crossing lie on the circles of their counterparts. -/
theorem marked_pair (a : Fin D.numCrossings) (B' : Finset (Fin D'.numCrossings)) :
    let p : MarkedPoint D' := .inl (M.crossing a, 0)
    let q : MarkedPoint D' := .inl (M.crossing a, 2)
    (D'.circleSetoid B' p (M.point (.inl (a, 0))) ∧
        D'.circleSetoid B' q (M.point (.inl (a, 2)))) ∨
      (D'.circleSetoid B' p (M.point (.inl (a, 2))) ∧
        D'.circleSetoid B' q (M.point (.inl (a, 0)))) := by
  intro p q
  have hpartner : ∀ v, D'.circleSetoid B' (.inl (M.crossing a, v))
      (.inl (D'.smoothPartner B' (M.crossing a, v))) := fun v =>
    (D'.circleSetoid_inl_iff B').2 (.rel _ _ (Or.inr rfl))
  have h0 := hpartner 0
  have h2 := hpartner 2
  simp only [smoothPartner] at h0 h2
  generalize hk : M.shift a = k
  fin_cases k <;> by_cases hb : M.crossing a ∈ B' <;>
    simp [point, slot_apply, hk, hb, p, q] at h0 h2 ⊢ <;>
    first
      | exact Or.inl ⟨h0, h2⟩
      | exact Or.inr ⟨h0, h2⟩

/-- A cube edge of a diagram matched without exchanging smoothings keeps its coefficient. -/
theorem edgeCoeff_of_not_flips {R : Type*} [CommRing R] (h t : R) (hf : M.flips = false)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {a : Fin D.numCrossings} {g k : KhovanovGenerator D}
    (ha : a ∉ g.state) (hk : k.state = insert a g.state) :
    edgeCoeff h t (M.crossing a) (M.generatorEquiv (Equiv.refl _) g)
        (M.generatorEquiv (Equiv.refl _) k) = edgeCoeff h t a g k := by
  obtain ⟨B, l⟩ := g
  obtain ⟨B₁, l₁⟩ := k
  obtain rfl : B₁ = insert a B := hk
  have ha' : M.crossing a ∉ M.stateEquiv B := fun h' => ha (((M.mem_stateEquiv B a).1 h').2 hf)
  have hins : M.stateEquiv (insert a B) = insert (M.crossing a) (M.stateEquiv B) := by
    simp [stateEquiv, hf, Finset.map_insert]
  have hs := hD.isSaddle ha
  have hs' := hins ▸ hD'.isSaddle ha'
  rw [edgeCoeff_eq_saddleMatrix h t hs,
    ← saddleMatrix_transport h t M.point (M.circleOf_point_iff B)
      (M.circleOf_point_iff (insert a B)) hs (M.marked_pair a _) (M.marked_pair a _)
      (labellingEquiv B l) (labellingEquiv _ l₁)
      (labellingEquiv _ (M.generatorEquiv (Equiv.refl _) ⟨B, l⟩).label)
      (labellingEquiv _ (M.generatorEquiv (Equiv.refl _) ⟨insert a B, l₁⟩).label)
      (fun z => M.generatorEquiv_label _ ⟨B, l⟩ z)
      (fun z => M.generatorEquiv_label _ ⟨insert a B, l₁⟩ z)]
  exact edgeCoeff_eq_saddleMatrix h t hs' _ _

/-- A cube edge of a diagram matched with exchanged smoothings becomes the reversed edge between
the generators with exchanged labels. -/
theorem edgeCoeff_of_flips {R : Type*} [CommRing R] {t : R} (hf : M.flips = true)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {a : Fin D.numCrossings} {g k : KhovanovGenerator D}
    (ha : a ∉ g.state) (hk : k.state = insert a g.state) :
    edgeCoeff 0 t (M.crossing a) (M.generatorEquiv exchangeLabel k)
        (M.generatorEquiv exchangeLabel g) = edgeCoeff 0 t a g k := by
  obtain ⟨B, l⟩ := g
  obtain ⟨B₁, l₁⟩ := k
  obtain rfl : B₁ = insert a B := hk
  have ha' : M.crossing a ∉ M.stateEquiv (insert a B) := fun h' =>
    absurd (((M.mem_stateEquiv _ a).1 h').1 (Finset.mem_insert_self a B)) (by simp [hf])
  have hins : M.stateEquiv B = insert (M.crossing a) (M.stateEquiv (insert a B)) := by
    ext c'
    obtain ⟨c, rfl⟩ := M.crossing.surjective c'
    rw [Finset.mem_insert, M.crossing.injective.eq_iff]
    by_cases hc : c = a <;> simp [M.mem_stateEquiv, hf, hc, ha]
  have hs := hD.isSaddle ha
  have hs' := hins.symm ▸ hD'.isSaddle ha'
  rw [edgeCoeff_eq_saddleMatrix (0 : R) t hs, saddleMatrix_dual hs,
    ← saddleMatrix_transport (0 : R) t M.point (M.circleOf_point_iff (insert a B))
      (M.circleOf_point_iff B) hs.symm (M.marked_pair a _) (M.marked_pair a _)
      ⟨exchangeLabel ∘ (labellingEquiv _ l₁).1,
        fun _ _ e => congrArg exchangeLabel ((labellingEquiv _ l₁).2 _ _ e)⟩
      ⟨exchangeLabel ∘ (labellingEquiv B l).1,
        fun _ _ e => congrArg exchangeLabel ((labellingEquiv B l).2 _ _ e)⟩
      (labellingEquiv _ (M.generatorEquiv exchangeLabel ⟨insert a B, l₁⟩).label)
      (labellingEquiv _ (M.generatorEquiv exchangeLabel ⟨B, l⟩).label)
      (fun z => M.generatorEquiv_label _ ⟨insert a B, l₁⟩ z)
      (fun z => M.generatorEquiv_label _ ⟨B, l⟩ z)]
  exact edgeCoeff_eq_saddleMatrix (0 : R) t hs' _ _

end SlotMatch

end Canon.LinkHomology
