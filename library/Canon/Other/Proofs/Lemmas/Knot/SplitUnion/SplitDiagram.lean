import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Part
import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket

/-!
# Split diagrams

A diagram is split into two when its crossings and free circles are those of two parts that no
edge joins. Components, cables and the Kauffman bracket respect a splitting.
-/

namespace Canon

open Finset

/-- Closures under a pair of maps of a sum stay in their summand. -/
theorem closureUnder_sum_map {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f g : α → α) (f' g' : β → β) (hf : f.Injective) (hg : g.Injective) (hf' : f'.Injective)
    (hg' : g'.Injective) (x : α ⊕ β) :
    closureUnder (Sum.map f f') (Sum.map g g') x =
      Sum.elim (fun a => (closureUnder f g a).image Sum.inl)
        (fun b => (closureUnder f' g' b).image Sum.inr) x := by
  ext y
  rw [mem_closureUnder_iff (Sum.map_injective.2 ⟨hf, hf'⟩) (Sum.map_injective.2 ⟨hg, hg'⟩)]
  have key : ∀ u v, generatedSetoid (Sum.map f f') (Sum.map g g') u v →
      Sum.map (Quotient.mk (generatedSetoid f g)) (Quotient.mk (generatedSetoid f' g')) u =
        Sum.map (Quotient.mk _) (Quotient.mk _) v := by
    intro u v huv
    induction huv with
    | rel a b h =>
      rcases h with rfl | rfl <;> rcases a with a | a <;>
        simp only [Sum.map_inl, Sum.map_inr] <;> refine congrArg _ (Quotient.sound ?_)
      exacts [.rel _ _ (.inl rfl), .rel _ _ (.inl rfl), .rel _ _ (.inr rfl), .rel _ _ (.inr rfl)]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  constructor
  · intro h
    have := key _ _ h
    rcases x with a | b <;> rcases y with c | d <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at this
    · simp [mem_closureUnder_iff hf hg, Quotient.exact this]
    · simp [mem_closureUnder_iff hf' hg', Quotient.exact this]
  · rcases x with a | b <;> intro h <;> obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
    · rw [mem_closureUnder_iff hf hg] at hc
      exact generatedSetoid_map Sum.inl (fun z => .rel _ _ (.inl rfl))
        (fun z => .rel _ _ (.inr rfl)) hc
    · rw [mem_closureUnder_iff hf' hg'] at hc
      exact generatedSetoid_map Sum.inr (fun z => .rel _ _ (.inl rfl))
        (fun z => .rel _ _ (.inr rfl)) hc

/-- The classes of a sum are those of the summands. -/
theorem numClassesUnder_sum_map {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f g : α → α) (f' g' : β → β) (hf : f.Injective) (hg : g.Injective)
    (hf' : f'.Injective) (hg' : g'.Injective) :
    numClassesUnder (Sum.map f f') (Sum.map g g') =
      numClassesUnder f g + numClassesUnder f' g' := by
  have e : univ.image (closureUnder (Sum.map f f') (Sum.map g g')) =
      (univ.image (closureUnder f g)).image (image Sum.inl) ∪
        (univ.image (closureUnder f' g')).image (image Sum.inr) := by
    ext S
    simp [closureUnder_sum_map f g f' g' hf hg hf' hg', Sum.exists]
  rw [numClassesUnder, e, card_union_of_disjoint, card_image_of_injective _
    (image_injective Sum.inl_injective), card_image_of_injective _
    (image_injective Sum.inr_injective), numClassesUnder, numClassesUnder]
  simp only [disjoint_left, mem_image, mem_univ, true_and]
  rintro S ⟨T, ⟨a, rfl⟩, rfl⟩ ⟨T, ⟨b, rfl⟩, hT⟩
  have ha : a ∈ closureUnder f g a := (mem_closureUnder_iff hf hg).2 (.refl a)
  simpa using (hT ▸ Finset.mem_image_of_mem Sum.inl ha :
    (Sum.inl a : α ⊕ β) ∈ (closureUnder f' g' b).image Sum.inr)

namespace LinkDiagram

/-- Crossings that carry the edges and signs of a diagram slot by slot form a part. -/
theorem Part.of_edge {U D : LinkDiagram} {ι : Fin D.numCrossings → Fin U.numCrossings}
    (hι : Function.Injective ι) (hpos : ∀ c, U.isPositive (ι c) = D.isPositive c)
    (hedge : ∀ x : Fin D.numCrossings × Fin 4,
      U.edge (ι x.1, x.2) = (ι (D.edge x).1, (D.edge x).2)) : Part U D ι where
  injective := hι
  isPositive_eq := hpos
  nextVisit_eq v := by
    have key : ∀ y : Fin D.numCrossings × Fin 4, slotEquiv U.isPositive (ι y.1, y.2) =
        ((ι (slotEquiv D.isPositive y).1.1, (slotEquiv D.isPositive y).1.2),
          (slotEquiv D.isPositive y).2) := fun y => by simp [slotEquiv, hpos]
    have h := congrArg (slotEquiv U.isPositive) (hedge ((slotEquiv D.isPositive).symm (v, true)))
    rw [U.slotEquiv_edge, key, key, D.slotEquiv_edge, Equiv.apply_symm_apply] at h
    simpa [endSwap] using congrArg Prod.fst h

/-- A diagram split into two parts. -/
structure Split (U D D' : LinkDiagram) where
  /-- The crossings of the two parts. -/
  crossingEquiv : Fin D.numCrossings ⊕ Fin D'.numCrossings ≃ Fin U.numCrossings
  numFreeCircles_eq : U.numFreeCircles = D.numFreeCircles + D'.numFreeCircles
  left : Part U D (crossingEquiv ∘ Sum.inl)
  right : Part U D' (crossingEquiv ∘ Sum.inr)

namespace Split

/-- The split union of two diagrams is split into them. -/
def disjointUnion (D D' : LinkDiagram) : Split (D.disjointUnion D') D D' where
  crossingEquiv := finSumFinEquiv
  numFreeCircles_eq := rfl
  left := .of_edge (finSumFinEquiv.injective.comp Sum.inl_injective)
    (fun c => congrArg (Sum.elim D.isPositive D'.isPositive) (finSumFinEquiv.symm_apply_apply _))
    fun x => (congrArg (fun z => D.sumSlots D'.toUnorientedDiagram
      (D.edge.sumCongr D'.edge z))
      ((D.sumSlots D'.toUnorientedDiagram).symm_apply_apply (Sum.inl x)))
  right := .of_edge (finSumFinEquiv.injective.comp Sum.inr_injective)
    (fun c => congrArg (Sum.elim D.isPositive D'.isPositive) (finSumFinEquiv.symm_apply_apply _))
    fun x => (congrArg (fun z => D.sumSlots D'.toUnorientedDiagram
      (D.edge.sumCongr D'.edge z))
      ((D.sumSlots D'.toUnorientedDiagram).symm_apply_apply (Sum.inr x)))

variable {U D D' : LinkDiagram} (h : Split U D D')

/-- The slots of the two parts are all the slots. -/
def slotEquiv' : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) ≃
    Fin U.numCrossings × Fin 4 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (h.crossingEquiv.prodCongr (Equiv.refl (Fin 4)))

theorem slotEquiv'_edge (x) :
    h.slotEquiv' (Sum.map D.edge D'.edge x) = U.edge (h.slotEquiv' x) := by
  rcases x with x | x
  exacts [(h.left.edge_map x).symm, (h.right.edge_map x).symm]

theorem slotEquiv'_opposite (x) :
    h.slotEquiv' (Sum.map D.opposite D'.opposite x) = U.opposite (h.slotEquiv' x) := by
  rcases x with x | x <;> rfl

/-- The bracket of a split diagram is the product of those of the parts. -/
theorem kauffmanBracket_eq (h : Split U D D') :
    U.kauffmanBracket = D.kauffmanBracket * D'.kauffmanBracket := by
  classical
  let e := h.crossingEquiv
  let φ : Finset (Fin D.numCrossings) × Finset (Fin D'.numCrossings) ≃
      Finset (Fin U.numCrossings) :=
    Finset.sumEquiv.toEquiv.symm.trans e.finsetCongr
  rw [UnorientedDiagram.kauffmanBracket, UnorientedDiagram.kauffmanBracket,
    UnorientedDiagram.kauffmanBracket, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv φ _ _ fun B => ?_).symm
  have hcard : (φ B).card = B.1.card + B.2.card := by
    simp [φ, Finset.sumEquiv, Finset.card_disjSum]
  have hn : U.numCrossings = D.numCrossings + D'.numCrossings := by
    simpa using (Fintype.card_congr e).symm
  have hmem : ∀ c, e c ∈ φ B ↔ Sum.elim (fun a => a ∈ B.1) (fun a => a ∈ B.2) c := by
    intro c
    rcases c with c | c <;> simp [φ, Finset.sumEquiv]
  have hcirc : U.stateCircles (φ B) = D.stateCircles B.1 + D'.stateCircles B.2 := by
    rw [UnorientedDiagram.stateCircles, UnorientedDiagram.stateCircles,
      UnorientedDiagram.stateCircles, h.numFreeCircles_eq,
      ← numClassesUnder_congr h.slotEquiv' h.slotEquiv'_edge
        (g := Sum.map (D.smoothPartner B.1) (D'.smoothPartner B.2)) (fun x => ?_),
      numClassesUnder_sum_map _ _ _ _ D.edge.injective
        (UnorientedDiagram.smoothPartner_involutive _ _).injective D'.edge.injective
        (UnorientedDiagram.smoothPartner_involutive _ _).injective]
    · ring
    · rcases x with ⟨c, s⟩ | ⟨c, s⟩
      · refine Prod.ext rfl (if_congr ?_ rfl rfl)
        exact (hmem (Sum.inl c)).symm
      · refine Prod.ext rfl (if_congr ?_ rfl rfl)
        exact (hmem (Sum.inr c)).symm
  rw [hcard, hcirc, hn, mul_mul_mul_comm, ← LaurentPolynomial.T_add, ← pow_add]
  congr 2
  push_cast
  ring

/-- The components of a split diagram are those of its parts. -/
theorem exists_componentEquiv (h : Split U D D') : ∃ κ : D.Component ⊕ D'.Component ≃ U.Component,
    (∀ v, κ (Sum.inl (D.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inl v.1), v.2)) ∧
    ∀ v, κ (Sum.inr (D'.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inr v.1), v.2) := by
  classical
  have hrep : ∀ (E : LinkDiagram) (S : {S // S ∈ Finset.univ.image E.componentSlots}),
      ∃ x, E.componentOf x = .inl S := fun E ⟨S, hS⟩ => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    exact ⟨x, rfl⟩
  choose rep hrep using hrep
  let free : Fin D.numFreeCircles ⊕ Fin D'.numFreeCircles ≃ Fin U.numFreeCircles :=
    finSumFinEquiv.trans (finCongr h.numFreeCircles_eq.symm)
  let κ : D.Component ⊕ D'.Component → U.Component :=
    Sum.elim (Sum.elim (fun S => U.componentOf (h.slotEquiv' (.inl (rep D S))))
        fun i => .inr (free (.inl i)))
      (Sum.elim (fun S => U.componentOf (h.slotEquiv' (.inr (rep D' S))))
        fun i => .inr (free (.inr i)))
  have hl : ∀ x, κ (.inl (D.componentOf x)) = U.componentOf (h.slotEquiv' (.inl x)) := fun x =>
    (h.left.componentOf_eq_iff _ x).2 (hrep D _)
  have hr : ∀ x, κ (.inr (D'.componentOf x)) = U.componentOf (h.slotEquiv' (.inr x)) := fun x =>
    (h.right.componentOf_eq_iff _ x).2 (hrep D' _)
  have hcross : ∀ a b, U.componentOf (h.slotEquiv' (.inl a)) ≠ U.componentOf (h.slotEquiv' (.inr b)) := by
    intro a b hab
    have h1 := U.componentOf_eq_iff.1 hab
    have h2 : generatedSetoid (Sum.map D.edge D'.edge) (Sum.map D.opposite D'.opposite)
        (Sum.inl a) (Sum.inr b) :=
      generatedSetoid_of_map U.edge_edge U.opposite_involutive h.slotEquiv'.injective
        h.slotEquiv'_edge h.slotEquiv'_opposite
        (fun x => by cases x <;> simp [D.edge_edge, D'.edge_edge])
        (fun x => by cases x <;> simp [D.opposite_involutive _, D'.opposite_involutive _]) h1
    rw [← mem_closureUnder_iff (Sum.map_injective.2 ⟨D.edge.injective, D'.edge.injective⟩)
      (Sum.map_injective.2 ⟨D.opposite_involutive.injective, D'.opposite_involutive.injective⟩),
      closureUnder_sum_map _ _ _ _ D.edge.injective D.opposite_involutive.injective
        D'.edge.injective D'.opposite_involutive.injective] at h2
    simp at h2
  have hinj : Function.Injective κ := by
    rintro ((S | i) | (S | i)) ((S' | i') | (S' | i')) hSS <;>
      simp only [κ, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq,
        Sum.inl.injEq, reduceCtorEq] at hSS <;>
      first
        | exact hSS.elim
        | exact absurd hSS (hcross _ _)
        | exact absurd hSS.symm (hcross _ _)
        | rw [hSS]
        | (simp only [← hrep D, ← hrep D', Sum.inl.injEq, Sum.inr.injEq]
           first
            | exact (h.left.componentOf_eq_iff _ _).1 hSS
            | exact (h.right.componentOf_eq_iff _ _).1 hSS)
        | cases hSS
  have hsurj : Function.Surjective κ := by
    rintro (⟨S, hS⟩ | i)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨x | x, rfl⟩ := h.slotEquiv'.surjective y
      exacts [⟨_, hl x⟩, ⟨_, hr x⟩]
    · obtain ⟨a | a, rfl⟩ := free.surjective i
      exacts [⟨.inl (.inr a), rfl⟩, ⟨.inr (.inr a), rfl⟩]
  refine ⟨Equiv.ofBijective κ ⟨hinj, hsurj⟩, fun v => (hl _).trans ?_, fun v => (hr _).trans ?_⟩
  · show U.componentOf (_, _) = U.componentOf (_, U.inSlot _ _)
    simp [inSlot, Function.comp_apply ▸ h.left.isPositive_eq v.1]
  · show U.componentOf (_, _) = U.componentOf (_, U.inSlot _ _)
    simp [inSlot, Function.comp_apply ▸ h.right.isPositive_eq v.1]

/-- The cable of a split diagram is split into the cables of the parts. -/
theorem exists_cable (h : Split U D D') {κ : D.Component ⊕ D'.Component ≃ U.Component}
    (hl : ∀ v, κ (Sum.inl (D.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inl v.1), v.2))
    (hr : ∀ v, κ (Sum.inr (D'.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inr v.1), v.2))
    (j : U.Component → ℕ) :
    Nonempty (Split (U.cable j) (D.cable (j ∘ κ ∘ Sum.inl)) (D'.cable (j ∘ κ ∘ Sum.inr))) := by
  classical
  set jl := j ∘ κ ∘ Sum.inl
  set jr := j ∘ κ ∘ Sum.inr
  have hjl : ∀ v : Fin D.numCrossings × Bool,
      j (U.componentAt (h.crossingEquiv (.inl v.1), v.2)) = jl (D.componentAt v) := fun v =>
    congrArg j (hl v).symm
  have hjr : ∀ v : Fin D'.numCrossings × Bool,
      j (U.componentAt (h.crossingEquiv (.inr v.1), v.2)) = jr (D'.componentAt v) := fun v =>
    congrArg j (hr v).symm
  have pl := h.left.cable j jl hjl
  have pr := h.right.cable j jr hjr
  let F : Fin (D.cable jl).numCrossings ⊕ Fin (D'.cable jr).numCrossings →
      Fin (U.cable j).numCrossings :=
    Sum.elim (Part.cableIndex (ι := h.crossingEquiv ∘ Sum.inl) j jl hjl)
      (Part.cableIndex (ι := h.crossingEquiv ∘ Sum.inr) j jr hjr)
  have hfst : ∀ x, ((U.cableNumbering j).symm (F x)).1 = h.crossingEquiv (x.map
      (fun a => ((D.cableNumbering jl).symm a).1) fun a => ((D'.cableNumbering jr).symm a).1) := by
    rintro (x | x) <;>
      exact congrArg Sigma.fst ((U.cableNumbering j).symm_apply_apply _)
  have hF : Function.Bijective F := by
    refine ⟨pl.injective.sumElim pr.injective fun a b hab => ?_, fun y => ?_⟩
    · have := (hfst (.inl a)).symm.trans ((congrArg (fun z => ((U.cableNumbering j).symm z).1)
        hab).trans (hfst (.inr b)))
      exact absurd (h.crossingEquiv.injective this) Sum.inl_ne_inr
    · obtain ⟨⟨c, a, b⟩, rfl⟩ := (U.cableNumbering j).surjective y
      obtain ⟨c | c, rfl⟩ := h.crossingEquiv.surjective c
      · exact ⟨.inl (D.cableNumbering jl ⟨c, Fin.cast (hjl (c, false)) a,
          Fin.cast (hjl (c, true)) b⟩), congrArg (U.cableNumbering j) (by
            rw [Equiv.symm_apply_apply]
            rfl)⟩
      · exact ⟨.inr (D'.cableNumbering jr ⟨c, Fin.cast (hjr (c, false)) a,
          Fin.cast (hjr (c, true)) b⟩), congrArg (U.cableNumbering j) (by
            rw [Equiv.symm_apply_apply]
            rfl)⟩
  refine ⟨⟨Equiv.ofBijective F hF, ?_, pl, pr⟩⟩
  show ∑ i ∈ _, j i = (∑ i ∈ _, jl i) + ∑ i ∈ _, jr i
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← κ.sum_comp,
    Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  · constructor
    · intro hi v hv
      rw [← Part.crossedCopies_map (ι := h.crossingEquiv ∘ Sum.inl) j jl hjl]
      exact hi _ (by simp only [Function.comp_apply, ← hl, hv])
    · intro hi w hw
      obtain ⟨c, b⟩ := w
      obtain ⟨c | c, rfl⟩ := h.crossingEquiv.surjective c
      · rw [← hl (c, b), κ.apply_eq_iff_eq, Sum.inl.injEq] at hw
        exact (Part.crossedCopies_map (ι := h.crossingEquiv ∘ Sum.inl) j jl hjl (c, b)).trans (hi _ hw)
      · rw [← hr (c, b), κ.apply_eq_iff_eq] at hw
        simp at hw
  · constructor
    · intro hi v hv
      rw [← Part.crossedCopies_map (ι := h.crossingEquiv ∘ Sum.inr) j jr hjr]
      exact hi _ (by simp only [Function.comp_apply, ← hr, hv])
    · intro hi w hw
      obtain ⟨c, b⟩ := w
      obtain ⟨c | c, rfl⟩ := h.crossingEquiv.surjective c
      · rw [← hl (c, b), κ.apply_eq_iff_eq] at hw
        simp at hw
      · rw [← hr (c, b), κ.apply_eq_iff_eq, Sum.inr.injEq] at hw
        exact (Part.crossedCopies_map (ι := h.crossingEquiv ∘ Sum.inr) j jr hjr (c, b)).trans (hi _ hw)

end Split

end LinkDiagram

end Canon
