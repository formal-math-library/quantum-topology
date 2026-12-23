import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Splice
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# The strands of a spliced code

Two places of a code with pairs of ends joined are joined by its edges, or by its edges and a map
of the slots of each crossing, exactly when they are so in the code before with the pairs of ends
identified. With the numbers of classes this determines the joined code up to isomorphism: a code
is a splice as soon as its edges join places that the two spliced codes join and its number of
components is right.
-/

namespace Canon.VirtualTangleDiagram

open Sum Relation

variable {b m : ℕ}

/-- The classes of places under the edges, a map of the slots and pairs of ends. -/
def wiredSetoid (D : VirtualTangleDiagram b) (δ : Fin 4 → Fin 4) (W : Fin b → Fin b → Prop) :
    Setoid ((Fin D.numCrossings × Fin 4) ⊕ Fin b) :=
  EqvGen.setoid fun x y => (D.edge x = y ∨ Sum.map (Prod.map id δ) id x = y) ∨
    ∃ i j, W i j ∧ x = inr i ∧ y = inr j

/-- The two ends of an edge are in one class of the wired code. -/
lemma wiredSetoid_edge (D : VirtualTangleDiagram b) (δ : Fin 4 → Fin 4) (W : Fin b → Fin b → Prop)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) : D.wiredSetoid δ W x (D.edge x) :=
  .rel _ _ (.inl (.inl rfl))

/-- Two wired ends are in one class. -/
lemma wiredSetoid_wire (D : VirtualTangleDiagram b) (δ : Fin 4 → Fin 4)
    {W : Fin b → Fin b → Prop} {i j : Fin b} (h : W i j) : D.wiredSetoid δ W (inr i) (inr j) :=
  .rel _ _ (.inr ⟨i, j, h, rfl, rfl⟩)

/-- A map that sends every step into one class sends each class into one class. -/
lemma wiredSetoid_map {D : VirtualTangleDiagram b} {δ : Fin 4 → Fin 4} {W : Fin b → Fin b → Prop}
    {β : Type*} (S : Setoid β) (φ : (Fin D.numCrossings × Fin 4) ⊕ Fin b → β)
    (hedge : ∀ x, S (φ x) (φ (D.edge x)))
    (hslot : ∀ y : Fin D.numCrossings × Fin 4, S (φ (inl y)) (φ (inl (y.1, δ y.2))))
    (hwire : ∀ i j, W i j → S (φ (inr i)) (φ (inr j))) {x y}
    (h : D.wiredSetoid δ W x y) : S (φ x) (φ y) := by
  induction h with
  | rel x y h =>
    rcases h with (rfl | rfl) | ⟨i, j, h, rfl, rfl⟩
    · exact hedge x
    · rcases x with y | i
      exacts [hslot y, S.refl' _]
    · exact hwire i j h
  | refl x => exact S.refl' _
  | symm x y _ ih => exact S.symm' ih
  | trans x y z _ _ ih ih' => exact S.trans' ih ih'

section Join

variable (E : VirtualTangleDiagram (b + 2))
  (hE : E.isInward (Fin.natAdd b 0) ≠ E.isInward (Fin.natAdd b 1))

/-- The pairs of the joined code and the pair that is joined. -/
def addPair (W : Fin b → Fin b → Prop) : Fin (b + 2) → Fin (b + 2) → Prop := fun i j =>
  (∃ a c, W a c ∧ i = Fin.castAdd 2 a ∧ j = Fin.castAdd 2 c) ∨
    i = Fin.natAdd b 0 ∧ j = Fin.natAdd b 1

variable {E} (δ : Fin 4 → Fin 4) (W : Fin b → Fin b → Prop)

/-- A jump across the joined pair stays in the class when that pair is wired. -/
lemma wiredSetoid_jumpEnds (y : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)) :
    E.wiredSetoid δ (addPair W) y (E.jumpEnds y) := by
  have hpq : E.wiredSetoid δ (addPair W) (inr (Fin.natAdd b 0)) (inr (Fin.natAdd b 1)) :=
    wiredSetoid_wire E δ (.inr ⟨rfl, rfl⟩)
  unfold jumpEnds
  split_ifs with h₀ h₁
  · exact h₀ ▸ Setoid.trans' _ hpq (wiredSetoid_edge E δ _ _)
  · exact h₁ ▸ Setoid.trans' _ (Setoid.symm' _ hpq) (wiredSetoid_edge E δ _ _)
  · exact Setoid.refl' _ _

open Classical in
/-- The class in the joined code of a place before; none on a strand that closes up. -/
noncomputable def joinedClass (y : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)) :
    Option (Quotient ((E.joinEnds hE).wiredSetoid δ W)) :=
  if h : ∃ x, E.unjoinPlace x = E.jumpEnds y then some (Quotient.mk'' h.choose) else none

/-- The class after joining of a place that jumps to a place of the joined code. -/
lemma joinedClass_of_eq {y : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)}
    {x : (Fin E.numCrossings × Fin 4) ⊕ Fin b} (h : E.unjoinPlace x = E.jumpEnds y) :
    joinedClass hE δ W y = some (Quotient.mk'' x) := by
  have h' : ∃ x, E.unjoinPlace x = E.jumpEnds y := ⟨x, h⟩
  rw [joinedClass, dif_pos h']
  exact congrArg (fun z => some (Quotient.mk'' z)) (unjoinPlace_injective (h'.choose_spec.trans h.symm))

/-- A place of the joined code keeps its class. -/
lemma joinedClass_unjoinPlace (x : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    joinedClass hE δ W (E.unjoinPlace x) = some (Quotient.mk'' x) :=
  joinedClass_of_eq hE δ W (jumpEnds_of_ne (unjoinPlace_ne x)).symm

/-- The two ends of an edge have the same class after joining. -/
lemma joinedClass_edge (y : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)) :
    joinedClass hE δ W (E.edge y) = joinedClass hE δ W y := by
  have main : ∀ x, joinedClass hE δ W (E.edge (E.unjoinPlace x)) =
      joinedClass hE δ W (E.unjoinPlace x) := fun x => by
    rw [joinedClass_unjoinPlace, joinedClass_of_eq hE δ W (unjoinPlace_joinPartner x)]
    exact congrArg some (Quotient.sound'
      (Setoid.symm' _ ((E.joinEnds hE).wiredSetoid_edge δ W x)))
  by_cases hy : ∀ j, y ≠ inr (Fin.natAdd b j)
  · obtain ⟨x, rfl⟩ := exists_unjoinPlace hy
    exact main x
  by_cases hy' : ∀ j, E.edge y ≠ inr (Fin.natAdd b j)
  · obtain ⟨x, hx⟩ := exists_unjoinPlace hy'
    have := main x
    rw [hx, E.edge_edge] at this
    exact this.symm
  · obtain ⟨j, rfl⟩ := not_forall_not.1 hy
    obtain ⟨k, hk⟩ := not_forall_not.1 hy'
    have hnone : ∀ i : Fin 2, joinedClass hE δ W (inr (Fin.natAdd b i)) = none := fun i => by
      refine dif_neg fun ⟨x, hx⟩ => ?_
      have hj : E.edge (inr (Fin.natAdd b (1 - i))) = E.unjoinPlace x := by
        fin_cases i <;> simpa [jumpEnds] using hx.symm
      have hk' := congrArg E.edge hk
      rw [E.edge_edge] at hk'
      fin_cases j <;> fin_cases k <;> fin_cases i <;>
        first
          | exact E.edge_ne _ hk
          | exact unjoinPlace_ne x _ (hj.symm.trans hk)
          | exact unjoinPlace_ne x _ (hj.symm.trans hk'.symm)
    rw [hk, hnone, hnone]

/-- Places in one wired class have the same class after joining. -/
lemma joinedClass_sound {y z : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)}
    (h : E.wiredSetoid δ (addPair W) y z) :
    joinedClass hE δ W y = joinedClass hE δ W z := by
  refine wiredSetoid_map (Setoid.ker fun c => c) (joinedClass hE δ W)
    (fun y => (joinedClass_edge hE δ W y).symm) (fun y => ?_) (fun i j h => ?_) h
  · show joinedClass hE δ W (E.unjoinPlace (inl y)) =
      joinedClass hE δ W (E.unjoinPlace (inl (y.1, δ y.2)))
    rw [joinedClass_unjoinPlace, joinedClass_unjoinPlace]
    exact congrArg some (Quotient.sound' (.rel _ _ (.inl (.inr rfl))))
  · rcases h with ⟨a, c, hac, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show joinedClass hE δ W (E.unjoinPlace (inr a)) = joinedClass hE δ W (E.unjoinPlace (inr c))
      rw [joinedClass_unjoinPlace, joinedClass_unjoinPlace]
      exact congrArg some (Quotient.sound' (wiredSetoid_wire _ δ hac))
    · show joinedClass hE δ W _ = joinedClass hE δ W _
      rw [← joinedClass_edge hE δ W (inr (Fin.natAdd b 1))]
      by_cases hx : ∃ x, E.unjoinPlace x = E.edge (inr (Fin.natAdd b 1))
      · obtain ⟨x, hx⟩ := hx
        rw [← hx, joinedClass_unjoinPlace]
        exact joinedClass_of_eq hE δ W (by simp [jumpEnds, hx])
      · obtain ⟨j, hj⟩ := not_forall_not.1 fun hj => hx (exists_unjoinPlace hj)
        fin_cases j
        · exact congrArg _ hj.symm
        · exact absurd hj (E.edge_ne _)

/-- Joining two ends keeps the classes of the places that stay. -/
theorem wiredSetoid_joinEnds_iff (x y : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    (E.joinEnds hE).wiredSetoid δ W x y ↔
      E.wiredSetoid δ (addPair W) (E.unjoinPlace x) (E.unjoinPlace y) := by
  refine ⟨wiredSetoid_map (D := E.joinEnds hE) _ E.unjoinPlace (fun x => ?_) (fun y => ?_)
    fun i j h => ?_, fun h => ?_⟩
  · show E.wiredSetoid δ (addPair W) (E.unjoinPlace x) (E.unjoinPlace (E.joinPartner x))
    refine (congrArg (fun z => E.wiredSetoid δ (addPair W) (E.unjoinPlace x) z)
      (unjoinPlace_joinPartner (E := E) x)).mpr ?_
    exact Setoid.trans' _ (wiredSetoid_edge E δ _ _) (wiredSetoid_jumpEnds δ W _)
  · exact .rel _ _ (.inl (.inr rfl))
  · exact wiredSetoid_wire E δ (.inl ⟨i, j, h, rfl, rfl⟩)
  · have := joinedClass_sound hE δ W h
    rw [joinedClass_unjoinPlace, joinedClass_unjoinPlace] at this
    exact Quotient.exact' (Option.some.inj this)

/-- Joining two ends keeps the number of classes and free circles together. -/
theorem card_wiredSetoid_joinEnds :
    Nat.card (Quotient (E.wiredSetoid δ (addPair W))) + E.numFreeCircles =
      Nat.card (Quotient ((E.joinEnds hE).wiredSetoid δ W)) + (E.joinEnds hE).numFreeCircles := by
  classical
  let F : Quotient (E.wiredSetoid δ (addPair W)) → Option (Quotient ((E.joinEnds hE).wiredSetoid δ W)) :=
    Quotient.lift (joinedClass hE δ W) fun _ _ h => joinedClass_sound hE δ W h
  have hclass : ∀ y, joinedClass hE δ W y = none →
      E.wiredSetoid δ (addPair W) y (inr (Fin.natAdd b 0)) := fun y hy => by
    have hy' : ¬ ∀ j, y ≠ inr (Fin.natAdd b j) := fun h => by
      obtain ⟨x, rfl⟩ := exists_unjoinPlace h
      simp [joinedClass_unjoinPlace] at hy
    obtain ⟨j, rfl⟩ := not_forall_not.1 hy'
    fin_cases j
    · exact Setoid.refl' _ _
    · exact Setoid.symm' _ (wiredSetoid_wire E δ (.inr ⟨rfl, rfl⟩))
  have hinj : Function.Injective F := by
    intro p q hpq
    induction p using Quotient.inductionOn' with | _ y => ?_
    induction q using Quotient.inductionOn' with | _ z => ?_
    change joinedClass hE δ W y = joinedClass hE δ W z at hpq
    refine Quotient.sound' ?_
    rcases h : joinedClass hE δ W y with _ | c
    · exact Setoid.trans' _ (hclass y h) (Setoid.symm' _ (hclass z (hpq ▸ h)))
    · have hz : joinedClass hE δ W z = some c := hpq ▸ h
      unfold joinedClass at h hz
      split_ifs at h hz with hy hz'
      have he := Option.some.inj (h.trans hz.symm)
      have hr := (wiredSetoid_joinEnds_iff hE δ W _ _).1 (Quotient.exact' he)
      rw [hy.choose_spec, hz'.choose_spec] at hr
      exact Setoid.trans' _ (wiredSetoid_jumpEnds δ W y)
        (Setoid.trans' _ hr (Setoid.symm' _ (wiredSetoid_jumpEnds δ W z)))
  have hsome : ∀ c, ∃ q, F q = some c := fun c => by
    induction c using Quotient.inductionOn' with | _ x => ?_
    exact ⟨Quotient.mk'' (E.unjoinPlace x), joinedClass_unjoinPlace hE δ W x⟩
  by_cases hc : E.edge (inr (Fin.natAdd b 0)) = inr (Fin.natAdd b 1)
  · have hnone : F (Quotient.mk'' (inr (Fin.natAdd b 0))) = none := by
      refine dif_neg fun ⟨x, hx⟩ => unjoinPlace_ne x 0 ?_
      have h1 : E.edge (inr (Fin.natAdd b 1)) = inr (Fin.natAdd b 0) := by rw [← hc, E.edge_edge]
      rw [hx, jumpEnds, if_pos rfl, h1]
    have hsurj : Function.Surjective F := fun o => by
      rcases o with _ | c
      exacts [⟨_, hnone⟩, hsome c]
    rw [Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Finite.card_option]
    simp only [joinEnds, if_pos hc]
    omega
  · have hne : ∀ q, F q ≠ none := fun q => by
      induction q using Quotient.inductionOn' with | _ y => ?_
      intro hy
      have hp : joinedClass hE δ W (inr (Fin.natAdd b 0)) = none :=
        (joinedClass_sound hE δ W (hclass y hy)).symm.trans hy
      by_cases hx : ∃ x, E.unjoinPlace x = E.edge (inr (Fin.natAdd b 0))
      · obtain ⟨x, hx⟩ := hx
        rw [← joinedClass_edge hE δ W, ← hx, joinedClass_unjoinPlace] at hp
        exact Option.some_ne_none _ hp
      · obtain ⟨j, hj⟩ := not_forall_not.1 fun hj => hx (exists_unjoinPlace hj)
        fin_cases j
        exacts [E.edge_ne _ hj, hc hj]
    let G : Quotient (E.wiredSetoid δ (addPair W)) → Quotient ((E.joinEnds hE).wiredSetoid δ W) :=
      fun q => (F q).get (Option.ne_none_iff_isSome.1 (hne q))
    have hG : Function.Bijective G :=
      ⟨fun p q h => hinj (Option.get_inj.1 h), fun c =>
        (hsome c).imp fun q hq => Option.get_of_eq_some _ hq⟩
    rw [Nat.card_congr (Equiv.ofBijective G hG)]
    simp only [joinEnds, if_neg hc]
    omega

end Join

/-- The pairs of ends that `joinPairs` joins. -/
def pairWire (b m : ℕ) : Fin (b + 2 * m) → Fin (b + 2 * m) → Prop := fun i j =>
  ∃ k : Fin m, i = Fin.natAdd b ⟨2 * k, by omega⟩ ∧ j = Fin.natAdd b ⟨2 * k + 1, by omega⟩

/-- Wiring one more pair of ends after `m` pairs wires `m + 1` pairs. -/
lemma addPair_pairWire (b m : ℕ) :
    addPair (b := b + 2 * m) (pairWire b m) = pairWire b (m + 1) := by
  funext i j
  refine propext ⟨?_, ?_⟩
  · rintro (⟨a, c, ⟨k, rfl, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨k.castSucc, Fin.ext rfl, Fin.ext rfl⟩
    · exact ⟨Fin.last m, Fin.ext (by simp), Fin.ext (by simp [add_assoc])⟩
  · rintro ⟨k, rfl, rfl⟩
    induction k using Fin.lastCases with
    | last => exact .inr ⟨Fin.ext (by simp), Fin.ext (by simp [add_assoc])⟩
    | cast k => exact .inl ⟨_, _, ⟨k, rfl, rfl⟩, Fin.ext rfl, Fin.ext rfl⟩

/-- The code with pairs of ends joined: its classes and their number, in those of the code before. -/
theorem joinPairs_spec : ∀ (m : ℕ) (E : VirtualTangleDiagram (b + 2 * m))
    (h : ∀ j : Fin m, E.isInward (Fin.natAdd b ⟨2 * j, by omega⟩) ≠
      E.isInward (Fin.natAdd b ⟨2 * j + 1, by omega⟩)),
    ∃ e : Fin (joinPairs m E h).numCrossings ≃ Fin E.numCrossings,
      (∀ c, E.isPositive (e c) = (joinPairs m E h).isPositive c) ∧
      (∀ i, (joinPairs m E h).isInward i = E.isInward (Fin.castAdd (2 * m) i)) ∧
      (∀ δ x y, (joinPairs m E h).wiredSetoid δ (fun _ _ => False) x y ↔
        E.wiredSetoid δ (pairWire b m) (Sum.map (Prod.map e id) (Fin.castAdd (2 * m)) x)
          (Sum.map (Prod.map e id) (Fin.castAdd (2 * m)) y)) ∧
      ∀ δ, Nat.card (Quotient (E.wiredSetoid δ (pairWire b m))) + E.numFreeCircles =
        Nat.card (Quotient ((joinPairs m E h).wiredSetoid δ fun _ _ => False)) +
          (joinPairs m E h).numFreeCircles
  | 0, E, h => by
    have hW : pairWire b 0 = fun _ _ => False := by
      funext i j
      exact propext ⟨fun ⟨k, _⟩ => k.elim0, False.elim⟩
    refine ⟨Equiv.refl _, fun c => rfl, fun i => rfl, fun δ x y => ?_, fun δ => by rw [hW]; rfl⟩
    rw [hW]
    rcases x with x | x <;> rcases y with y | y <;> rfl
  | m + 1, E, h => by
    let E' : VirtualTangleDiagram (b + 2 * m + 2) := E
    have hlast : E'.isInward (Fin.natAdd (b + 2 * m) 0) ≠ E'.isInward (Fin.natAdd (b + 2 * m) 1) := by
      simpa [E', Fin.ext_iff, Fin.natAdd, Fin.castAdd, add_assoc] using h (Fin.last m)
    obtain ⟨e, he, hi, hcl, hcard⟩ :=
      joinPairs_spec m (joinEnds (b := b + 2 * m) E hlast) fun j => h j.castSucc
    refine ⟨e, he, hi, fun δ x y => ?_, fun δ => ?_⟩
    · refine (hcl δ x y).trans ((wiredSetoid_joinEnds_iff hlast δ _ _ _).trans
        ((Iff.of_eq (congrArg (fun W => E'.wiredSetoid δ W _ _) (addPair_pairWire b m))).trans ?_))
      rcases x with x | x <;> rcases y with y | y <;> rfl
    · have := card_wiredSetoid_joinEnds hlast δ (pairWire b m)
      rw [addPair_pairWire] at this
      exact this.trans (hcard δ)

section Splice

variable (O : VirtualTangleDiagram (b + m)) (L : VirtualTangleDiagram m)

/-- The places of two codes. -/
abbrev SplicePlace : Type :=
  ((Fin O.numCrossings × Fin 4) ⊕ Fin (b + m)) ⊕ ((Fin L.numCrossings × Fin 4) ⊕ Fin m)

/-- The classes of the places of two codes under their edges and a map of the slots, the last ends
of the first identified with those of the second. -/
def spliceSetoid (δ : Fin 4 → Fin 4) : Setoid (SplicePlace O L) :=
  EqvGen.setoid fun x y => (O.edge.sumCongr L.edge x = y ∨
    Sum.map (Sum.map (Prod.map id δ) id) (Sum.map (Prod.map id δ) id) x = y) ∨
    ∃ j, x = inl (inr (Fin.natAdd b j)) ∧ y = inr (inr j)

/-- A place of a code spliced together, in the two codes. -/
def splicedPlace (c : Fin O.numCrossings ⊕ Fin L.numCrossings) (s : Fin 4) : SplicePlace O L :=
  c.elim (fun c => inl (inl (c, s))) fun c => inr (inl (c, s))

variable {O L}

/-- The two ends of an edge of either part are in one class of the splice. -/
lemma spliceSetoid_edge (δ : Fin 4 → Fin 4) (x : SplicePlace O L) :
    spliceSetoid O L δ x (O.edge.sumCongr L.edge x) :=
  .rel _ _ (.inl (.inl rfl))

/-- Ends that the splice glues are in one class. -/
lemma spliceSetoid_wire (δ : Fin 4 → Fin 4) (j : Fin m) :
    spliceSetoid O L δ (inl (inr (Fin.natAdd b j))) (inr (inr j)) :=
  .rel _ _ (.inr ⟨j, rfl, rfl⟩)

/-- A map that sends every step of two spliced codes into one class sends each class into one. -/
lemma spliceSetoid_map {δ : Fin 4 → Fin 4} {β : Type*} (S : Setoid β) (φ : SplicePlace O L → β)
    (hO : ∀ x, S (φ (inl x)) (φ (inl (O.edge x))))
    (hL : ∀ x, S (φ (inr x)) (φ (inr (L.edge x))))
    (hOδ : ∀ y : Fin O.numCrossings × Fin 4,
      S (φ (inl (inl y))) (φ (inl (inl (y.1, δ y.2)))))
    (hLδ : ∀ y : Fin L.numCrossings × Fin 4,
      S (φ (inr (inl y))) (φ (inr (inl (y.1, δ y.2)))))
    (hwire : ∀ j, S (φ (inl (inr (Fin.natAdd b j)))) (φ (inr (inr j)))) {x y}
    (h : spliceSetoid O L δ x y) : S (φ x) (φ y) := by
  induction h with
  | rel x y h =>
    rcases h with (rfl | rfl) | ⟨j, rfl, rfl⟩
    · rcases x with x | x
      exacts [hO x, hL x]
    · rcases x with (y | i) | (y | i)
      exacts [hOδ y, S.refl' _, hLδ y, S.refl' _]
    · exact hwire j
  | refl x => exact S.refl' _
  | symm x y _ ih => exact S.symm' ih
  | trans x y z _ _ ih ih' => exact S.trans' ih ih'

variable (O L) (h : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j)

/-- The spliced code: its classes and their number, in those of the two codes. -/
theorem splice_spec :
    ∃ e : Fin (splice O L h).numCrossings ≃ Fin O.numCrossings ⊕ Fin L.numCrossings,
      (∀ c, (e c).elim O.isPositive L.isPositive = (splice O L h).isPositive c) ∧
      (∀ i, (splice O L h).isInward i = O.isInward (Fin.castAdd m i)) ∧
      (∀ δ x y, (splice O L h).wiredSetoid δ (fun _ _ => False) x y ↔
        spliceSetoid O L δ
          (Sum.elim (fun z => splicedPlace O L (e z.1) z.2) (fun i => inl (inr (Fin.castAdd m i))) x)
          (Sum.elim (fun z => splicedPlace O L (e z.1) z.2) (fun i => inl (inr (Fin.castAdd m i))) y)) ∧
      ∀ δ, Nat.card (Quotient (spliceSetoid O L δ)) + (O.numFreeCircles + L.numFreeCircles) =
        Nat.card (Quotient ((splice O L h).wiredSetoid δ fun _ _ => False)) +
          (splice O L h).numFreeCircles := by
  obtain ⟨e, he, hi, hcl, hcard⟩ := joinPairs_spec m (renumberEnds (pairEnds b m) (juxtapose O L))
    fun j => by
      change Fin.append _ _ ((pairEnds b m).symm _) ≠ Fin.append _ _ ((pairEnds b m).symm _)
      rw [pairEnds_left, pairEnds_right, Fin.append_left, Fin.append_right]
      exact h j
  let q : SplicePlace O L ≃
      (Fin (renumberEnds (pairEnds b m) (juxtapose O L)).numCrossings × Fin 4) ⊕ Fin (b + 2 * m) :=
    (juxtaposePlace O.numCrossings L.numCrossings (b + m) m).trans
      ((Equiv.refl _).sumCongr (pairEnds b m))
  have hedge : ∀ x, (renumberEnds (pairEnds b m) (juxtapose O L)).edge (q x) =
      q (O.edge.sumCongr L.edge x) := fun x => by
    let r := (Equiv.refl (Fin (O.numCrossings + L.numCrossings) × Fin 4)).sumCongr (pairEnds b m)
    let p := juxtaposePlace O.numCrossings L.numCrossings (b + m) m
    show r.permCongr (p.permCongr (O.edge.sumCongr L.edge)) (r (p x)) =
      r (p (O.edge.sumCongr L.edge x))
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hδ : ∀ (δ : Fin 4 → Fin 4) x,
      q (Sum.map (Sum.map (Prod.map id δ) id) (Sum.map (Prod.map id δ) id) x) =
        Sum.map (Prod.map id δ) id (q x) := by
    rintro δ ((y | i) | (y | i)) <;> rfl
  have hwire : ∀ i j, pairWire b m i j ↔ ∃ k, inr i = q (inl (inr (Fin.natAdd b k))) ∧
      inr j = q (inr (inr k)) := fun i j => by
    have h₁ := fun k : Fin m => (Equiv.symm_apply_eq _).1 (pairEnds_left b m k)
    have h₂ := fun k : Fin m => (Equiv.symm_apply_eq _).1 (pairEnds_right b m k)
    have hq₁ : ∀ k, q (inl (inr (Fin.natAdd b k))) =
        inr (pairEnds b m (Fin.castAdd m (Fin.natAdd b k))) := fun k => rfl
    have hq₂ : ∀ k, q (inr (inr k)) = inr (pairEnds b m (Fin.natAdd (b + m) k)) := fun k => rfl
    exact exists_congr fun k => by rw [hq₁, hq₂, h₁, h₂, Sum.inr.injEq, Sum.inr.injEq]
  have hmap : ∀ δ x y, spliceSetoid O L δ x y ↔
      (renumberEnds (pairEnds b m) (juxtapose O L)).wiredSetoid δ (pairWire b m) (q x) (q y) := by
    refine fun δ x y => ⟨fun hxy => spliceSetoid_map (Setoid.comap q
      ((renumberEnds (pairEnds b m) (juxtapose O L)).wiredSetoid δ (pairWire b m))) id ?_ ?_ ?_ ?_ ?_
        hxy, fun hxy => ?_⟩
    · exact fun x => .rel _ _ (.inl (.inl (hedge (inl x))))
    · exact fun x => .rel _ _ (.inl (.inl (hedge (inr x))))
    · exact fun y => .rel _ _ (.inl (.inr (hδ δ (inl (inl y))).symm))
    · exact fun y => .rel _ _ (.inl (.inr (hδ δ (inr (inl y))).symm))
    · intro k
      exact .rel _ _ (.inr ⟨_, _, (hwire _ _).2 ⟨k, rfl, rfl⟩, rfl, rfl⟩)
    · have key : spliceSetoid O L δ (q.symm (q x)) (q.symm (q y)) := by
        refine wiredSetoid_map _ q.symm (fun z => ?_) (fun z => ?_) (fun i j hij => ?_) hxy
        · obtain ⟨z, rfl⟩ := q.surjective z
          rw [hedge, q.symm_apply_apply, q.symm_apply_apply]
          exact spliceSetoid_edge δ z
        · obtain ⟨w, hw⟩ := q.surjective (inl z)
          have hw' : (inl (z.1, δ z.2) : _ ⊕ Fin (b + 2 * m)) =
              q (Sum.map (Sum.map (Prod.map id δ) id) (Sum.map (Prod.map id δ) id) w) :=
            ((congrArg (Sum.map (Prod.map id δ) id) hw).symm.trans (hδ δ w).symm)
          rw [← hw, hw', q.symm_apply_apply, q.symm_apply_apply]
          exact .rel _ _ (.inl (.inr rfl))
        · obtain ⟨k, hi, hj⟩ := (hwire i j).1 hij
          rw [hi, hj, q.symm_apply_apply, q.symm_apply_apply]
          exact spliceSetoid_wire δ k
      rwa [q.symm_apply_apply, q.symm_apply_apply] at key
  refine ⟨e.trans finSumFinEquiv.symm, fun c => ?_, fun i => ?_, fun δ x y => ?_, fun δ => ?_⟩
  · refine Eq.trans ?_ (he c)
    change (finSumFinEquiv.symm (e c)).elim _ _ = Fin.append O.isPositive L.isPositive (e c)
    obtain ⟨a, ha⟩ := finSumFinEquiv.surjective (e c)
    rw [← ha, Equiv.symm_apply_apply]
    rcases a with a | a <;> simp
  · refine (hi i).trans ?_
    show Fin.append _ _ ((pairEnds b m).symm _) = _
    rw [← pairEnds_castAdd b m i, Equiv.symm_apply_apply, Fin.append_left]
  · have hx : ∀ x, Sum.map (Prod.map e id) (Fin.castAdd (2 * m)) x =
        q (Sum.elim (fun z => splicedPlace O L ((e.trans finSumFinEquiv.symm) z.1) z.2)
          (fun i => inl (inr (Fin.castAdd m i))) x) := by
      rintro (⟨c, s⟩ | i)
      · have hk : ∀ k, q (splicedPlace O L k s) = inl (finSumFinEquiv k, s) := by
          rintro (a | a) <;> rfl
        exact (congrArg (fun d => (inl (d, s) : _ ⊕ Fin (b + 2 * m)))
          (finSumFinEquiv.apply_symm_apply (e c)).symm).trans (hk (finSumFinEquiv.symm (e c))).symm
      · exact congrArg inr (pairEnds_castAdd b m i).symm
    exact (hcl δ x y).trans ((Iff.of_eq (congrArg₂ _ (hx x) (hx y))).trans (hmap δ _ _).symm)
  · refine Eq.trans ?_ (hcard δ)
    rw [Nat.card_congr (Quotient.congr q fun x y => hmap δ x y)]
    rfl

/-- A code is a splice of two codes when its crossings are theirs, its edges join places that they
join and it has as many components. -/
theorem isIso_splice {D : VirtualTangleDiagram b}
    (f : Fin D.numCrossings ≃ Fin O.numCrossings ⊕ Fin L.numCrossings)
    (hsign : ∀ c, (f c).elim O.isPositive L.isPositive = D.isPositive c)
    (hin : ∀ i, D.isInward i = O.isInward (Fin.castAdd m i))
    (hedge : ∀ x, spliceSetoid O L id
      (Sum.elim (fun z => splicedPlace O L (f z.1) z.2) (fun i => inl (inr (Fin.castAdd m i))) x)
      (Sum.elim (fun z => splicedPlace O L (f z.1) z.2) (fun i => inl (inr (Fin.castAdd m i)))
        (D.edge x)))
    (hcount : D.numComponents =
      Nat.card (Quotient (spliceSetoid O L (· + 2))) + (O.numFreeCircles + L.numFreeCircles)) :
    D.IsIso (splice O L h) := by
  obtain ⟨e, he, hi, hcl, hcard⟩ := splice_spec O L h
  let J := splice O L h
  let φ : Fin D.numCrossings ≃ Fin J.numCrossings := f.trans e.symm
  have hφ : ∀ x, Sum.elim (fun z => splicedPlace O L (e z.1) z.2)
      (fun i => inl (inr (Fin.castAdd m i))) (Sum.map (Prod.map φ id) id x) =
      Sum.elim (fun z => splicedPlace O L (f z.1) z.2) (fun i => inl (inr (Fin.castAdd m i))) x := by
    rintro (⟨c, s⟩ | i) <;> simp [φ]
  have hpair : ∀ x y, J.wiredSetoid id (fun _ _ => False) x y → y = x ∨ y = J.edge x := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with (rfl | rfl) | ⟨i, j, hij, -, -⟩
      · exact .inr rfl
      · rcases x with ⟨c, s⟩ | i <;> exact .inl rfl
      · exact hij.elim
    | refl x => exact .inl rfl
    | symm x y _ ih => rcases ih with rfl | rfl <;> simp [J.edge_edge]
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl <;> simp [J.edge_edge]
  have hφi : Function.Injective (Sum.map (Prod.map φ id) id :
      (Fin D.numCrossings × Fin 4) ⊕ Fin b → _) :=
    Sum.map_injective.2 ⟨φ.injective.prodMap Function.injective_id, Function.injective_id⟩
  have hJ : ∀ x, Sum.map (Prod.map φ id) id (D.edge x) = J.edge (Sum.map (Prod.map φ id) id x) :=
    fun x => ((hpair _ _ ((hcl id _ _).2 (by rw [hφ, hφ]; exact hedge x))).resolve_left
      fun hx => D.edge_ne x (hφi hx))
  have hsign' : ∀ c, J.isPositive (φ c) = D.isPositive c := fun c => by
    rw [← he, show e (φ c) = f c by simp [φ], hsign]
  refine ⟨?_, funext fun i => (hin i).trans (hi i).symm, φ, hsign', hJ⟩
  have hclasses : ∀ K : VirtualTangleDiagram b, K.numComponents =
      Nat.card (Quotient (K.wiredSetoid (· + 2) fun _ _ => False)) + K.numFreeCircles := fun K => by
    have hop : Function.Injective K.opposite := Function.Involutive.injective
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
  have hsame : Nat.card (Quotient (D.wiredSetoid (· + 2) fun _ _ => False)) =
      Nat.card (Quotient (J.wiredSetoid (· + 2) fun _ _ => False)) := by
    let ψ : (Fin D.numCrossings × Fin 4) ⊕ Fin b ≃ (Fin J.numCrossings × Fin 4) ⊕ Fin b :=
      (φ.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)
    have hψ : ∀ x, ψ x = Sum.map (Prod.map φ id) id x := by rintro (x | x) <;> rfl
    refine Nat.card_congr (Quotient.congr ψ fun x y => ⟨fun hxy => wiredSetoid_map
      (Setoid.comap ψ (J.wiredSetoid (· + 2) fun _ _ => False)) id ?_ ?_ (fun _ _ => False.elim) hxy,
      fun hxy => ?_⟩)
    · intro x
      show J.wiredSetoid _ _ (ψ x) (ψ (D.edge x))
      rw [hψ, hψ, hJ]
      exact wiredSetoid_edge _ _ _ _
    · exact fun y => .rel _ _ (.inl (.inr rfl))
    · have key : D.wiredSetoid (· + 2) (fun _ _ => False) (ψ.symm (ψ x)) (ψ.symm (ψ y)) := by
        refine wiredSetoid_map (D.wiredSetoid (· + 2) fun _ _ => False) ψ.symm (fun z => ?_)
          (fun z => EqvGen.rel _ _ (.inl (.inr rfl))) (fun _ _ => False.elim) hxy
        obtain ⟨z, rfl⟩ := ψ.surjective z
        rw [show J.edge (ψ z) = ψ (D.edge z) from
          (congrArg J.edge (hψ z)).trans ((hJ z).symm.trans (hψ _).symm),
          ψ.symm_apply_apply, ψ.symm_apply_apply]
        exact wiredSetoid_edge _ _ _ _
      rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at key
  have h1 := hclasses D
  have h2 : Nat.card (Quotient (spliceSetoid O L (· + 2))) + (O.numFreeCircles + L.numFreeCircles) =
      Nat.card (Quotient (J.wiredSetoid (· + 2) fun _ _ => False)) + J.numFreeCircles := hcard _
  show D.numFreeCircles = J.numFreeCircles
  omega

end Splice

end Canon.VirtualTangleDiagram
