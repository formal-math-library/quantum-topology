import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.At
import Canon.Other.Proofs.FiniteType.LinkDeframing

/-!
# The union of diagrams on disjoint sets of circles

A bijection of the circles of two skeletons with those of a third puts a diagram on the first and
one on the second together. Modulo the four-term and one-term relations this is bilinear; it
commutes with the connected sum at a component and with the deframing.

## Main definitions

* `Canon.FiniteType.FramedChordSpace.union`, `Canon.FiniteType.ChordSpace.union`.
-/

noncomputable section

namespace Canon.FiniteType

variable {a b c i j k m n : ℕ} {R : Type*} [CommRing R] {α β : Type*} [DecidableEq α]
    [DecidableEq β]
  [Fintype α] [Fintype β]

attribute [local instance 2000] instBEqOfDecidableEq

namespace ChordWord

/-- Words on two sets of circles put together along a bijection of the circles. -/
def unionWord (e : Fin a ⊕ Fin b ≃ Fin c) (w : (Skeleton.circles a).Component → List α)
    (v : (Skeleton.circles b).Component → List β) (d : (Skeleton.circles c).Component) :
    List (α ⊕ β) :=
  d.elim (fun x => (e.symm x).elim (fun s => (w (.inl s)).map .inl) fun s => (v (.inl s)).map .inr)
    Fin.elim0

variable {e : Fin a ⊕ Fin b ≃ Fin c} {w w' : (Skeleton.circles a).Component → List α}
  {v v' : (Skeleton.circles b).Component → List β}

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
/-- The united words on a circle of the first set. -/
lemma unionWord_left (s : Fin a) :
    unionWord e w v (.inl (e (.inl s))) = (w (.inl s)).map .inl := by
  simp [unionWord]

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
/-- The united words on a circle of the second set. -/
lemma unionWord_right (s : Fin b) :
    unionWord e w v (.inl (e (.inr s))) = (v (.inl s)).map .inr := by
  simp [unionWord]

/-- Every circle of the union is a circle of one of the two sets. -/
lemma forall_component (e : Fin a ⊕ Fin b ≃ Fin c) {P : (Skeleton.circles c).Component → Prop}
    (hl : ∀ s, P (.inl (e (.inl s)))) (hr : ∀ s, P (.inl (e (.inr s)))) (d) : P d := by
  rcases d with x | x
  · obtain ⟨s | s, rfl⟩ := e.surjective x
    exacts [hl s, hr s]
  · exact x.elim0

/-- A sum over the circles of the union. -/
lemma sum_component (e : Fin a ⊕ Fin b ≃ Fin c) {M : Type*} [AddCommMonoid M]
    (f : (Skeleton.circles c).Component → M) :
    ∑ d, f d = (∑ s, f (.inl (e (.inl s)))) + ∑ s, f (.inl (e (.inr s))) := by
  rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero,
    ← e.sum_comp, Fintype.sum_sum_type]

omit [Fintype α] [Fintype β] in
/-- The chords of the first words keep their numbers of ends. -/
lemma count_unionWord_inl (x : α) :
    ∑ d, (unionWord e w v d).count (.inl x) = ∑ d, (w d).count x := by
  rw [sum_component e, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty]
  simp [unionWord, count_map Sum.inl_injective, List.count_eq_zero]

omit [Fintype α] [Fintype β] in
/-- The chords of the second words keep their numbers of ends. -/
lemma count_unionWord_inr (y : β) :
    ∑ d, (unionWord e w v d).count (.inr y) = ∑ d, (v d).count y := by
  rw [sum_component e, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty]
  simp [unionWord, count_map Sum.inr_injective, List.count_eq_zero]

omit [Fintype α] [Fintype β] in
/-- United chord words form a chord word. -/
lemma count_unionWord (hw : ∀ x, ∑ d, (w d).count x = 2) (hv : ∀ y, ∑ d, (v d).count y = 2)
    (z : α ⊕ β) : ∑ d, (unionWord e w v d).count z = 2 := by
  rcases z with x | y
  · rw [count_unionWord_inl, hw]
  · rw [count_unionWord_inr, hv]

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
/-- Renamed and rotated words give renamed and rotated united words. -/
lemma sameOrder_unionWord {α' β' : Type*} {f : α → α'} {g : β → β'}
    {w' : (Skeleton.circles a).Component → List α'} {v' : (Skeleton.circles b).Component → List β'}
    (hw : ∀ d, (Skeleton.circles a).SameOrder d ((w d).map f) (w' d))
    (hv : ∀ d, (Skeleton.circles b).SameOrder d ((v d).map g) (v' d)) :
    ∀ d, (Skeleton.circles c).SameOrder d ((unionWord e w v d).map (Sum.map f g))
      (unionWord e w' v' d) := by
  refine forall_component e (fun s => ?_) fun s => ?_
  · simpa [unionWord, Function.comp_def, Skeleton.SameOrder] using
      List.IsRotated.map (hw (.inl s)) (Sum.inl : α' → α' ⊕ β')
  · simpa [unionWord, Function.comp_def, Skeleton.SameOrder] using
      List.IsRotated.map (hv (.inl s)) (Sum.inr : β' → α' ⊕ β')

/-- The class of united words only depends on the diagrams. -/
lemma Equivalent.classOf_union (e : Fin a ⊕ Fin b ≃ Fin c)
    {w w' : ChordWord (Skeleton.circles a) (Fin i)} (hw : w.Equivalent w')
    {v v' : ChordWord (Skeleton.circles b) (Fin j)} (hv : v.Equivalent v') :
    classOf R m (unionWord e w.word v.word) = classOf R m (unionWord e w'.word v'.word) := by
  obtain ⟨f, hf⟩ := hw
  obtain ⟨g, hg⟩ := hv
  exact classOf_congr (f.sumCongr g) (sameOrder_unionWord hf hg)

/-- The two parts of a union may be exchanged. -/
lemma classOf_unionWord_comm (e : Fin a ⊕ Fin b ≃ Fin c)
    (w : (Skeleton.circles a).Component → List α) (v : (Skeleton.circles b).Component → List β) :
    classOf R m (unionWord e w v) =
      classOf R m (unionWord ((Equiv.sumComm (Fin b) (Fin a)).trans e) v w) := by
  refine classOf_congr (Equiv.sumComm α β) (forall_component e (fun s => ?_) fun s => ?_) <;>
    simp [unionWord, Function.comp_def] <;> exact Skeleton.SameOrder.refl _

end ChordWord

namespace ChordDiagram

open ChordWord

/-- The class of the union of two diagrams. -/
def unionClass (R : Type*) [CommRing R] (e : Fin a ⊕ Fin b ≃ Fin c) (m : ℕ)
    (D : ChordDiagram (Skeleton.circles a) i) (E : ChordDiagram (Skeleton.circles b) j) :
    FramedChordSpace R (Skeleton.circles c) m :=
  Quotient.liftOn₂ D E (fun w v => classOf R m (unionWord e w.word v.word))
    fun _ _ _ _ h h' => h.classOf_union e h'

/-- The class of the union of two words. -/
lemma unionClass_mk (e : Fin a ⊕ Fin b ≃ Fin c) (w : ChordWord (Skeleton.circles a) (Fin i))
    (v : ChordWord (Skeleton.circles b) (Fin j)) :
    (mk w).unionClass R e m (mk v) = classOf R m (unionWord e w.word v.word) := rfl

/-- The union does not depend on the order of its parts. -/
lemma unionClass_comm (e : Fin a ⊕ Fin b ≃ Fin c) (D : ChordDiagram (Skeleton.circles a) i)
    (E : ChordDiagram (Skeleton.circles b) j) :
    D.unionClass R e m E = E.unionClass R ((Equiv.sumComm (Fin b) (Fin a)).trans e) m D := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨v, rfl⟩ := mk_surjective E
  exact classOf_unionWord_comm e _ _

/-- The union with a diagram with an isolated chord has an isolated chord. -/
lemma unionClass_eq_isolated (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    {D : ChordDiagram (Skeleton.circles a) i} (hD : D.HasIsolatedChord)
    (E : ChordDiagram (Skeleton.circles b) j) :
    ∃ D' : ChordDiagram (Skeleton.circles c) m, D'.HasIsolatedChord ∧
      D.unionClass R e m E = FramedChordSpace.ofDiagram R D' := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨v, rfl⟩ := mk_surjective E
  obtain ⟨x, d, p, q, r, hx, hq⟩ := hD
  obtain ⟨s, rfl⟩ : ∃ s, Sum.inl s = d := by
    rcases d with d | d
    exacts [⟨d, rfl⟩, d.elim0]
  let u : ChordWord (Skeleton.circles c) (Fin i ⊕ Fin j) :=
    ⟨unionWord e w.word v.word, count_unionWord w.count_eq_two v.count_eq_two⟩
  refine ⟨u.diagram (by simpa using h), (u.equivalent_relabel _).exists_isIsolated_iff.1
    ⟨.inl x, .inl (e (.inl s)), p.map .inl, q.map .inl, r.map .inl, ?_, fun y hy => ?_⟩, ?_⟩
  · simpa [u, unionWord, Skeleton.SameOrder] using
      List.IsRotated.map hx (Sum.inl : Fin i → Fin i ⊕ Fin j)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [count_map Sum.inl_injective]
    exact hq z hz
  · rw [unionClass_mk, ← classOf_word]

end ChordDiagram

namespace FramedChordSpace

open ChordWord

/-- The four-term relations of the first part hold in the union. -/
lemma satisfiesFourTerm_unionClass_left (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (E : ChordDiagram (Skeleton.circles b) j) :
    SatisfiesFourTerm fun D : ChordDiagram (Skeleton.circles a) i => D.unionClass R e m E := by
  obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
  intro T
  rw [T.sum_fixedEnds (fun D => D.unionClass R e m (ChordDiagram.mk v))
    (fun u => classOf R m (unionWord e u v.word)) fun w => rfl]
  refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R) (n := m) (unionWord e T.word v.word)
    (.inl T.fixedChord) (.inl T.movingChord) (by simpa using T.fixedChord_ne_movingChord)
    (by simpa using h) ?_)
  · rw [sum_component e, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0),
      Finset.sum_empty, add_zero]
    refine Eq.trans ?_ (add_eq_left.2 (Finset.sum_eq_zero fun s _ =>
      travel_eq_zero (by simp [unionWord]) _)).symm
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [unionWord_left, travel_map Sum.inl_injective]
    refine congrArg _ (funext fun r => congrArg _ (funext ?_))
    refine forall_component e (fun s' => ?_) fun s' => ?_
    · by_cases hs : s' = s <;> simp [unionWord, hs]
    · simp [unionWord]
  · rintro (x | y)
    · rw [count_unionWord_inl, T.count_eq]
      simp
    · rw [count_unionWord_inr, v.count_eq_two]
      simp

/-- The four-term relations of the second part hold in the union. -/
lemma satisfiesFourTerm_unionClass_right (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (D : ChordDiagram (Skeleton.circles a) i) :
    SatisfiesFourTerm fun E : ChordDiagram (Skeleton.circles b) j => D.unionClass R e m E := by
  simpa only [ChordDiagram.unionClass_comm e D] using satisfiesFourTerm_unionClass_left (R := R)
    ((Equiv.sumComm (Fin b) (Fin a)).trans e) ((Nat.add_comm j i).trans h) D

/-- The union of diagrams on disjoint sets of circles, as a bilinear map modulo the four-term
relations. -/
def union (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m) :
    FramedChordSpace R (Skeleton.circles a) i →ₗ[R] FramedChordSpace R (Skeleton.circles b) j →ₗ[R]
      FramedChordSpace R (Skeleton.circles c) m :=
  lift (fun D => lift (fun E => D.unionClass R e m E) (satisfiesFourTerm_unionClass_right e h D))
    fun T => linearMap_ext fun E => by
      simpa only [LinearMap.sum_apply, LinearMap.sub_apply, lift_ofDiagram, LinearMap.zero_apply]
        using satisfiesFourTerm_unionClass_left e h E T

/-- The union of the classes of two diagrams. -/
lemma union_ofDiagram (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (D : ChordDiagram (Skeleton.circles a) i) (E : ChordDiagram (Skeleton.circles b) j) :
    union e h (ofDiagram R D) (ofDiagram R E) = D.unionClass R e m E :=
  (LinearMap.congr_fun (lift_ofDiagram _ _ D) _).trans
    (lift_ofDiagram _ (satisfiesFourTerm_unionClass_right e h D) E)

/-- The union of the classes of words. -/
lemma union_classOf (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    {w : (Skeleton.circles a).Component → List α} (hi : Fintype.card α = i)
    (hw : ∀ x, ∑ d, (w d).count x = 2)
    {v : (Skeleton.circles b).Component → List β} (hj : Fintype.card β = j)
    (hv : ∀ y, ∑ d, (v d).count y = 2) :
    union e h (classOf R i w) (classOf R j v) = classOf R m (unionWord e w v) := by
  rw [show classOf R i w = ofDiagram R ((⟨w, hw⟩ : ChordWord _ α).diagram hi) from
      classOf_word ⟨w, hw⟩ hi,
    show classOf R j v = ofDiagram R ((⟨v, hv⟩ : ChordWord _ β).diagram hj) from
      classOf_word ⟨v, hv⟩ hj, ChordWord.diagram, ChordWord.diagram, union_ofDiagram,
    ChordDiagram.unionClass_mk]
  exact (classOf_congr ((Fintype.equivFinOfCardEq hi).sumCongr (Fintype.equivFinOfCardEq hj))
    (sameOrder_unionWord (fun _ => .refl _) fun _ => .refl _)).symm

/-- The union commutes with the connected sum at a circle of the first part. -/
theorem union_connectSumAt_left (e : Fin a ⊕ Fin b ≃ Fin c) (s : Fin a) {i' m' : ℕ}
    (h₁ : i + k = i') (h₂ : i' + j = n) (h₃ : i + j = m') (h₄ : m' + k = n)
    (x : FramedChordSpace R (Skeleton.circles a) i)
    (y : FramedChordSpace R (Skeleton.circles b) j) (z : FramedChordSpace R Skeleton.circle k) :
    union e h₂ (connectSumAt (.inl s) h₁ x z) y =
      connectSumAt (.inl (e (.inl s))) h₄ (union e h₃ x y) z := by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram E =>
      induction z using induction_on with
      | diagram F =>
        obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
        obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
        obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective F
        have hl : ∀ x : Fin i ⊕ Fin k,
            ∑ g, (spliceWord (X := Skeleton.circles a) (.inl s) w.word (u.word (.inl 0)) g).count x
              = 2 :=
          fun x => ChordDiagram.count_splice _ w u.cutOpen x
        let f : Fin i ⊕ Fin j ≃ Fin m' := Fintype.equivFinOfCardEq (by simpa using h₃)
        let U : ChordWord (Skeleton.circles c) (Fin i ⊕ Fin j) :=
          ⟨unionWord e w.word v.word, count_unionWord w.count_eq_two v.count_eq_two⟩
        rw [connectSumAt_mk, union_ofDiagram, ChordDiagram.unionClass_mk,
          show classOf R m' (unionWord e w.word v.word) = ofDiagram R (.mk (U.relabel f)) by
            rw [← classOf_word_fin]; exact classOf_congr f fun _ => .refl _,
          connectSumAt_mk, ← classOf_word_fin v, union_classOf e h₂ (by simpa using h₁) hl
            (Fintype.card_fin j) v.count_eq_two]
        refine classOf_congr ((Equiv.sumAssoc _ _ _).trans
          (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
            ((Equiv.sumAssoc _ _ _).symm.trans (f.sumCongr (Equiv.refl _)))))
          (forall_component e (fun s' => ?_) fun s' => ?_)
        · refine .of_eq ?_
          by_cases hs : s' = s
          · subst hs; simp [unionWord, spliceWord, U, Function.comp_def]
          · simp [unionWord, spliceWord, U, hs, Function.comp_def]
        · exact .of_eq (by simp [unionWord, spliceWord, U, Function.comp_def])
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
      | smul r p hp => simp only [map_smul, LinearMap.smul_apply, hp]
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul r p hp => simp only [map_smul, LinearMap.smul_apply, hp]
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r p hp => simp only [map_smul, LinearMap.smul_apply, hp]

/-- The union does not depend on the order of its parts. -/
theorem union_comm (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m) (h' : j + i = m)
    (x : FramedChordSpace R (Skeleton.circles a) i)
    (y : FramedChordSpace R (Skeleton.circles b) j) :
    union e h x y = union ((Equiv.sumComm (Fin b) (Fin a)).trans e) h' y x := by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram E => rw [union_ofDiagram, union_ofDiagram, ChordDiagram.unionClass_comm]
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul r p hp => simp only [map_smul, LinearMap.smul_apply, hp]
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r p hp => simp only [map_smul, LinearMap.smul_apply, hp]

end FramedChordSpace

namespace ChordSpace

/-- The union with the class of a diagram with an isolated chord vanishes modulo the one-term
relations. -/
lemma ofFramed_unionClass_of_isolated (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    {D : ChordDiagram (Skeleton.circles a) i} (hD : D.HasIsolatedChord)
    (E : ChordDiagram (Skeleton.circles b) j) : ofFramed R (D.unionClass R e m E) = 0 := by
  obtain ⟨D', hD', he⟩ := ChordDiagram.unionClass_eq_isolated (R := R) e h hD E
  rw [he, ofFramed_ofDiagram, satisfiesOneTerm_ofDiagram R D' hD']

/-- The union with the class of one diagram. -/
def unionLeft (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (D : ChordDiagram (Skeleton.circles a) i) :
    ChordSpace R (Skeleton.circles b) j →ₗ[R] ChordSpace R (Skeleton.circles c) m :=
  lift (fun E => ofFramed R (D.unionClass R e m E))
    (fun T => by
      simpa only [map_sum, map_sub, map_zero] using congrArg (ofFramed R)
        (FramedChordSpace.satisfiesFourTerm_unionClass_right (R := R) e h D T))
    fun E hE => (congrArg (ofFramed R) (ChordDiagram.unionClass_comm e D E)).trans
      (ofFramed_unionClass_of_isolated _ ((Nat.add_comm j i).trans h) hE D)

/-- The union with the class of one diagram at the class of another. -/
lemma unionLeft_ofDiagram (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (D : ChordDiagram (Skeleton.circles a) i) (E : ChordDiagram (Skeleton.circles b) j) :
    unionLeft e h D (ofDiagram R E) = ofFramed R (D.unionClass R e m E) :=
  lift_ofDiagram _ _ _ E

/-- The union of diagrams on disjoint sets of circles, as a bilinear map modulo the four-term and
one-term relations. -/
def union (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m) :
    ChordSpace R (Skeleton.circles a) i →ₗ[R] ChordSpace R (Skeleton.circles b) j →ₗ[R]
      ChordSpace R (Skeleton.circles c) m :=
  lift (unionLeft e h)
    (fun T => linearMap_ext fun E => by
      simp only [LinearMap.sum_apply, LinearMap.sub_apply, unionLeft_ofDiagram,
        LinearMap.zero_apply]
      simpa only [map_sum, map_sub, map_zero] using congrArg (ofFramed R)
        (FramedChordSpace.satisfiesFourTerm_unionClass_left (R := R) e h E T))
    fun D hD => linearMap_ext fun E =>
      (unionLeft_ofDiagram e h D E).trans (ofFramed_unionClass_of_isolated e h hD E)

/-- The union commutes with the quotient map from framed diagrams. -/
theorem union_ofFramed (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (x : FramedChordSpace R (Skeleton.circles a) i)
    (y : FramedChordSpace R (Skeleton.circles b) j) :
    union e h (ofFramed R x) (ofFramed R y) = ofFramed R (FramedChordSpace.union e h x y) := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    induction y using FramedChordSpace.induction_on with
    | diagram E =>
      rw [ofFramed_ofDiagram, ofFramed_ofDiagram, FramedChordSpace.union_ofDiagram]
      exact (LinearMap.congr_fun (lift_ofDiagram _ _ _ D) _).trans (unionLeft_ofDiagram e h D E)
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | smul r p hp => simp only [map_smul, hp]
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r p hp => simp only [map_smul, LinearMap.smul_apply, hp]

/-- The union commutes with the connected sum at a circle of the first part. -/
theorem union_connectSumAt_left (e : Fin a ⊕ Fin b ≃ Fin c) (s : Fin a) {i' m' : ℕ}
    (h₁ : i + k = i') (h₂ : i' + j = n) (h₃ : i + j = m') (h₄ : m' + k = n)
    (x : ChordSpace R (Skeleton.circles a) i) (y : ChordSpace R (Skeleton.circles b) j)
    (z : ChordSpace R Skeleton.circle k) :
    union e h₂ (connectSumAt (.inl s) h₁ x z) y =
      connectSumAt (.inl (e (.inl s))) h₄ (union e h₃ x y) z := by
  obtain ⟨x, rfl⟩ := ofFramed_surjective R x
  obtain ⟨y, rfl⟩ := ofFramed_surjective R y
  obtain ⟨z, rfl⟩ := ofFramed_surjective R z
  rw [connectSumAt_ofFramed, union_ofFramed, union_ofFramed, connectSumAt_ofFramed,
    FramedChordSpace.union_connectSumAt_left]

/-- The union does not depend on the order of its parts. -/
theorem union_comm (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m) (h' : j + i = m)
    (x : ChordSpace R (Skeleton.circles a) i) (y : ChordSpace R (Skeleton.circles b) j) :
    union e h x y = union ((Equiv.sumComm (Fin b) (Fin a)).trans e) h' y x := by
  obtain ⟨x, rfl⟩ := ofFramed_surjective R x
  obtain ⟨y, rfl⟩ := ofFramed_surjective R y
  rw [union_ofFramed, union_ofFramed, FramedChordSpace.union_comm]


open ChordWord

/-- A term of the deframing of united words is the union of terms. -/
lemma shrinkTerm_unionWord (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    {w : (Skeleton.circles a).Component → List α} (hi : Fintype.card α = i)
    (hw : ∀ x, ∑ d, (w d).count x = 2)
    {v : (Skeleton.circles b).Component → List β} (hj : Fintype.card β = j)
    (hv : ∀ y, ∑ d, (v d).count y = 2) (J₁ : Finset α) (J₂ : Finset β) :
    shrinkTerm R m (J₁.disjSum J₂) (unionWord e w v) =
      FramedChordSpace.union e h (shrinkTerm R i J₁ w) (shrinkTerm R j J₂ v) := by
  have hcard : Fintype.card (α ⊕ β) = m := by simp [hi, hj, h]
  have hl : ∀ x : α, Sum.inl x ∈ selfChords (unionWord e w v) ↔ x ∈ selfChords w := fun x => by
    simp only [selfChords, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd⟩
      revert d
      refine forall_component e (fun s hs => ⟨.inl s, ?_⟩) fun s hs => ?_
      · simpa [unionWord, count_map Sum.inl_injective] using hs
      · simp [unionWord, List.count_eq_zero.2 (show Sum.inl x ∉ (v (.inl s)).map Sum.inr by simp)]
          at hs
    · rintro ⟨d | d, hd⟩
      · exact ⟨.inl (e (.inl d)), by simpa [unionWord, count_map Sum.inl_injective] using hd⟩
      · exact d.elim0
  have hr : ∀ y : β, Sum.inr y ∈ selfChords (unionWord e w v) ↔ y ∈ selfChords v := fun y => by
    simp only [selfChords, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd⟩
      revert d
      refine forall_component e (fun s hs => ?_) fun s hs => ⟨.inl s, ?_⟩
      · simp [unionWord, List.count_eq_zero.2 (show Sum.inr y ∉ (w (.inl s)).map Sum.inl by simp)]
          at hs
      · simpa [unionWord, count_map Sum.inr_injective] using hs
    · rintro ⟨d | d, hd⟩
      · exact ⟨.inl (e (.inr d)), by simpa [unionWord, count_map Sum.inr_injective] using hd⟩
      · exact d.elim0
  have hsub : J₁.disjSum J₂ ⊆ selfChords (unionWord e w v) ↔
      J₁ ⊆ selfChords w ∧ J₂ ⊆ selfChords v := by
    simp only [Finset.subset_iff, Sum.forall, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, hl,
        hr]
  unfold shrinkTerm
  by_cases h₁ : J₁ ⊆ selfChords w
  swap
  · rw [if_neg fun h' => h₁ (hsub.1 h').1, if_neg h₁, map_zero, LinearMap.zero_apply]
  by_cases h₂ : J₂ ⊆ selfChords v
  swap
  · rw [if_neg fun h' => h₂ (hsub.1 h').2, if_neg h₂, map_zero]
  rw [if_pos (hsub.2 ⟨h₁, h₂⟩), if_pos h₁, if_pos h₂, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, Finset.card_disjSum, pow_add, FramedChordSpace.union_classOf e h hi
      (fun x => (count_shrink h₁ (fun b _ => hw b) x).trans (hw x)) hj
      (fun y => (count_shrink h₂ (fun b _ => hv b) y).trans (hv y)), mul_comm]
  refine congrArg _ ?_
  let u : (Skeleton.circles c).Component → List (α ⊕ β) :=
    unionWord e (fun d => (w d).filter (· ∉ J₁)) fun d => (v d).filter (· ∉ J₂)
  let k : (Skeleton.circles c).Component → List (α ⊕ β) := unionWord e
    (fun d => (J₁.filter (· ∈ w d)).toList) fun d => (J₂.filter (· ∈ v d)).toList
  have hk : ∀ d, u d ++ kinks (k d) = unionWord e (shrink J₁ w) (shrink J₂ v) d := by
    refine forall_component e (fun s => ?_) fun s => ?_ <;>
      simp [u, k, unionWord, shrink, map_kinks]
  have hu : ∀ d, (unionWord e w v d).filter (· ∉ J₁.disjSum J₂) = u d := by
    refine forall_component e (fun s => ?_) fun s => ?_ <;>
      simp [u, unionWord, List.filter_map, Function.comp_def]
  have hperm : ∀ d, ((J₁.disjSum J₂).filter (· ∈ unionWord e w v d)).toList.Perm (k d) := by
    refine forall_component e (fun s => ?_) fun s => ?_
    · refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by
        simpa [k, unionWord] using (Finset.nodup_toList _).map Sum.inl_injective)).2 fun z => ?_
      rcases z with x | y <;> simp [k, unionWord]
    · refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by
        simpa [k, unionWord] using (Finset.nodup_toList _).map Sum.inr_injective)).2 fun z => ?_
      rcases z with x | y <;> simp [k, unionWord]
  refine (classOf_kinks_congr hcard (u' := u) (k' := k) (fun d => .of_eq (hu d)) hperm
    fun z => ?_).trans ?_
  · exact (count_shrink (hsub.2 ⟨h₁, h₂⟩) (fun z _ => count_unionWord hw hv z) z).trans
      (count_unionWord hw hv z)
  · exact congrArg _ (funext hk)

/-- Deframing commutes with the union. -/
theorem deframeOnComponents_union (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (x : ChordSpace R (Skeleton.circles a) i) (y : ChordSpace R (Skeleton.circles b) j) :
    deframeOnComponents (union e h x y) =
      FramedChordSpace.union e h (deframeOnComponents x) (deframeOnComponents y) := by
  suffices key : (union e h).compr₂ deframeOnComponents =
      (FramedChordSpace.union (R := R) e h).compl₁₂ deframeOnComponents deframeOnComponents from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine linearMap_ext fun D => linearMap_ext fun E => ?_
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
  let U : ChordWord (Skeleton.circles c) (Fin i ⊕ Fin j) :=
    ⟨unionWord e w.word v.word, count_unionWord w.count_eq_two v.count_eq_two⟩
  have hcard : Fintype.card (Fin i ⊕ Fin j) = m := by simpa using h
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, ← ofFramed_ofDiagram R (.mk w),
    ← ofFramed_ofDiagram R (.mk v), union_ofFramed, FramedChordSpace.union_ofDiagram,
    ChordDiagram.unionClass_mk, show classOf R m (unionWord e w.word v.word) =
      FramedChordSpace.ofDiagram R (U.diagram hcard) from classOf_word U hcard,
    ofFramed_ofDiagram, ofFramed_ofDiagram, ofFramed_ofDiagram, deframeOnComponents_ofDiagram,
    deframeOnComponents_ofDiagram, deframeOnComponents_ofDiagram]
  show ChordDiagram.deframeWord R (U.relabel (Fintype.equivFinOfCardEq hcard)) =
    FramedChordSpace.union e h (ChordDiagram.deframeWord R w) (ChordDiagram.deframeWord R v)
  simp only [ChordDiagram.deframeWord, map_sum, LinearMap.sum_apply]
  have hinner : ∀ J₁ J₂, shrinkTerm R m (J₁.disjSum J₂) U.word =
      FramedChordSpace.union e h (shrinkTerm R i J₁ w.word) (shrinkTerm R j J₂ v.word) :=
    shrinkTerm_unionWord e h (Fintype.card_fin i) w.count_eq_two (Fintype.card_fin j)
      v.count_eq_two
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun p : Finset (Fin i) × Finset (Fin j) =>
    FramedChordSpace.union e h (shrinkTerm R i p.1 w.word) (shrinkTerm R j p.2 v.word)))
  simp only [← hinner]
  refine (Fintype.sum_equiv (Finset.sumEquiv.symm.toEquiv.trans
    (Fintype.equivFinOfCardEq hcard).finsetCongr) _ _ fun p => ?_).symm
  rw [shrinkTerm_map (Fintype.equivFinOfCardEq hcard) hcard _ U.count_eq_two]
  rfl

end ChordSpace

end Canon.FiniteType
