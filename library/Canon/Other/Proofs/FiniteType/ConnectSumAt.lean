import Canon.Other.Proofs.FiniteType.UnframedConnectSum
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.BlockMove

/-!
# Connected sum on one component

A diagram on a circle is cut open and spliced into one component of a diagram on any skeleton.
Modulo the four-term relations the place of the cut and the place of the splice do not matter, so
this is a bilinear map; diagrams with an isolated chord go to diagrams with an isolated chord, so
it descends to the diagrams modulo the one-term relations as well.
-/

noncomputable section

namespace Canon.FiniteType

variable {X : Skeleton} {R : Type*} [CommRing R] {i j n : ℕ} {α β : Type*} [DecidableEq α]
  [DecidableEq β]

attribute [local instance 2000] instBEqOfDecidableEq

namespace ChordWord

/-- The words of `w` followed, on the component `c`, by the block `b`. -/
def spliceWord (c : X.Component) (w : X.Component → List α) (b : List β) (d : X.Component) :
    List (α ⊕ β) :=
  (w d).map .inl ++ (if d = c then b else []).map .inr

theorem count_spliceWord_inl (c : X.Component) (w : X.Component → List α) (b : List β) (a : α) :
    ∑ d, (spliceWord c w b d).count (.inl a) = ∑ d, (w d).count a :=
  Finset.sum_congr rfl fun _ _ =>
    (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).1

theorem count_spliceWord_inr (c : X.Component) (w : X.Component → List α) (b : List β) (a : β) :
    ∑ d, (spliceWord c w b d).count (.inr a) = b.count a := by
  refine (Finset.sum_eq_single c (fun d _ hd => ?_) fun h => absurd (Finset.mem_univ c) h).trans ?_
  · simp [spliceWord, hd, List.count_eq_zero]
  · rw [spliceWord, if_pos rfl]
    exact (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).2

variable [Fintype α] [Fintype β]

/-- Words in the same order give the same class after splicing. -/
theorem classOf_splice_sameOrder (c : X.Component) {w w' : X.Component → List α} {b : List β}
    (hcard : Fintype.card α + Fintype.card β = n) (hw : ∀ a, ∑ d, (w d).count a = 2)
    (hb : ∀ a, b.count a = 2) (h : ∀ d, X.SameOrder d (w d) (w' d)) :
    classOf R n (spliceWord c w b) = classOf R n (spliceWord c w' b) := by
  rcases c with c | c
  swap
  · refine classOf_congr_order fun d => ?_
    rcases d with d | d
    · simpa [spliceWord] using (h (.inl d)).map Sum.inl
    · exact .of_eq (by rw [spliceWord, spliceWord, (h (.inr d) : w (.inr d) = w' (.inr d))])
  obtain ⟨k, hk⟩ : w (.inl c) ~r w' (.inl c) := h (.inl c)
  set p := k % (w (.inl c)).length with hp
  have e : w (.inl c) = (w (.inl c)).take p ++ (w (.inl c)).drop p := (List.take_append_drop p _).symm
  have e' : w' (.inl c) = (w (.inl c)).drop p ++ (w (.inl c)).take p := by
    rw [← hk, List.rotate_eq_drop_append_take_mod]
  set u := ((w (.inl c)).take p).map (Sum.inl : α → α ⊕ β)
  set v := ((w (.inl c)).drop p).map (Sum.inl : α → α ⊕ β)
  set B := b.map (Sum.inr : β → α ⊕ β)
  have hcard' : Fintype.card (α ⊕ β) = n := by simpa using hcard
  have key := classOf_block_to_end (R := R) (spliceWord (.inl c) w' b) (.inl c) v B u hcard'
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rw [count_map Sum.inr_injective, hb])
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp [B])
    (fun x => by
      have hperm : (v ++ B ++ u).Perm (spliceWord (.inl c) w' b (.inl c)) := by
        rw [spliceWord, if_pos rfl, e', List.map_append, List.append_assoc, List.append_assoc]
        exact List.Perm.append_left v List.perm_append_comm
      refine (Finset.sum_congr rfl fun d _ => ?_).trans (?_ :
        ∑ d, (spliceWord (.inl c) w' b d).count x = 2)
      · by_cases hd : d = .inl c
        · subst hd
          rw [Function.update_self, hperm.count_eq]
        · rw [Function.update_of_ne hd]
      · rcases x with a | a
        · rw [count_spliceWord_inl, ← hw a]
          exact Finset.sum_congr rfl fun d _ => ((h d).perm.count_eq a).symm
        · rw [count_spliceWord_inr, hb])
  refine Eq.trans (classOf_congr_order fun d => ?_) (key.trans (classOf_congr_order fun d => ?_))
  · by_cases hd : d = .inl c
    · subst hd
      rw [Function.update_self, spliceWord, if_pos rfl, e, List.map_append, List.append_assoc u,
        List.append_assoc]
      show u ++ (v ++ B) ~r v ++ (B ++ u)
      rw [← List.append_assoc v]
      exact List.isRotated_append
    · rw [Function.update_of_ne hd]
      simpa [spliceWord, hd] using (h d).map Sum.inl
  · by_cases hd : d = .inl c
    · subst hd
      exact .of_eq (by rw [Function.update_self, spliceWord, if_pos rfl, e', List.map_append])
    · rw [Function.update_of_ne hd]

theorem Equivalent.classOf_splice (c : X.Component) {w w' : ChordWord X (Fin i)}
    (h : w.Equivalent w') {b b' : ChordWord Skeleton.interval (Fin j)} (h' : b.Equivalent b')
    (hn : i + j = n) : classOf R n (spliceWord c w.word (b.word (.inr 0))) =
      classOf R n (spliceWord c w'.word (b'.word (.inr 0))) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine Eq.trans (classOf_congr (e.sumCongr f) fun d => .of_eq (?_ : _ =
      spliceWord c (w.relabel e).word (b'.word (.inr 0)) d))
    (classOf_splice_sameOrder c (by simpa using hn) (w.relabel e).count_eq_two
      (fun a => by simpa using b'.count_eq_two a) he)
  have hf' : (b.word (.inr 0)).map f = b'.word (.inr 0) := hf (.inr 0)
  by_cases hd : d = c <;>
    simp [spliceWord, hd, ← hf', List.map_map, Function.comp_def]

end ChordWord

namespace ChordDiagram

open ChordWord

/-- The class of a diagram with a diagram on the interval spliced into the component `c`. -/
def spliceClass (R : Type*) [CommRing R] (c : X.Component) (hn : i + j = n)
    (D : ChordDiagram X i) (E : ChordDiagram Skeleton.interval j) : FramedChordSpace R X n :=
  Quotient.liftOn₂ D E (fun w b => classOf R n (spliceWord c w.word (b.word (.inr 0))))
    fun _ _ _ _ h h' => h.classOf_splice c h' hn

theorem spliceClass_mk (c : X.Component) (hn : i + j = n) (w : ChordWord X (Fin i))
    (b : ChordWord Skeleton.interval (Fin j)) :
    (mk w).spliceClass R c hn (mk b) = classOf R n (spliceWord c w.word (b.word (.inr 0))) := rfl

theorem count_splice (c : X.Component) (w : ChordWord X (Fin i))
    (b : ChordWord Skeleton.interval (Fin j)) (a : Fin i ⊕ Fin j) :
    ∑ d, (spliceWord c w.word (b.word (.inr 0)) d).count a = 2 := by
  rcases a with a | a
  · rw [count_spliceWord_inl, w.count_eq_two]
  · rw [count_spliceWord_inr]
    simpa using b.count_eq_two a

theorem spliceClass_eq_isolated_left (c : X.Component) (hn : i + j = n) {D : ChordDiagram X i}
    (hD : D.HasIsolatedChord) (E : ChordDiagram Skeleton.interval j) :
    ∃ D' : ChordDiagram X n, D'.HasIsolatedChord ∧
      D.spliceClass R c hn E = FramedChordSpace.ofDiagram R D' := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨b, rfl⟩ := mk_surjective E
  obtain ⟨a, e, p, q, r, he, hq⟩ := hD
  let w' : ChordWord X (Fin i) :=
    { word := Function.update w.word e (p ++ [a] ++ q ++ [a] ++ r)
      count_eq_two := fun x => (Finset.sum_congr rfl fun d _ => by
        by_cases hd : d = e
        · subst hd; rw [Function.update_self, he.perm.count_eq]
        · rw [Function.update_of_ne hd]).trans (w.count_eq_two x) }
  have hw : w.Equivalent w' := ⟨Equiv.refl _, fun d => by
    by_cases hd : d = e
    · subst hd; simpa [w'] using he
    · exact .of_eq (by simp [w', hd])⟩
  let u : ChordWord X (Fin i ⊕ Fin j) :=
    ⟨spliceWord c w'.word (b.word (.inr 0)), count_splice c w' b⟩
  refine ⟨u.diagram (by simpa using hn), (u.equivalent_relabel _).exists_isIsolated_iff.1
    ⟨.inl a, e, p.map .inl, q.map .inl,
      r.map .inl ++ (if e = c then b.word (.inr 0) else []).map .inr, .of_eq ?_, fun x hx => ?_⟩,
    ?_⟩
  · simp [u, spliceWord, w']
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [count_map Sum.inl_injective]
    exact hq y hy
  · rw [mk_eq_mk.2 hw, spliceClass_mk, ← classOf_word]

theorem spliceClass_eq_isolated_right (c : X.Component) (hn : i + j = n) (D : ChordDiagram X i)
    {E : ChordDiagram Skeleton.interval j} (hE : E.HasIsolatedChord) :
    ∃ D' : ChordDiagram X n, D'.HasIsolatedChord ∧
      D.spliceClass R c hn E = FramedChordSpace.ofDiagram R D' := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨b, rfl⟩ := mk_surjective E
  obtain ⟨a, e, p, q, r, he, hq⟩ := hE
  rcases e with e | e
  · exact e.elim0
  have he' : b.word (.inr 0) = p ++ [a] ++ q ++ [a] ++ r := by rwa [Subsingleton.elim 0 e]
  let u : ChordWord X (Fin i ⊕ Fin j) :=
    ⟨spliceWord c w.word (b.word (.inr 0)), count_splice c w b⟩
  refine ⟨u.diagram (by simpa using hn), (u.equivalent_relabel _).exists_isIsolated_iff.1
    ⟨.inr a, c, (w.word c).map .inl ++ p.map .inr, q.map .inr, r.map .inr, .of_eq ?_,
      fun x hx => ?_⟩, ?_⟩
  · simp [u, spliceWord, he']
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [count_map Sum.inr_injective]
    exact hq y hy
  · rw [spliceClass_mk, ← classOf_word]

end ChordDiagram

namespace FramedChordSpace

open ChordWord

theorem satisfiesFourTerm_spliceClass_left (c : X.Component) (hn : i + j = n)
    (E : ChordDiagram Skeleton.interval j) :
    SatisfiesFourTerm fun D : ChordDiagram X i => D.spliceClass R c hn E := by
  obtain ⟨b, rfl⟩ := ChordDiagram.mk_surjective E
  intro T
  rw [T.sum_fixedEnds (fun D => D.spliceClass R c hn (ChordDiagram.mk b))
    (fun v => classOf R n (spliceWord c v (b.word (.inr 0)))) fun w => rfl]
  refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R) (spliceWord c T.word (b.word (.inr 0)))
    (.inl T.fixedChord) (.inl T.movingChord) (by simpa using T.fixedChord_ne_movingChord)
    (n := n) (by simpa using hn) ?_)
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [spliceWord, travel_append, travel_eq_zero (l := List.map Sum.inr _) (by simp), add_zero,
      travel_map Sum.inl_injective]
    refine congrArg _ (funext fun r => congrArg _ (funext fun f => ?_))
    by_cases hf : f = d <;> simp [hf, spliceWord]
  · rintro (a | a)
    · rw [count_spliceWord_inl, T.count_eq]
      simp
    · rw [count_spliceWord_inr]
      simpa using b.count_eq_two a

theorem satisfiesFourTerm_spliceClass_right (c : X.Component) (hn : i + j = n)
    (D : ChordDiagram X i) :
    SatisfiesFourTerm fun E : ChordDiagram Skeleton.interval j => D.spliceClass R c hn E := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  intro T
  rw [T.sum_fixedEnds (fun E => (ChordDiagram.mk w).spliceClass R c hn E)
    (fun v => classOf R n (spliceWord c w.word (v (.inr 0)))) fun b => rfl]
  refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R) (spliceWord c w.word (T.word (.inr 0)))
    (.inr T.fixedChord) (.inr T.movingChord) (by simpa using T.fixedChord_ne_movingChord)
    (n := n) (by simpa using hn) ?_)
  · rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one]
    refine ((Finset.sum_eq_single c (fun d _ hd => travel_eq_zero ?_ _)
      fun h => absurd (Finset.mem_univ c) h).trans ?_).symm
    · simp [spliceWord, hd]
    · rw [spliceWord, if_pos rfl, travel_append, travel_eq_zero (l := List.map Sum.inl _) (by simp),
        zero_add, travel_map Sum.inr_injective]
      refine congrArg _ (funext fun r => congrArg _ (funext fun f => ?_))
      by_cases hf : f = c <;> simp [hf, spliceWord]
  · rintro (a | a)
    · rw [count_spliceWord_inl, w.count_eq_two]
      simp
    · rw [count_spliceWord_inr]
      simpa using T.count_eq a

/-- A diagram on the circle, cut open and spliced into the component `c`, as a bilinear map on
diagrams modulo the four-term relations. On a skeleton of one circle it is the connected sum.




-/
def connectSumAt (c : X.Component) (hn : i + j = n) :
    FramedChordSpace R X i →ₗ[R] FramedChordSpace R Skeleton.circle j →ₗ[R]
      FramedChordSpace R X n :=
  (lift (fun D => lift (fun E => D.spliceClass R c hn E)
      (satisfiesFourTerm_spliceClass_right c hn D))
    fun T => linearMap_ext fun E => by
      simpa only [LinearMap.sum_apply, LinearMap.sub_apply, lift_ofDiagram, LinearMap.zero_apply]
        using satisfiesFourTerm_spliceClass_left c hn E T).compl₂ closeUpEquiv.symm.toLinearMap

theorem connectSumAt_ofDiagram (c : X.Component) (hn : i + j = n) (D : ChordDiagram X i)
    (E : ChordDiagram Skeleton.interval j) :
    connectSumAt c hn (ofDiagram R D) (closeUpEquiv (ofDiagram R E)) =
      D.spliceClass R c hn E := by
  rw [connectSumAt, LinearMap.compl₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun (lift_ofDiagram _ _ D) _).trans
    (lift_ofDiagram _ (satisfiesFourTerm_spliceClass_right c hn D) E)

theorem connectSumAt_mk (c : X.Component) (hn : i + j = n) (w : ChordWord X (Fin i))
    (v : ChordWord Skeleton.circle (Fin j)) :
    connectSumAt c hn (ofDiagram R (.mk w)) (ofDiagram R (.mk v)) =
      classOf R n (spliceWord c w.word (v.word (.inl 0))) := by
  rw [show ofDiagram R (.mk v) = closeUpEquiv (ofDiagram R (.mk v.cutOpen)) by
    rw [← ChordDiagram.cutClass_mk, ← closeUpEquiv_symm_ofDiagram, LinearEquiv.apply_symm_apply],
    connectSumAt_ofDiagram, ChordDiagram.spliceClass_mk]
  rfl

end FramedChordSpace

namespace ChordSpace

open FramedChordSpace (closeUpEquiv)

theorem ofFramed_connectSumAt_left (c : X.Component) (hn : i + j = n) {D : ChordDiagram X i}
    (hD : D.HasIsolatedChord) (b : FramedChordSpace R Skeleton.circle j) :
    ofFramed R (FramedChordSpace.connectSumAt c hn (FramedChordSpace.ofDiagram R D) b) = 0 := by
  obtain ⟨b, rfl⟩ := (closeUpEquiv (R := R)).surjective b
  induction b using FramedChordSpace.induction_on with
  | diagram E =>
    obtain ⟨D', hD', e⟩ := ChordDiagram.spliceClass_eq_isolated_left (R := R) c hn hD E
    rw [FramedChordSpace.connectSumAt_ofDiagram, e, ofFramed_ofDiagram,
      satisfiesOneTerm_ofDiagram R D' hD']
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | smul r x hx => simp only [map_smul, hx, smul_zero]

theorem ofFramed_connectSumAt_right (c : X.Component) (hn : i + j = n) (D : ChordDiagram X i)
    {E : ChordDiagram Skeleton.circle j} (hE : E.HasIsolatedChord) :
    ofFramed R (FramedChordSpace.connectSumAt c hn (FramedChordSpace.ofDiagram R D)
      (FramedChordSpace.ofDiagram R E)) = 0 := by
  obtain ⟨E', hE', e'⟩ := ChordDiagram.cutClass_eq_isolated (R := R) hE
  obtain ⟨D', hD', e⟩ := ChordDiagram.spliceClass_eq_isolated_right (R := R) c hn D hE'
  rw [show FramedChordSpace.ofDiagram R E = closeUpEquiv (FramedChordSpace.ofDiagram R E') by
      rw [← e', ← FramedChordSpace.closeUpEquiv_symm_ofDiagram, LinearEquiv.apply_symm_apply],
    FramedChordSpace.connectSumAt_ofDiagram, e, ofFramed_ofDiagram,
    satisfiesOneTerm_ofDiagram R D' hD']

/-- The connected sum of the class of one diagram with unframed diagrams on the circle. -/
def connectSumAtLeft (c : X.Component) (hn : i + j = n) (D : ChordDiagram X i) :
    ChordSpace R Skeleton.circle j →ₗ[R] ChordSpace R X n :=
  lift
    (fun E => ofFramed R (FramedChordSpace.connectSumAt c hn (FramedChordSpace.ofDiagram R D)
      (FramedChordSpace.ofDiagram R E)))
    (fun T => by
      simpa only [map_sum, map_sub, map_zero] using congrArg
        (fun x => ofFramed R
          (FramedChordSpace.connectSumAt c hn (FramedChordSpace.ofDiagram R D) x))
        (FramedChordSpace.satisfiesFourTerm_ofDiagram R T))
    fun _ hE => ofFramed_connectSumAt_right c hn D hE

theorem connectSumAtLeft_ofDiagram (c : X.Component) (hn : i + j = n) (D : ChordDiagram X i)
    (E : ChordDiagram Skeleton.circle j) :
    connectSumAtLeft c hn D (ofDiagram R E) = ofFramed R
      (FramedChordSpace.connectSumAt c hn (FramedChordSpace.ofDiagram R D)
        (FramedChordSpace.ofDiagram R E)) :=
  lift_ofDiagram _ _ _ E

/-- The connected sum with a diagram on the circle at the component `c`, on diagrams modulo the
four-term and one-term relations.




-/
def connectSumAt (c : X.Component) (hn : i + j = n) :
    ChordSpace R X i →ₗ[R] ChordSpace R Skeleton.circle j →ₗ[R] ChordSpace R X n :=
  lift (connectSumAtLeft c hn)
    (fun T => linearMap_ext fun E => by
      simp only [LinearMap.sum_apply, LinearMap.sub_apply, connectSumAtLeft_ofDiagram,
        LinearMap.zero_apply]
      simpa only [map_sum, map_sub, map_zero, LinearMap.sum_apply, LinearMap.sub_apply,
        LinearMap.zero_apply] using congrArg
          (fun x => ofFramed R
            (FramedChordSpace.connectSumAt c hn x (FramedChordSpace.ofDiagram R E)))
          (FramedChordSpace.satisfiesFourTerm_ofDiagram R T))
    fun D hD => linearMap_ext fun E =>
      (connectSumAtLeft_ofDiagram c hn D E).trans (ofFramed_connectSumAt_left c hn hD _)

theorem connectSumAt_ofFramed (c : X.Component) (hn : i + j = n) (a : FramedChordSpace R X i)
    (b : FramedChordSpace R Skeleton.circle j) :
    connectSumAt c hn (ofFramed R a) (ofFramed R b) =
      ofFramed R (FramedChordSpace.connectSumAt c hn a b) := by
  induction a using FramedChordSpace.induction_on with
  | diagram D =>
    induction b using FramedChordSpace.induction_on with
    | diagram E =>
      rw [ofFramed_ofDiagram, ofFramed_ofDiagram]
      exact (LinearMap.congr_fun (lift_ofDiagram _ _ _ D) _).trans
        (connectSumAtLeft_ofDiagram c hn D E)
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end ChordSpace

end Canon.FiniteType
