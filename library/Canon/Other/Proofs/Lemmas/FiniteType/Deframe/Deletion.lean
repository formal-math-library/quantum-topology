import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Mul
import Mathlib.Algebra.Algebra.Rat

/-!
# Deleting one chord

The sum over the chords of a diagram of the diagram without that chord is a derivation of the
algebra of framed chord diagrams on the circle, with value one on `Θ`. It kills the deframed
diagrams, and they are the only lifts of unframed diagrams that it kills.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β]
  [Fintype β] {n i j : ℕ}

/-- The element of the algebra given by the chords in `J` of a word on the circle. -/
def subElem (R : Type*) [CommRing R] (l : List α) (J : Finset α) : CircleChordSum R :=
  DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) J.card
    (ChordWord.classOf R J.card fun _ : Skeleton.circle.Component => subList J l)

/-- The sum over the chords of a word of the element without that chord. -/
def deletionSum (R : Type*) [CommRing R] (l : List α) : CircleChordSum R :=
  ∑ a, subElem R l (Finset.univ.erase a)

omit [Fintype α] [Fintype β] in
/-- Subdiagrams are carried along renamings of the chords. -/
theorem subElem_congr (e : α ≃ β) {l : List α} {l' : List β} (h : l.map e ~r l') (J : Finset α) :
    subElem R l J = subElem R l' (J.map e.toEmbedding) := by
  rw [subElem, subElem, ← ChordDiagram.lof_classOf_congr (Finset.card_map e.toEmbedding).symm]
  refine congrArg _ ?_
  let f : {a // a ∈ J} ≃ {a // a ∈ J.map e.toEmbedding} := e.subtypeEquiv fun a => by simp
  refine ChordWord.classOf_congr f fun c => ?_
  have key : ∀ r : List α,
      (subList J r).map f = subList (J.map e.toEmbedding) (r.map e) := by
    intro r
    induction r with
    | nil => rfl
    | cons x r ih =>
      by_cases hx : x ∈ J
      · have hx' : e x ∈ J.map e.toEmbedding := by simpa using hx
        simp [subList_cons_of_mem hx, subList_cons_of_mem hx', ih, f]
      · have hx' : e x ∉ J.map e.toEmbedding := by simpa using hx
        simp [subList_cons_of_notMem hx, subList_cons_of_notMem hx', ih]
  rw [key]
  rcases c with c | c
  · exact isRotated_subList _ h
  · exact c.elim0

/-- Deleting one chord does not depend on the names of the chords or on the starting point. -/
theorem deletionSum_congr (e : α ≃ β) {l : List α} {l' : List β} (h : l.map e ~r l') :
    deletionSum R l = deletionSum R l' :=
  Fintype.sum_equiv e _ _ fun a => by
    rw [subElem_congr e h, Finset.map_erase, Finset.map_univ_equiv]
    rfl

/-- The whole word as a subdiagram of itself. -/
theorem subElem_univ (hn : Fintype.card α = n) (l : List α) :
    subElem R l Finset.univ = DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
      (ChordWord.classOf R n fun _ : Skeleton.circle.Component => l) := by
  rw [subElem, ChordDiagram.lof_classOf_congr (Finset.card_univ.trans hn)]
  refine congrArg _ (ChordWord.classOf_congr (Equiv.subtypeUnivEquiv Finset.mem_univ)
    fun c => ?_)
  have key : (subList Finset.univ l).map (Equiv.subtypeUnivEquiv Finset.mem_univ) = l :=
    (map_subtype_subList _ _).trans (by simp)
  rcases c with c | c
  · exact .of_eq key
  · exact c.elim0

/-- Deleting one chord of a connected sum deletes it in one of the summands. -/
theorem deletionSum_append {u : List α} (hu : ∀ a, u.count a = 2) {v : List β}
    (hv : ∀ b, v.count b = 2) :
    deletionSum R ((v.map Sum.inr ++ u.map Sum.inl : List (α ⊕ β))) =
      deletionSum R u * subElem R v Finset.univ + subElem R u Finset.univ * deletionSum R v := by
  rw [deletionSum, deletionSum, deletionSum, Fintype.sum_sum_type, Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
  · have h : (Finset.univ : Finset (α ⊕ β)).erase (.inl a) =
        (Finset.univ.erase a).disjSum Finset.univ := by
      ext x; rcases x with x | x <;> simp
    rw [h]
    exact lof_subList_disjSum hu hv _ _
  · have h : (Finset.univ : Finset (α ⊕ β)).erase (.inr a) =
        Finset.univ.disjSum (Finset.univ.erase a) := by
      ext x; rcases x with x | x <;> simp
    rw [h]
    exact lof_subList_disjSum hu hv _ _

omit [Fintype α] in
/-- A subdiagram of a subdiagram is a subdiagram. -/
theorem subElem_subList (l : List α) (J : Finset α) (K : Finset {a // a ∈ J}) :
    subElem R (subList J l) K =
      subElem R l (K.map (Function.Embedding.subtype _)) := by
  rw [subElem, subElem,
    ← ChordDiagram.lof_classOf_congr (Finset.card_map (Function.Embedding.subtype _)).symm]
  let f : {a // a ∈ K} ≃ {a // a ∈ K.map (Function.Embedding.subtype _)} :=
    Equiv.ofBijective (fun a => ⟨a.1.1, Finset.mem_map_of_mem _ a.2⟩)
      ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)), fun ⟨a, ha⟩ => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
        exact ⟨⟨b, hb⟩, rfl⟩⟩
  refine congrArg _ (ChordWord.classOf_congr f fun c => ?_)
  have key : ∀ r : List α, (subList K (subList J r)).map f =
      subList (K.map (Function.Embedding.subtype _)) r := by
    intro r
    induction r with
    | nil => rfl
    | cons x r ih =>
      by_cases hx : x ∈ J
      · by_cases hk : (⟨x, hx⟩ : {a // a ∈ J}) ∈ K
        · have hx' : x ∈ K.map (Function.Embedding.subtype _) :=
            Finset.mem_map_of_mem (Function.Embedding.subtype _) hk
          rw [subList_cons_of_mem hx, subList_cons_of_mem hk, subList_cons_of_mem hx',
            List.map_cons, ih]
          rfl
        · have hx' : x ∉ K.map (Function.Embedding.subtype _) := by simpa using fun _ => hk
          rw [subList_cons_of_mem hx, subList_cons_of_notMem hk, subList_cons_of_notMem hx', ih]
      · have hx' : x ∉ K.map (Function.Embedding.subtype _) := by
          simpa using fun h => absurd h hx
        rw [subList_cons_of_notMem hx, subList_cons_of_notMem hx', ih]
  rw [← key]

omit [Fintype α] in
/-- Deleting one chord of a subdiagram. -/
theorem deletionSum_subList (l : List α) (J : Finset α) :
    deletionSum R (subList J l) = ∑ a ∈ J, subElem R l (J.erase a) := by
  rw [deletionSum, ← Finset.sum_coe_sort J fun a => subElem R l (J.erase a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [subElem_subList, Finset.map_erase, Finset.univ_eq_attach, Finset.attach_map_val]
  rfl

namespace ChordDiagram

/-- The sum over the chords of a diagram on the circle of the diagram without that chord. -/
def deletion (R : Type*) [CommRing R] (D : ChordDiagram Skeleton.circle n) :
    CircleChordSum R :=
  Quotient.liftOn D (fun w => deletionSum R (w.word (.inl 0)))
    fun _ _ ⟨e, h⟩ => deletionSum_congr e (h (.inl 0))

/-- Deleting one chord respects the four-term relations. -/
theorem satisfiesFourTerm_deletion :
    SatisfiesFourTerm fun D : ChordDiagram Skeleton.circle n => D.deletion R := fun T => by
  refine (T.sum_fixedEnds (fun D => D.deletion R)
    (fun v => deletionSum R (v (.inl 0))) fun w => rfl).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one,
    Function.update_self, deletionSum, travel_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  let J := (Finset.univ : Finset (Fin n)).erase b
  let ψ : FramedChordSpace R Skeleton.circle J.card →+ CircleChordSum R :=
    (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) J.card).toAddMonoidHom
  refine (travel_map_addHom ψ _ _ _ _).trans ?_
  refine (congrArg ψ ?_).trans ψ.map_zero
  rw [travel_subList J _ _ _
    fun r => ChordWord.classOf R J.card fun _ : Skeleton.circle.Component => r]
  split_ifs with hJ
  · refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R)
      (fun _ : Skeleton.circle.Component => subList J (T.word (.inl 0))) ⟨_, hJ.1⟩ ⟨_, hJ.2⟩
      (by simpa using T.fixedChord_ne_movingChord) (Fintype.card_coe J) fun a => by
        simpa [count_subList, Subtype.ext_iff] using T.count_eq a)
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one]
    refine congrArg _ (funext fun r => congrArg _ (funext fun c => ?_))
    rcases c with c | c
    · simp [Subsingleton.elim c 0]
    · exact c.elim0
  · rfl

end ChordDiagram

namespace CircleChordSum

/-- Deleting one chord in all orders at once. -/
def chordDeletion : CircleChordSum R →ₗ[R] CircleChordSum R :=
  DirectSum.toModule R ℕ _ fun _ =>
    FramedChordSpace.lift (fun D => D.deletion R) ChordDiagram.satisfiesFourTerm_deletion

/-- The value on the class of one diagram. -/
theorem chordDeletion_diagram (w : ChordWord Skeleton.circle (Fin n)) :
    chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
        (FramedChordSpace.ofDiagram R (.mk w))) = deletionSum R (w.word (.inl 0)) := by
  rw [chordDeletion, DirectSum.toModule_lof, FramedChordSpace.lift_ofDiagram]
  rfl

/-- The value on a word with any names of chords. -/
theorem chordDeletion_subElem_univ (l : List α) (hl : ∀ a, l.count a = 2) :
    chordDeletion (subElem R l Finset.univ) = deletionSum R l := by
  let w : ChordWord Skeleton.circle α := ⟨fun _ => l, fun a => by simpa using hl a⟩
  rw [subElem_univ rfl, show ChordWord.classOf R (Fintype.card α)
      (fun _ : Skeleton.circle.Component => l) = FramedChordSpace.ofDiagram R (w.diagram rfl) from
    ChordWord.classOf_word w rfl, ChordWord.diagram, chordDeletion_diagram]
  exact (deletionSum_congr (Fintype.equivFinOfCardEq rfl) (.refl _)).symm

/-- Deleting one chord is a derivation. -/
theorem chordDeletion_mul (x y : CircleChordSum R) :
    chordDeletion (x * y) = chordDeletion x * y + x * chordDeletion y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]; abel
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, mul_add, hc, hd]; abel
    | of j b =>
      simp only [← DirectSum.lof_eq_of R]
      induction a using FramedChordSpace.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']; abel
      | smul r a ha => simp only [map_smul, smul_mul_assoc, smul_add, ha]
      | diagram D =>
        induction b using FramedChordSpace.induction_on with
        | zero => simp
        | add b b' hb hb' => simp only [map_add, mul_add, hb, hb']; abel
        | smul r b hb => simp only [map_smul, mul_smul_comm, smul_add, hb]
        | diagram E =>
          obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
          obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective E
          have hc : ∀ {k : ℕ} (W : ChordWord Skeleton.circle (Fin k)) a,
              (W.word (.inl 0)).count a = 2 := fun W a => by simpa using W.count_eq_two a
          have hw : ∀ {k : ℕ} (W : ChordWord Skeleton.circle (Fin k)),
              DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) k
                  (FramedChordSpace.ofDiagram R (.mk W)) =
                subElem R (W.word (.inl 0)) Finset.univ := fun W => by
            rw [subElem_univ (Fintype.card_fin _), ← ChordWord.classOf_word_fin]
            refine congrArg _ (congrArg _ (funext fun c => ?_))
            rcases c with c | c
            · rw [Subsingleton.elim c 0]
            · exact c.elim0
          rw [hw w, hw w', chordDeletion_subElem_univ _ (hc w),
            chordDeletion_subElem_univ _ (hc w')]
          have hu := hc w
          have hv := hc w'
          have hp : subElem R (w.word (.inl 0)) Finset.univ *
              subElem R (w'.word (.inl 0)) Finset.univ =
              subElem R ((w'.word (.inl 0)).map Sum.inr ++
                (w.word (.inl 0)).map Sum.inl : List (Fin i ⊕ Fin j)) Finset.univ := by
            rw [show (Finset.univ : Finset (Fin i ⊕ Fin j)) =
              Finset.univ.disjSum Finset.univ from Finset.univ_disjSum_univ.symm]
            exact (lof_subList_disjSum hu hv _ _).symm
          rw [hp, chordDeletion_subElem_univ _ fun a => ?_, deletionSum_append hu hv]
          rcases a with a | a
          · rw [(count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2]
            exact hu a
          · rw [(count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1]
            exact hv a

/-- The empty circle has no chord to delete. -/
theorem chordDeletion_one : chordDeletion (1 : CircleChordSum R) = 0 := by
  have h := chordDeletion_mul (R := R) 1 1
  rw [one_mul, mul_one, one_mul] at h
  exact left_eq_add.1 h

/-- The one chord of `Θ` deleted leaves the empty circle. -/
theorem chordDeletion_theta :
    chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
      (FramedChordSpace.ofDiagram R ChordDiagram.theta)) = 1 := by
  rw [ChordDiagram.theta, chordDeletion_diagram, deletionSum, Fin.sum_univ_one, subElem,
    ChordDiagram.lof_classOf_congr (show ((Finset.univ : Finset (Fin 1)).erase 0).card = 0 by
      decide)]
  show _ = DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 0 FramedChordSpace.circleOne
  refine congrArg _ ?_
  rw [FramedChordSpace.circleOne, FramedChordSpace.one, FramedChordSpace.closeUpEquiv_ofDiagram,
    ChordDiagram.empty, ChordDiagram.closeUp_mk, ← ChordWord.classOf_word_fin]
  have : IsEmpty {a // a ∈ (Finset.univ : Finset (Fin 1)).erase 0} :=
    Subtype.isEmpty_of_false fun a h => (Finset.mem_erase.1 h).1 (Subsingleton.elim a 0)
  refine ChordWord.classOf_congr (Equiv.equivOfIsEmpty _ _) fun c => ?_
  rcases c with c | c
  · exact .of_eq (Subsingleton.elim _ _)
  · exact c.elim0

/-- The derivation on powers of `-Θ`. -/
theorem chordDeletion_neg_theta_pow (k : ℕ) :
    chordDeletion ((-DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (FramedChordSpace.ofDiagram R ChordDiagram.theta)) ^ (k + 1)) =
      -((k + 1 : ℕ) • (-DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (FramedChordSpace.ofDiagram R ChordDiagram.theta)) ^ k) := by
  induction k with
  | zero => simp [chordDeletion_theta]
  | succ k ih =>
    rw [pow_succ', chordDeletion_mul, map_neg, chordDeletion_theta, ih, succ_nsmul _ (k + 1),
      pow_succ' _ k]
    simp only [nsmul_eq_mul]
    ring

/-- The deframed diagrams are killed. -/
theorem chordDeletion_deframe (x : ChordSpace R Skeleton.circle n) :
    chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
      (ChordSpace.deframe x)) = 0 := by
  suffices h : chordDeletion ∘ₗ DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n ∘ₗ
      ChordSpace.deframe = 0 from LinearMap.congr_fun h x
  refine ChordSpace.linearMap_ext fun D => ?_
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    ChordSpace.deframe_ofDiagram_eq, deframeSum, Fintype.card_fin, map_sum]
  set l := w.word (.inl 0)
  set t := DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
    (FramedChordSpace.ofDiagram R ChordDiagram.theta)
  have hl : ∀ a, l.count a = 2 := fun a => by simpa [l] using w.count_eq_two a
  have hd : ∀ J : Finset (Fin n), chordDeletion (subElem R l J) =
      ∑ a ∈ J, subElem R l (J.erase a) := fun J => by
    rw [← deletionSum_subList, ← chordDeletion_subElem_univ (subList J l) fun a => by
        rw [count_subList]; exact hl a, subElem_subList, Finset.univ_eq_attach,
      Finset.attach_map_val]
  have hp : ∀ J : Finset (Fin n), chordDeletion ((-t) ^ (n - J.card)) =
      -∑ _a ∈ Jᶜ, (-t) ^ (n - (J.card + 1)) := fun J => by
    rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin]
    rcases hk : n - J.card with _ | k
    · rw [pow_zero, chordDeletion_one, zero_smul, neg_zero]
    · rw [show n - (J.card + 1) = k by omega, chordDeletion_neg_theta_pow]
  simp only [← subElem.eq_def, chordDeletion_mul, hd, hp, neg_mul, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [neg_add_eq_zero, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨J, a⟩ h <;> simp at h <;>
    simp [h]

/-- Enough deletions kill a homogeneous element. -/
theorem chordDeletion_iterate_lof (n : ℕ) :
    ∀ a : FramedChordSpace R Skeleton.circle n,
      chordDeletion^[n + 1] (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n a) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    induction a using FramedChordSpace.induction_on with
    | zero => simp
    | add a a' ha ha' => simp_all [← Module.End.pow_apply]
    | smul r a ha => simp_all [← Module.End.pow_apply]
    | diagram D =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      rw [Function.iterate_succ_apply, chordDeletion_diagram, deletionSum, ← Module.End.pow_apply,
        map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Module.End.pow_apply, subElem]
      have hc : ((Finset.univ : Finset (Fin n)).erase b).card + 1 = n := by
        rw [Finset.card_erase_add_one (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      have h := ih ((Finset.univ : Finset (Fin n)).erase b).card (by omega)
        (ChordWord.classOf R _ fun _ : Skeleton.circle.Component =>
          subList (Finset.univ.erase b) (w.word (.inl 0)))
      simpa only [hc] using h

/-- Enough deletions kill any element. -/
theorem exists_chordDeletion_iterate_eq_zero (y : CircleChordSum R) :
    ∃ k, chordDeletion^[k] y = 0 := by
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, rfl⟩
  | of n a => exact ⟨n + 1, chordDeletion_iterate_lof n a⟩
  | add a b ha hb =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨m + k, ?_⟩
    rw [← Module.End.pow_apply] at hk hm ⊢
    have ha' : (chordDeletion ^ (m + k)) a = 0 := by
      rw [pow_add, Module.End.mul_apply, hk, map_zero]
    have hb' : (chordDeletion ^ (m + k)) b = 0 := by
      rw [Nat.add_comm, pow_add, Module.End.mul_apply, hm, map_zero]
    rw [map_add, ha', hb', add_zero]

/-- Over the rationals a product with `Θ` that is killed is zero. -/
theorem eq_zero_of_chordDeletion_theta_mul [Algebra ℚ R]
    {y : CircleChordSum R} (k : ℕ) (hk : chordDeletion^[k] y = 0)
    (h : chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
      (FramedChordSpace.ofDiagram R ChordDiagram.theta) * y) = 0) : y = 0 := by
  set t := DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
    (FramedChordSpace.ofDiagram R ChordDiagram.theta)
  have key : ∀ m : ℕ, (m + 1) • chordDeletion^[m] y + t * chordDeletion^[m + 1] y = 0 := by
    intro m
    induction m with
    | zero =>
      rw [chordDeletion_mul, chordDeletion_theta, one_mul] at h
      simpa using h
    | succ m ih =>
      have h' := congrArg (chordDeletion (R := R)) ih
      rw [map_add, map_nsmul, chordDeletion_mul, chordDeletion_theta, one_mul, map_zero,
        ← Function.iterate_succ_apply' chordDeletion m y,
        ← Function.iterate_succ_apply' chordDeletion (m + 1) y] at h'
      rw [succ_nsmul, add_assoc]
      exact h'
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    refine ih ?_
    have := key k
    rw [hk, mul_zero, add_zero] at this
    have hu : IsUnit ((k + 1 : ℕ) : R) := by
      rw [← map_natCast (algebraMap ℚ R)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 k.succ_ne_zero)).map _
    rw [← Nat.cast_smul_eq_nsmul R] at this
    exact hu.smul_eq_zero.1 this

end CircleChordSum

end Canon.FiniteType
