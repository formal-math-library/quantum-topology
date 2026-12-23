import Canon.Other.Proofs.FiniteType.ChordOperations
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.Basic

/-!
# Substituting strands

A substitution `σ : Fin m' → List (Fin m)` makes the new strand `j` out of parallel copies of the
old strands listed by `σ j`, joined from the bottom in the order of the list; every end of an old
strand picks one of its copies. Substitutions compose, and pulling back along a map of strands and
adding bare strands are special cases.
-/

noncomputable section

namespace Canon.FiniteType

section LiftEnds

variable {ι ι' ι'' α : Type*} [DecidableEq ι] [DecidableEq ι'] [DecidableEq ι''] [Fintype ι']
  [Fintype ι'']

/-- Only the order of the ends with each tag matters for the lifts. -/
theorem liftEnds_congr_tags (f : ι' → ι) {L L' : List (ι × α)}
    (h : ∀ s, L.filter (fun p => p.1 = s) = L'.filter fun p => p.1 = s) :
    liftEnds f L = liftEnds f L' := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons q L' => simpa using h q.1
  | cons p L ih =>
    have hp := h p.1
    rw [List.filter_cons_of_pos (by simp)] at hp
    obtain ⟨A, B, rfl, hA, -, hB⟩ := List.filter_eq_cons_iff.1 hp.symm
    have hA' : ∀ q ∈ A, q.1 ≠ p.1 := fun q hq => by simpa using hA q hq
    have e : liftEnds f (A ++ p :: B) = liftEnds f (p :: (A ++ B)) := by
      rw [show A ++ p :: B = (A ++ [p]) ++ B by simp, liftEnds_append,
        liftEnds_append_comm (L := A) (L' := [p]) (fun s hs => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
          simpa using hA' q hq),
        ← liftEnds_append, List.singleton_append, List.cons_append]
    obtain ⟨s, a⟩ := p
    rw [e]
    simp only [liftEnds]
    rw [ih (L' := A ++ B) fun t => ?_]
    have := h t
    by_cases ht : s = t
    · subst ht
      have hA0 : A.filter (fun q => q.1 = s) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using hA' q hq
      simpa [List.filter_append, hA0] using this
    · simpa [List.filter_append, ht] using this

/-- The ends with one tag among ends listed strand by strand. -/
theorem filter_flatMap_tag {S : List ι} (hS : S.Nodup) {s : ι} (hs : s ∈ S) (v : ι → List α) :
    (S.flatMap fun t => (v t).map fun a => (t, a)).filter (fun p => p.1 = s) =
      (v s).map fun a => (s, a) := by
  have hne : ∀ t, t ≠ s → ((v t).map fun a => (t, a)).filter (fun p => p.1 = s) = [] :=
    fun t ht => List.filter_eq_nil_iff.2 fun q hq => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      simpa using ht
  induction S with
  | nil => simp at hs
  | cons t S ih =>
    obtain ⟨ht, hS⟩ := List.nodup_cons.1 hS
    rw [List.flatMap_cons, List.filter_append]
    rcases List.mem_cons.1 hs with rfl | hs'
    · rw [show (S.flatMap fun t => (v t).map fun a => (t, a)).filter (fun p => p.1 = s) = [] from
        List.filter_eq_nil_iff.2 fun q hq => by
          obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
          simpa using fun h : r = s => ht (h ▸ hr), List.append_nil,
        List.filter_eq_self.2 fun q hq => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
          simp]
    · rw [hne t (fun h => ht (h ▸ hs')), List.nil_append, ih hS hs']

/-- Lifts of lifts are the lifts along the composite. -/
theorem liftEnds_comp (f : ι' → ι) (g : ι'' → ι') {S : List ι'} (hS : S.Nodup)
    (hmem : ∀ s, s ∈ S) (L : List (ι × α)) :
    ((liftEnds f L).bind fun v => liftEnds g (S.flatMap fun t => (v t).map fun a => (t, a))) =
      liftEnds (f ∘ g) L := by
  induction L with
  | nil =>
    have : (S.flatMap fun _ : ι' => ([] : List (ι' × α))) = [] :=
      List.flatMap_eq_nil_iff.2 fun _ _ => rfl
    simp [liftEnds, this]
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    have step : ∀ (w : ι' → List α) (j : ι'),
        liftEnds g (S.flatMap fun t => (Function.update w j (a :: w j) t).map fun b => (t, b)) =
          (liftEnds g (S.flatMap fun t => (w t).map fun b => (t, b))).bind fun u =>
            (Finset.univ.filter fun k => g k = j).val.map fun k =>
              Function.update u k (a :: u k) := by
      intro w j
      rw [liftEnds_congr_tags g
        (L' := (j, a) :: S.flatMap fun t => (w t).map fun b => (t, b)) fun t => ?_]
      · rfl
      rw [filter_flatMap_tag hS (hmem t)]
      by_cases ht : j = t
      · subst ht
        rw [List.filter_cons_of_pos (by simp), filter_flatMap_tag hS (hmem j)]
        simp
      · rw [List.filter_cons_of_neg (by simpa using ht), filter_flatMap_tag hS (hmem t)]
        simp [Function.update_of_ne (Ne.symm ht)]
    simp only [liftEnds]
    rw [← ih, Multiset.bind_assoc, Multiset.bind_assoc]
    refine Multiset.bind_congr fun w _ => ?_
    rw [Multiset.bind_map]
    simp only [step]
    rw [Multiset.bind_bind]
    refine Multiset.bind_congr fun u _ => ?_
    rw [← Multiset.map_bind]
    refine congrArg _ ?_
    refine (Multiset.Nodup.ext ?_ (Finset.nodup _)).2 fun k => by simp
    exact Multiset.nodup_bind.2 ⟨fun j _ => Finset.nodup _, (Finset.nodup _).pairwise
      fun i _ j _ hij => Multiset.disjoint_left.2 fun {k} hk hk' => hij (by simp_all)⟩

/-- Renaming the new tags. -/
theorem liftEnds_comp_equiv (f : ι' → ι) (e : ι'' ≃ ι') (L : List (ι × α)) :
    liftEnds (fun k => f (e k)) L = (liftEnds f L).map fun v k => v (e k) := by
  induction L with
  | nil => simp [liftEnds]
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    have hfib : (Finset.univ.filter fun j => f j = s) =
        (Finset.univ.filter fun k => f (e k) = s).map e.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
        e.apply_symm_apply]
    simp only [liftEnds, ih, Multiset.bind_map, Multiset.map_bind, hfib, Finset.map_val,
      Multiset.map_map]
    refine Multiset.bind_congr fun w _ => Multiset.map_congr rfl fun k _ => funext fun i => ?_
    by_cases hi : i = k <;> simp [Function.update, hi]

/-- Along an injection there is one lift, if every end has its tag in the image, and none
otherwise. -/
theorem liftEnds_injective {f : ι' → ι} (hf : Function.Injective f) (L : List (ι × α)) :
    liftEnds f L = if ∀ p ∈ L, ∃ j, f j = p.1
      then {fun j => (L.filter fun p => p.1 = f j).map Prod.snd} else 0 := by
  induction L with
  | nil => simp [liftEnds]
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    simp only [liftEnds, ih]
    by_cases hs : ∃ j, f j = s
    · obtain ⟨j₀, rfl⟩ := hs
      by_cases hL : ∀ p ∈ L, ∃ j, f j = p.1
      · have hfib : (Finset.univ.filter fun j => f j = f j₀) = {j₀} := by
          ext j
          simp [hf.eq_iff]
        rw [if_pos hL, if_pos (by simpa using hL), Multiset.singleton_bind, hfib]
        simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_inj]
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hf.ne (Ne.symm hj), hj]
      · rw [if_neg hL, if_neg (fun h => hL fun p hp => h p (List.mem_cons_of_mem _ hp)),
          Multiset.zero_bind]
    · rw [if_neg (show ¬∀ p ∈ (s, a) :: L, ∃ j, f j = p.1 from fun h =>
          hs (h _ List.mem_cons_self)),
        show (Finset.univ.filter fun j => f j = s) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ h => hs ⟨j, h⟩]
      simp

variable {P Q κ : Type*} [DecidableEq P] [DecidableEq Q] [Fintype P] [Fintype Q] [DecidableEq κ]

/-- The pairs over one value of `h` at `p`, as a list of at most one. -/
def fibrePairs (g : Q → κ) (h : P → κ) (q : Q) (p : P) : List {x : Q × P // g x.1 = h x.2} :=
  if e : g q = h p then [⟨(q, p), e⟩] else []

omit [DecidableEq P] [DecidableEq Q] [Fintype P] [Fintype Q] in
theorem mem_fibrePairs {g : Q → κ} {h : P → κ} {q : Q} {p : P}
    {z : {x : Q × P // g x.1 = h x.2}} : z ∈ fibrePairs g h q p ↔ z.1 = (q, p) := by
  unfold fibrePairs
  split_ifs with e
  · simp [Subtype.ext_iff]
  · simp only [List.not_mem_nil, false_iff]
    exact fun hz => e (by simpa [hz] using z.2)

/-- Lifting ends whose tags are blocks of finer tags. -/
theorem liftEnds_blocks (g : Q → κ) (h : P → κ) (v : P → List α) {S : List P} (hS : S.Nodup) :
    liftEnds g (S.flatMap fun p => (v p).map fun a => (h p, a)) =
      (liftEnds (fun z : {x : Q × P // g x.1 = h x.2} => z.1.2)
        (S.flatMap fun p => (v p).map fun a => (p, a))).map
          fun u q => (S.flatMap (fibrePairs g h q)).flatMap u := by
  have block : ∀ (p : P) (l : List α),
      liftEnds g (l.map fun a => (h p, a)) =
        (liftEnds (fun z : {x : Q × P // g x.1 = h x.2} => z.1.2) (l.map fun a => (p, a))).map
          fun u q => (fibrePairs g h q p).flatMap u := by
    intro p l
    induction l with
    | nil =>
      simp only [List.map_nil, liftEnds, Multiset.map_singleton, Multiset.singleton_inj]
      exact funext fun q => (List.flatMap_eq_nil_iff.2 fun _ _ => rfl).symm
    | cons a l ih =>
      have hfib : (Finset.univ.filter fun z : {x : Q × P // g x.1 = h x.2} => z.1.2 = p).val.map
          (fun z => z.1.1) = (Finset.univ.filter fun q => g q = h p).val := by
        refine (Multiset.Nodup.ext ((Finset.nodup _).map_on ?_) (Finset.nodup _)).2 fun q => ?_
        · intro z hz z' hz' e
          simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
          exact Subtype.ext (Prod.ext e (hz.trans hz'.symm))
        · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨z, hz, hq⟩ => by rw [← hq, ← hz]; exact z.2,
            fun e => ⟨⟨(q, p), e⟩, rfl, rfl⟩⟩
      simp only [List.map_cons, liftEnds, ih, Multiset.bind_map, Multiset.map_bind,
        Multiset.map_map]
      refine Multiset.bind_congr fun u _ => ?_
      rw [← hfib, Multiset.map_map]
      refine Multiset.map_congr rfl fun z hz => funext fun q => ?_
      simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Function.comp_apply]
      by_cases hq : q = z.1.1
      · subst hq
        have : fibrePairs g h z.1.1 p = [z] := by
          rw [fibrePairs, dif_pos (hz ▸ z.2)]
          exact congrArg (fun y => [y]) (Subtype.ext (Prod.ext rfl hz.symm))
        simp [this]
      · rw [Function.update_of_ne hq]
        refine List.flatMap_congr fun y hy => ?_
        rw [Function.update_of_ne]
        rintro rfl
        exact hq (congrArg Prod.fst (mem_fibrePairs.1 hy)).symm
  induction S with
  | nil => simp [liftEnds]
  | cons p S ih =>
    obtain ⟨hp, hS⟩ := List.nodup_cons.1 hS
    simp only [List.flatMap_cons, liftEnds_append, ih hS, block, Multiset.bind_map,
      Multiset.map_bind, Multiset.map_map]
    refine Multiset.bind_congr fun y hy => Multiset.map_congr rfl fun x hx => funext fun q => ?_
    simp only [Function.comp_apply, List.flatMap_append]
    have hx0 : ∀ z : {x : Q × P // g x.1 = h x.2}, z.1.2 ≠ p → x z = [] := fun z hz =>
      eq_nil_of_mem_liftEnds hx fun hm => hz (by
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
        exact hm.choose_spec.2.symm)
    have hy0 : ∀ z : {x : Q × P // g x.1 = h x.2}, z.1.2 ∉ S → y z = [] := fun z hz =>
      eq_nil_of_mem_liftEnds hy fun hm => hz (by
        simp only [List.mem_map, List.mem_flatMap] at hm
        obtain ⟨_, ⟨t, ht, a, -, rfl⟩, e⟩ := hm
        exact e ▸ ht)
    congr 1
    · refine List.flatMap_congr fun z hz => ?_
      rw [hy0 z (by rw [mem_fibrePairs.1 hz]; exact hp), List.append_nil]
    · refine List.flatMap_congr fun z hz => ?_
      obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.1 hz
      rw [hx0 z (by rw [mem_fibrePairs.1 hzt]; exact fun e => hp (e ▸ ht)), List.nil_append]

end LiftEnds

variable {α : Type*} [DecidableEq α] {m m' m'' n : ℕ}

/-- A copy of an old strand in a substitution: its new strand and its place there. -/
abbrev Slot (σ : Fin m' → List (Fin m)) : Type := Σ j, Fin (σ j).length

/-- The old strand of which a slot is a copy. -/
def slotStrand (σ : Fin m' → List (Fin m)) (p : Slot σ) : Fin m := (σ p.1).get p.2

/-- The slots on one new strand, from the bottom. -/
def slotsOn (σ : Fin m' → List (Fin m)) (j : Fin m') : List (Slot σ) :=
  (List.finRange (σ j).length).map fun i => ⟨j, i⟩

/-- The new words from tagged ends: each end picks a copy and the copies are joined. -/
def substEnds (σ : Fin m' → List (Fin m)) (L : List (Fin m × α)) :
    Multiset (Fin m' → List α) :=
  (liftEnds (slotStrand σ) L).map fun v j => (slotsOn σ j).flatMap v

omit [DecidableEq α] in
theorem map_slotsOn (σ : Fin m' → List (Fin m)) (j : Fin m') :
    (slotsOn σ j).map (slotStrand σ) = σ j := by
  rw [slotsOn, List.map_map]
  exact (List.ofFn_eq_map ..).symm.trans (List.ofFn_get (σ j))

omit [DecidableEq α] in
theorem mem_slotsOn {σ : Fin m' → List (Fin m)} {j : Fin m'} {p : Slot σ} :
    p ∈ slotsOn σ j ↔ p.1 = j := by
  simp only [slotsOn, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ rfl, fun h => by subst h; exact ⟨p.2, rfl⟩⟩

omit [DecidableEq α] in
theorem nodup_slotsOn (σ : Fin m' → List (Fin m)) (j : Fin m') : (slotsOn σ j).Nodup :=
  (List.nodup_finRange _).map fun _ _ h => by simpa using h

omit [DecidableEq α] in
/-- The substitution can be computed from any labelling of the copies. -/
theorem substEnds_eq {P : Type*} [DecidableEq P] [Fintype P] (σ : Fin m' → List (Fin m))
    (f : P → Fin m) (S : Fin m' → List P) (hmap : ∀ j, (S j).map f = σ j)
    (hnodup : ∀ j, (S j).Nodup) (hdisj : ∀ i j p, p ∈ S i → p ∈ S j → i = j)
    (hall : ∀ p, ∃ j, p ∈ S j) (L : List (Fin m × α)) :
    substEnds σ L = (liftEnds f L).map fun v j => (S j).flatMap v := by
  have hlen : ∀ j, (σ j).length = (S j).length := fun j => by rw [← hmap j, List.length_map]
  have hbij : Function.Bijective fun x : Slot σ => (S x.1).get (x.2.cast (hlen x.1)) := by
    refine ⟨fun x y h => ?_, fun p => ?_⟩
    · obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      simp only at h
      obtain rfl : i = j := hdisj i j _ (List.get_mem _ _) (by rw [h]; exact List.get_mem _ _)
      exact congrArg (Sigma.mk i) (Fin.cast_injective _ ((hnodup i).injective_get h))
    · obtain ⟨j, hj⟩ := hall p
      obtain ⟨b, rfl⟩ := List.get_of_mem hj
      exact ⟨⟨j, b.cast (hlen j).symm⟩, rfl⟩
  let e : Slot σ ≃ P := Equiv.ofBijective _ hbij
  have hf : slotStrand σ = fun x => f (e x) := funext fun x => by
    simp [e, slotStrand, List.getElem_of_eq (hmap x.1).symm]
  have hS : ∀ j, (slotsOn σ j).map e = S j := fun j => by
    refine List.ext_getElem (by simp [slotsOn, hlen]) fun i h1 h2 => ?_
    simp [slotsOn, e]
  rw [substEnds, hf, liftEnds_comp_equiv, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => funext fun j => ?_
  rw [← hS j, List.flatMap_map]
  rfl

theorem count_substEnds {σ : Fin m' → List (Fin m)} {L : List (Fin m × α)}
    {v : Fin m' → List α} (hv : v ∈ substEnds σ L) (b : α) :
    ∑ j, (v j).count b = (L.map Prod.snd).count b := by
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hv
  rw [← count_liftEnds hw b, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [slotsOn, List.count_flatMap, List.map_map, Fin.sum_univ_def]
  rfl

omit [DecidableEq α] in
theorem substEnds_map {β : Type*} (e : α → β) (σ : Fin m' → List (Fin m))
    (L : List (Fin m × α)) :
    substEnds σ (L.map fun p => (p.1, e p.2)) = (substEnds σ L).map fun v j => (v j).map e := by
  simp only [substEnds, liftEnds_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ => funext fun j => by simp [List.map_flatMap]

omit [DecidableEq α] in
/-- Substitutions compose. -/
theorem substEnds_comp (σ : Fin m' → List (Fin m)) (τ : Fin m'' → List (Fin m'))
    (L : List (Fin m × α)) :
    ((substEnds σ L).bind fun v =>
        substEnds τ ((List.finRange m').flatMap fun j => (v j).map fun a => (j, a))) =
      substEnds (fun k => (τ k).flatMap σ) L := by
  classical
  let R : List (Slot σ) := (List.finRange m').flatMap (slotsOn σ)
  have hR : R.Nodup := List.nodup_flatMap.2 ⟨fun j _ => nodup_slotsOn σ j,
    (List.nodup_finRange m').imp fun hij x hx hy =>
      hij ((mem_slotsOn.1 hx).symm.trans (mem_slotsOn.1 hy))⟩
  have hmem : ∀ p, p ∈ R := fun p =>
    List.mem_flatMap.2 ⟨p.1, List.mem_finRange _, mem_slotsOn.2 rfl⟩
  let π : {x : Slot τ × Slot σ // slotStrand τ x.1 = x.2.1} → Slot σ := fun z => z.1.2
  let C : Slot τ → List {x : Slot τ × Slot σ // slotStrand τ x.1 = x.2.1} := fun q =>
    R.flatMap (fibrePairs (slotStrand τ) Sigma.fst q)
  have hC : ∀ q, (C q).map π = slotsOn σ (slotStrand τ q) := by
    intro q
    simp only [C, R, List.map_flatMap, List.flatMap_assoc]
    have key : ∀ j, ((slotsOn σ j).flatMap fun p =>
        (fibrePairs (slotStrand τ) Sigma.fst q p).map π) =
        if j = slotStrand τ q then slotsOn σ j else [] := by
      intro j
      split_ifs with hj
      · conv_rhs => rw [← List.flatMap_singleton' (slotsOn σ j)]
        refine List.flatMap_congr fun p hp => ?_
        rw [fibrePairs, dif_pos (hj.symm.trans (mem_slotsOn.1 hp).symm)]
        rfl
      · rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [fibrePairs, dif_neg fun e => hj ((mem_slotsOn.1 hp).symm.trans e.symm), List.map_nil]
    simp only [key]
    generalize slotStrand τ q = s
    have : ∀ S : List (Fin m'), S.Nodup → (S.flatMap fun j => if j = s then slotsOn σ j else []) =
        if s ∈ S then slotsOn σ s else [] := by
      intro S hS
      induction S with
      | nil => simp
      | cons j S ih =>
        obtain ⟨hj, hS⟩ := List.nodup_cons.1 hS
        rw [List.flatMap_cons, ih hS]
        by_cases hjs : j = s
        · subst hjs; simp [hj]
        · simp [hjs, Ne.symm hjs]
    rw [this _ (List.nodup_finRange m'), if_pos (List.mem_finRange s)]
  have hCmem : ∀ q z, z ∈ C q ↔ z.1.1 = q := fun q z => by
    simp only [C, List.mem_flatMap, mem_fibrePairs]
    exact ⟨fun ⟨p, _, e⟩ => congrArg Prod.fst e, fun e => ⟨z.1.2, hmem _, Prod.ext e rfl⟩⟩
  have hCnodup : ∀ q, (C q).Nodup := fun q =>
    List.Nodup.of_map π ((hC q).symm ▸ nodup_slotsOn σ _)
  rw [substEnds_eq (fun k => (τ k).flatMap σ) (fun z => slotStrand σ (π z))
    (fun k => (slotsOn τ k).flatMap C) ?_ ?_ ?_ ?_,
    show (fun z => slotStrand σ (π z)) = slotStrand σ ∘ π from rfl,
    ← liftEnds_comp (slotStrand σ) π hR hmem L,
    substEnds, Multiset.bind_map, Multiset.map_bind]
  · refine Multiset.bind_congr fun v _ => ?_
    rw [substEnds, show ((List.finRange m').flatMap fun j =>
        ((slotsOn σ j).flatMap v).map fun a => (j, a)) =
      R.flatMap fun p => (v p).map fun a => (p.1, a) by
        simp only [R, List.flatMap_assoc, List.map_flatMap]
        exact List.flatMap_congr fun j _ => List.flatMap_congr fun p hp => by
          rw [mem_slotsOn.1 hp],
      liftEnds_blocks (slotStrand τ) Sigma.fst v hR, Multiset.map_map]
    exact Multiset.map_congr rfl fun u _ => funext fun k => (List.flatMap_assoc ..).symm
  · intro k
    conv_rhs => rw [← map_slotsOn τ k]
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun q _ => ?_
    rw [← map_slotsOn σ (slotStrand τ q), ← hC q, List.map_map]
    rfl
  · exact fun k => List.nodup_flatMap.2 ⟨fun q _ => hCnodup q,
      (nodup_slotsOn τ k).imp fun hij x hx hy =>
        hij (((hCmem _ x).1 hx).symm.trans ((hCmem _ x).1 hy))⟩
  · intro i j z hi hj
    obtain ⟨p, hp, hzp⟩ := List.mem_flatMap.1 hi
    obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hj
    obtain rfl : p = q := ((hCmem _ z).1 hzp).symm.trans ((hCmem _ z).1 hzq)
    exact (mem_slotsOn.1 hp).symm.trans (mem_slotsOn.1 hq)
  · exact fun z => ⟨z.1.1.1, List.mem_flatMap.2 ⟨z.1.1, mem_slotsOn.2 rfl, (hCmem _ z).2 rfl⟩⟩

variable {R : Type*} [CommRing R] [Fintype α]

namespace ChordWord

/-- The new words of a word under a substitution. -/
def substLifts (σ : Fin m' → List (Fin m)) (w : (Skeleton.strands m).Component → List α) :
    Multiset ((Skeleton.strands m').Component → List α) :=
  (substEnds σ (ends w)).map fun v => Sum.elim (fun c => c.elim0) v

omit [Fintype α] in
theorem count_substLifts {σ : Fin m' → List (Fin m)}
    {w : (Skeleton.strands m).Component → List α}
    {v : (Skeleton.strands m').Component → List α} (hv : v ∈ substLifts σ w) (a : α) :
    ∑ c, (v c).count a = ∑ c, (w c).count a := by
  obtain ⟨v, hv', rfl⟩ := Multiset.mem_map.1 hv
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr,
    count_substEnds hv' a, ends]
  rw [List.map_flatMap, List.count_flatMap]
  simp [Function.comp_def, Fin.sum_univ_def, List.map_map]

omit [Fintype α] [DecidableEq α] in
theorem substLifts_map {β : Type*} (σ : Fin m' → List (Fin m)) (e : α → β)
    (w : (Skeleton.strands m).Component → List α) :
    substLifts σ (fun c => (w c).map e) = (substLifts σ w).map fun v c => (v c).map e := by
  have : ends (fun c => (w c).map e) = (ends w).map fun p => (p.1, e p.2) := by
    simp [ends, List.map_flatMap, List.map_map, Function.comp_def]
  rw [substLifts, substLifts, this, substEnds_map, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => funext fun c => ?_
  rcases c with c | c
  · exact c.elim0
  · rfl

end ChordWord

namespace FramedChordSpace

open ChordWord

variable (R) in
/-- The sum of the classes of the substituted words of a diagram. -/
def substSum (σ : Fin m' → List (Fin m)) (D : ChordDiagram (Skeleton.strands m) n) :
    FramedChordSpace R (Skeleton.strands m') n :=
  Quotient.liftOn D (fun w => ((substLifts σ w.word).map (classOf R n)).sum)
    fun w w' ⟨e, h⟩ => by
      rw [← show (fun c => (w.word c).map e) = w'.word from funext fun c => by
        rcases c with c | c
        · exact c.elim0
        · simpa [Skeleton.SameOrder] using h (.inr c), substLifts_map, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun v _ => classOf_congr e fun c => .refl _)

theorem satisfiesFourTerm_substSum (σ : Fin m' → List (Fin m)) :
    SatisfiesFourTerm fun D : ChordDiagram (Skeleton.strands m) n => substSum R σ D := fun T => by
  refine (T.sum_fixedEnds (substSum R σ)
    (fun v => ((substLifts σ v).map (classOf R n)).sum) fun w => rfl).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, substLifts, substEnds,
    Multiset.map_map, Function.comp_def]
  let word : (Slot σ → List (Fin n)) → (Skeleton.strands m').Component → List (Fin n) := fun v =>
    Sum.elim (fun c => c.elim0) fun j => (slotsOn σ j).flatMap v
  refine Eq.trans ?_ (Multiset.sum_eq_zero
    (s := (liftEnds (slotStrand σ) (ends T.word)).map fun v =>
      ∑ p, travel T.fixedChord T.movingChord (v p) fun r =>
        classOf R n (word (Function.update v p r))) fun x hx => ?_)
  · refine Eq.trans ?_ (travelEnds_liftEnds (f := slotStrand σ) T.fixedChord T.movingChord
      (ends T.word) fun v => classOf R n (word v))
    rw [ends, travelEnds_flatMap (List.nodup_finRange m), Fin.sum_univ_def]
    refine congrArg List.sum (List.map_congr_left fun s _ => congrArg _ (funext fun r => ?_))
    refine congrArg (fun L => Multiset.sum (Multiset.map _ (liftEnds (slotStrand σ) L))) ?_
    refine List.flatMap_congr fun t _ => ?_
    by_cases hts : t = s <;> simp [hts]
  · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hx
    refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R) (word v) T.fixedChord T.movingChord
      T.fixedChord_ne_movingChord (Fintype.card_fin n) fun b => by
        rw [count_substLifts (σ := σ) (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hv)) b,
          T.count_eq])
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, word, Sum.elim_inr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [travel_flatMap (nodup_slotsOn σ j), slotsOn, List.map_map, Fin.sum_univ_def]
    refine congrArg List.sum (List.map_congr_left fun i _ => congrArg _ (funext fun r =>
      congrArg _ (funext fun c => ?_)))
    rcases c with c | c
    · exact c.elim0
    by_cases hc : c = j
    · subst hc; simp [slotsOn]
    · rw [Function.update_of_ne (fun h => hc (Sum.inr_injective h))]
      simp only [Sum.elim_inr]
      refine List.flatMap_congr fun p hp => ?_
      exact Function.update_of_ne (fun h => hc (by rw [← mem_slotsOn.1 hp, h])) _ _

/-- Substitution of strands: the new strand `j` is made of parallel copies of the old strands
listed by `σ j`, joined from the bottom in that order, and one sums over all ways in which the
chord ends pick copies. -/
def substStrands (σ : Fin m' → List (Fin m)) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.strands m') n :=
  lift (fun D => substSum R σ D) (satisfiesFourTerm_substSum σ)

theorem substStrands_ofDiagram (σ : Fin m' → List (Fin m))
    (w : ChordWord (Skeleton.strands m) (Fin n)) :
    substStrands σ (ofDiagram R (.mk w)) = ((substLifts σ w.word).map (classOf R n)).sum :=
  lift_ofDiagram _ _ _

theorem substStrands_classOf (σ : Fin m' → List (Fin m))
    {v : (Skeleton.strands m).Component → List (Fin n)} (hv : ∀ a, ∑ c, (v c).count a = 2) :
    substStrands σ (classOf R n v) = ((substLifts σ v).map (classOf R n)).sum := by
  rw [classOf_word_fin ⟨v, hv⟩, substStrands_ofDiagram]

/-- Substitutions compose. -/
theorem substStrands_comp (σ : Fin m' → List (Fin m)) (τ : Fin m'' → List (Fin m'))
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    substStrands τ (substStrands σ x) = substStrands (fun k => (τ k).flatMap σ) x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [substStrands_ofDiagram, map_multiset_sum, Multiset.map_map, substStrands_ofDiagram,
      Function.comp_def,
      Multiset.map_congr rfl fun v hv => substStrands_classOf (R := R) τ fun a =>
        (count_substLifts hv a).trans (w.count_eq_two a),
      ← Multiset.sum_bind, ← Multiset.map_bind]
    refine congrArg (fun S => (Multiset.map (classOf R n) S).sum) ?_
    simp only [substLifts, Multiset.bind_map, ← Multiset.map_bind, ends, Sum.elim_inr,
      substEnds_comp]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- Pulling back is a substitution. -/
theorem pullStrands_eq_subst (f : Fin m' → Fin m)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    pullStrands f x = substStrands (fun j => [f j]) x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [pullStrands_ofDiagram, ChordDiagram.pullSum_mk, substStrands_ofDiagram, substLifts,
      substEnds_eq (fun j => [f j]) f (fun j => [j]) (fun j => rfl)
        (fun j => List.nodup_singleton j)
        (fun i j p hi hj => (List.mem_singleton.1 hi).symm.trans (List.mem_singleton.1 hj))
        (fun p => ⟨p, List.mem_singleton_self p⟩), Multiset.map_map, lifts]
    simp [Multiset.map_map]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- Replacing every strand by itself changes nothing. -/
@[simp] theorem substStrands_id (x : FramedChordSpace R (Skeleton.strands m) n) :
    substStrands (fun j => [j]) x = x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [substStrands_ofDiagram, substLifts,
      substEnds_eq (fun j : Fin m => [j]) id (fun j => [j]) (fun j => rfl)
        (fun j => List.nodup_singleton j)
        (fun i j p hi hj => (List.mem_singleton.1 hi).symm.trans (List.mem_singleton.1 hj))
        (fun p => ⟨p, List.mem_singleton_self p⟩),
      liftEnds_injective Function.injective_id, if_pos fun p _ => ⟨p.1, rfl⟩]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rw [← classOf_word_fin]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    simp only [Sum.elim_inr, List.flatMap_singleton, id, ends,
      filter_flatMap_tag (List.nodup_finRange m) (List.mem_finRange c), List.map_map]
    exact List.map_id' _
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- Adding bare strands is a substitution. -/
theorem extendStrands_eq_subst (ι : Fin m ↪ Fin m') (σ : Fin m' → List (Fin m))
    (h : ∀ s, σ (ι s) = [s]) (h' : ∀ j, (∀ s, ι s ≠ j) → σ j = [])
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    extendStrands ι x = substStrands σ x := by
  have hmem : ∀ {j p}, p ∈ σ j → ι p = j := fun {j p} hp => by
    by_cases hj : ∃ s, ι s = j
    · obtain ⟨s, rfl⟩ := hj
      rw [h, List.mem_singleton] at hp
      rw [hp]
    · rw [h' j (not_exists.1 hj)] at hp
      exact absurd hp List.not_mem_nil
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    have hnd : ∀ j, (σ j).Nodup := fun j => by
      by_cases hj : ∃ s, ι s = j
      · obtain ⟨s, rfl⟩ := hj
        simp [h]
      · simp [h' j (not_exists.1 hj)]
    rw [substStrands_ofDiagram, substLifts,
      substEnds_eq σ id σ (fun j => List.map_id _) hnd
        (fun i j p hi hj => (hmem hi).symm.trans (hmem hj))
        (fun p => ⟨ι p, by simp [h]⟩),
      liftEnds_injective Function.injective_id, if_pos fun p _ => ⟨p.1, rfl⟩]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rw [extendStrands_ofDiagram, ChordDiagram.extendStrands_mk, ← classOf_word_fin]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    simp only [Sum.elim_inr, id, ends,
      filter_flatMap_tag (List.nodup_finRange m) (List.mem_finRange _), List.map_map,
      ChordWord.extendStrands, extendWord]
    by_cases hc : ∃ s, ι s = c
    · obtain ⟨s, rfl⟩ := hc
      simp [ι.injective.extend_apply, h, Function.comp_def]
    · simp [Function.extend_apply' _ _ _ hc, h' c (not_exists.1 hc)]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- A permutation of the strands is a substitution. -/
theorem permuteStrands_eq_subst (σ : Equiv.Perm (Fin m))
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    permuteStrands σ x = substStrands (fun j => [σ.symm j]) x :=
  extendStrands_eq_subst σ.toEmbedding _ (fun s => by simp)
    (fun j hj => absurd (σ.apply_symm_apply j) (hj _)) x

/-- Pull-backs compose. -/
theorem pullStrands_pullStrands (f : Fin m' → Fin m) (g : Fin m'' → Fin m')
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    pullStrands g (pullStrands f x) = pullStrands (f ∘ g) x := by
  simp [pullStrands_eq_subst, substStrands_comp, Function.comp_def]

/-- A permutation of the strands is the pull-back along its inverse. -/
theorem permuteStrands_eq_pullStrands (σ : Equiv.Perm (Fin m))
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    permuteStrands σ x = pullStrands σ.symm x := by
  rw [permuteStrands_eq_subst, pullStrands_eq_subst]

/-- Adding bare strands is the substitution by the strands over each new one. -/
theorem extendStrands_eq_filter (ι : Fin m ↪ Fin m')
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    extendStrands ι x = substStrands (fun j => (List.finRange m).filter fun s => ι s = j) x :=
  extendStrands_eq_subst ι _
    (fun s => filter_finRange_eq_singleton fun t => ι.injective.eq_iff)
    (fun j hj => List.filter_eq_nil_iff.2 fun s _ => by simpa using hj s) x

/-- Adding bare strands twice is adding them along the composite. -/
theorem extendStrands_extendStrands (ι : Fin m ↪ Fin m') (κ : Fin m' ↪ Fin m'')
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    extendStrands κ (extendStrands ι x) = extendStrands (ι.trans κ) x := by
  rw [extendStrands_eq_filter ι, extendStrands_eq_filter κ, substStrands_comp]
  symm
  refine extendStrands_eq_subst (ι.trans κ) _ (fun s => ?_) (fun j hj => ?_) x
  · simp only [Function.Embedding.trans_apply]
    rw [filter_finRange_eq_singleton (fun t => κ.injective.eq_iff), List.flatMap_singleton]
    exact filter_finRange_eq_singleton fun t => ι.injective.eq_iff
  · refine List.flatMap_eq_nil_iff.2 fun t ht => List.filter_eq_nil_iff.2 fun s _ e => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ht e
    exact hj s (by simp [e, ht.2])

/-- The strands with an end on them. -/
def occupied (w : ChordWord (Skeleton.strands m) (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun s => w.word (.inr s) ≠ []

theorem card_occupied_le (w : ChordWord (Skeleton.strands m) (Fin n)) :
    (occupied w).card ≤ 2 * n := by
  have hlen : ∑ s, (w.word (.inr s)).length = 2 * n := by
    simp only [← List.sum_toFinset_count_eq_length]
    have : ∀ s, ∑ a ∈ (w.word (.inr s)).toFinset, (w.word (.inr s)).count a =
        ∑ a, (w.word (.inr s)).count a := fun s =>
      Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
        simpa [List.count_eq_zero] using ha
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ a, ∑ s, (w.word (.inr s)).count a = 2 := fun a => by
      simpa [Fintype.sum_sum_type] using w.count_eq_two a
    simp [this, mul_comm]
  calc (occupied w).card = ∑ _s ∈ occupied w, 1 := by simp
    _ ≤ ∑ s ∈ occupied w, (w.word (.inr s)).length :=
      Finset.sum_le_sum fun s hs => List.length_pos_of_ne_nil (Finset.mem_filter.1 hs).2
    _ ≤ ∑ s, (w.word (.inr s)).length :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * n := hlen

/-- Emptying some of the strands keeps a diagram without ends on them and kills the others. -/
theorem substStrands_empty (U : Finset (Fin m)) (w : ChordWord (Skeleton.strands m) (Fin n)) :
    substStrands (fun j => if j ∈ U then [] else [j]) (ofDiagram R (.mk w)) =
      if Disjoint U (occupied w) then ofDiagram R (.mk w) else 0 := by
  let S : Fin m → List {j // j ∉ U} := fun j => if h : j ∈ U then [] else [⟨j, h⟩]
  have hS : ∀ {j p}, p ∈ S j → p.1 = j := fun {j p} hp => by
    simp only [S] at hp
    split_ifs at hp with hj
    · exact absurd hp List.not_mem_nil
    · rw [List.mem_singleton.1 hp]
  rw [substStrands_ofDiagram, substLifts,
    substEnds_eq (fun j => if j ∈ U then [] else [j]) (Subtype.val : {j // j ∉ U} → Fin m) S
      (fun j => by simp only [S]; split_ifs <;> rfl)
      (fun j => by simp only [S]; split_ifs <;> simp)
      (fun i j p hi hj => (hS hi).symm.trans (hS hj))
      (fun p => ⟨p.1, by simp [S, p.2]⟩),
    liftEnds_injective Subtype.val_injective]
  have hiff : (∀ p ∈ ends w.word, ∃ j : {j // j ∉ U}, j.1 = p.1) ↔ Disjoint U (occupied w) := by
    simp only [Finset.disjoint_left, occupied, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not, ends, List.mem_flatMap, List.mem_map, List.mem_finRange]
    refine ⟨fun h j hj => List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := h (j, a) ⟨j, a, ha, rfl⟩
      exact i.2 (hi ▸ hj)
    · rintro h p ⟨s, a, ha, rfl⟩
      exact ⟨⟨s, fun hs => by simp [h hs] at ha⟩, rfl⟩
  by_cases hU : Disjoint U (occupied w)
  · rw [if_pos (hiff.2 hU), if_pos hU]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rw [← classOf_word_fin]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    simp only [Sum.elim_inr, ends, S,
      filter_flatMap_tag (List.nodup_finRange m) (List.mem_finRange _), List.map_map]
    split_ifs with hc
    · simpa [occupied] using (Finset.disjoint_left.1 hU hc)
    · simp [Function.comp_def]
  · rw [if_neg (hiff.not.2 hU), if_neg hU]
    simp

/-- With more strands than chord ends the alternating sum over the ways of emptying them
vanishes. -/
theorem alternatingSum_emptyStrands (T : Finset (Fin m)) (hT : 2 * n < T.card)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    ∑ U ∈ T.powerset, (-1 : R) ^ U.card •
      substStrands (fun j => if j ∈ U then [] else [j]) x = 0 := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    simp only [substStrands_empty, smul_ite, smul_zero]
    rw [← Finset.sum_filter,
      show T.powerset.filter (fun U => Disjoint U (occupied w)) = (T \ occupied w).powerset by
        ext U
        simp [Finset.subset_sdiff],
      ← Finset.sum_smul]
    have hne : (T \ occupied w).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 h)
      have := card_occupied_le w
      omega
    have := congrArg (Int.castRingHom R) (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
    simp only [map_sum, map_pow, map_neg, map_one, map_zero] at this
    rw [this, zero_smul]
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul r x hx =>
    simp only [map_smul, smul_comm _ r]
    rw [← Finset.smul_sum, hx, smul_zero]

end FramedChordSpace

end Canon.FiniteType
