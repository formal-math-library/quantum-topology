import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandCommute
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Turn

/-!
# Lifted ends slide along a glued circle

Between two blocks of chords a list of ends is lifted along a map of strands and everything is
glued into one circle. If the upper block lives over two points whose strands are paired off by
caps, an end may be moved across the caps with a change of sign, by the four-term relations;
likewise for the lower block and cups. Where an upward strand is followed by an upward one an
end moves freely.

## Main results

* `Canon.FiniteType.Gluing.glue_stack_pullStrands_stack`: a pulled-back diagram between two
  others glues to the sum over its lifts.
* `Canon.FiniteType.Gluing.glueLifts_cap`, `glueLifts_cup`, `glueLifts_join`: the three moves.
-/

noncomputable section

namespace Canon.FiniteType

namespace Gluing

open FramedChordSpace ChordWord

-- It loops with `Sum.update_elim_inr`.
attribute [-simp] Sum.elim_update_right

variable {R : Type*} [CommRing R] {m m' n : ℕ} {α β δ : Type*} [DecidableEq α] [Fintype α]
  [DecidableEq β] [Fintype β] [DecidableEq δ] [Fintype δ] {p : Fin 1 → List (Fin m × Bool)}

/-- An upper block `u`, a lifted word `x` and a lower block `v` on the same strands. -/
def sandwichWord (u : Fin m → List α) (v : Fin m → List δ) (x : Fin m → List β) :
    (Skeleton.strands m).Component → List ((α ⊕ β) ⊕ δ) :=
  Sum.elim (fun c => c.elim0) fun c =>
    (v c).map (Sum.inr : δ → (α ⊕ β) ⊕ δ) ++ ((x c).map (fun q => Sum.inl (Sum.inr q)) ++
      (u c).map fun q => Sum.inl (Sum.inl q))

variable (R) in
/-- The sum over the lifts of a list of ends of the glued classes between the blocks. -/
def glueLifts (n : ℕ) (p : Fin 1 → List (Fin m × Bool)) (f : Fin m → Fin m')
    (u : Fin m → List α) (v : Fin m → List δ) (L : List (Fin m' × β)) :
    FramedChordSpace R Skeleton.circle n :=
  ((liftEnds f L).map fun x => glueClass R n p (sandwichWord u v x)).sum

variable {f : Fin m → Fin m'} {u : Fin m → List α} {v : Fin m → List δ}

/-- Ends on different strands may be listed in either order. -/
theorem glueLifts_append_comm {A B C D : List (Fin m' × β)}
    (h : ∀ s ∈ B.map Prod.fst, s ∉ C.map Prod.fst) :
    glueLifts R n p f u v (A ++ (B ++ C) ++ D) = glueLifts R n p f u v (A ++ (C ++ B) ++ D) := by
  rw [glueLifts, glueLifts, liftEnds_append (L' := D), liftEnds_append (L' := B ++ C),
    liftEnds_append (L' := D), liftEnds_append (L' := C ++ B), liftEnds_append_comm h]

omit [Fintype α] [Fintype β] [Fintype δ] in
theorem sum_count_sandwichWord (hu : ∀ b, ∑ c, (u c).count b = 2)
    (hv : ∀ b, ∑ c, (v c).count b = 2) {x : Fin m → List β}
    (b : (α ⊕ β) ⊕ δ) : ∑ c, @List.count _ instBEqOfDecidableEq b (sandwichWord u v x c) =
      Sum.elim (Sum.elim (fun _ => 2) fun q => ∑ c, (x c).count q) (fun _ => 2) b := by
  let : BEq ((α ⊕ β) ⊕ δ) := instBEqOfDecidableEq
  simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    sandwichWord, Sum.elim_inr, List.count_append]
  have h1 : Function.Injective fun q : α => (Sum.inl (Sum.inl q) : (α ⊕ β) ⊕ δ) :=
    Sum.inl_injective.comp Sum.inl_injective
  have h2 : Function.Injective fun q : β => (Sum.inl (Sum.inr q) : (α ⊕ β) ⊕ δ) :=
    Sum.inl_injective.comp Sum.inr_injective
  rcases b with (b | b) | b
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans (hu b)
    rw [count_map h1, List.count_eq_zero.2 (by simp), List.count_eq_zero.2 (by simp), zero_add,
      zero_add]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [count_map h2, List.count_eq_zero.2 (by simp : _ ∉ (v c).map Sum.inr),
      List.count_eq_zero.2 (by simp : _ ∉ (u c).map _), zero_add, add_zero]
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans (hv b)
    rw [count_map Sum.inr_injective, List.count_eq_zero.2 (by simp : _ ∉ (x c).map _),
      List.count_eq_zero.2 (by simp : _ ∉ (u c).map _), add_zero, add_zero]

/-- The words `B c ++ Y c ++ W c` with `r` in place of the middle block of the strand `c`. -/
def blockWord {γ : Type*} (B Y W : Fin m → List γ) (c : Fin m) (r : List γ) :
    (Skeleton.strands m).Component → List γ :=
  Sum.elim Fin.elim0 (Function.update (fun c => B c ++ Y c ++ W c) c (B c ++ r ++ W c))

/-- An end slides through a middle block on a set of strands, also after gluing. -/
theorem sum_glueClass_slide {γ : Type*} [DecidableEq γ] [Fintype γ] (hp : IsGluing p)
    (hn : Fintype.card γ = n) (B Y W : Fin m → List γ) (a : γ) (S : Finset (Fin m))
    (hY : ∀ c, Y c ≠ [] → c ∈ S) (haY : ∀ c, a ∉ Y c) (hB : ∀ c d, ∀ b ∈ Y c, b ∉ B d)
    (hW : ∀ c d, ∀ b ∈ Y c, b ∉ W d)
    (hcount : ∀ b, ∑ c, (B c ++ Y c ++ W c).count b = if b = a then 1 else 2) :
    ∑ c ∈ S, glueClass R n p (blockWord B Y W c (Y c ++ [a])) =
      ∑ c ∈ S, glueClass R n p (blockWord B Y W c (a :: Y c)) := by
  have key := congrArg (glue hp) (sum_slide_eq_zero (R := R) B Y W a hn haY hB hW hcount)
  rw [map_zero, map_sum] at key
  have hG : ∀ c r, (∀ b, r.count b = (Y c).count b + if b = a then 1 else 0) →
      glue hp (classOf R n (blockWord B Y W c r)) = glueClass R n p (blockWord B Y W c r) :=
    fun c r hr => by
    refine glue_classOf hp _ hn fun b => ?_
    simp only [blockWord, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Sum.elim_inr, Function.update_apply, apply_ite (List.count b), List.count_append]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), if_pos rfl, Finset.sum_congr rfl
      fun d hd => if_neg (Finset.ne_of_mem_erase hd)]
    have h := hcount b
    simp only [List.count_append] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
    rw [hr]
    split_ifs at h ⊢ <;> omega
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ key
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
    (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_)
  · refine Eq.trans ?_ (map_sub (glue hp) _ _).symm
    rw [← hG c _ fun b => ?_, ← hG c _ fun b => ?_]
    · rfl
    · simp only [List.count_cons, beq_iff_eq]
      exact congrArg _ (ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl)
    · simp only [List.count_append, List.count_singleton, beq_iff_eq]
      exact congrArg _ (ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl)
  · have : Y c = [] := by
      by_contra h
      exact hc (hY c h)
    simp [this]

omit [Fintype α] [Fintype β] [Fintype δ] in
theorem sum_count_sandwichWord_ite (hu : ∀ b, ∑ c, (u c).count b = 2)
    (hv : ∀ b, ∑ c, (v c).count b = 2) {x : Fin m → List β} {a : β}
    (hx : ∀ b, ∑ c, (x c).count b + (if b = a then 1 else 0) = 2) (b : (α ⊕ β) ⊕ δ) :
    ∑ c, @List.count _ instBEqOfDecidableEq b (sandwichWord u v x (.inr c)) =
      if b = .inl (.inr a) then 1 else 2 := by
  have h := sum_count_sandwichWord hu hv (x := x) b
  simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
  rw [h]
  rcases b with (b | b) | b
  · rw [Sum.elim_inl, Sum.elim_inl, if_neg (by simp)]
  · have h' := hx b
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq]
    split_ifs at h' ⊢ <;> omega
  · rw [Sum.elim_inr, if_neg (by simp)]

/-- A lifted end above the upper block that crosses a cap changes its sign. -/
theorem glueLifts_cap_single (hp : IsGluing p) (hn : Fintype.card ((α ⊕ β) ⊕ δ) = n)
    (hu : ∀ b, ∑ c, (u c).count b = 2) (hv : ∀ b, ∑ c, (v c).count b = 2) {s t : Fin m'}
    (hst : s ≠ t) (hsupp : ∀ c, u c ≠ [] → f c = s ∨ f c = t) (τ : Fin m → Fin m)
    (hτ : ∀ c, f c = s → f (τ c) = t ∧ IsCircleCap p c (τ c))
    (hτ' : ∀ d, f d = t → ∃ c, f c = s ∧ τ c = d)
    (hτi : ∀ c c', f c = s → f c' = s → τ c = τ c' → c = c') {L : List (Fin m' × β)} {a : β}
    (hL : ∀ b, (L.map Prod.snd).count b + (if b = a then 1 else 0) = 2) :
    glueLifts R n p f u v (L ++ [(s, a)]) = -glueLifts R n p f u v (L ++ [(t, a)]) := by
  have hexp : ∀ r, glueLifts R n p f u v (L ++ [(r, a)]) =
      ((liftEnds f L).map fun x : Fin m → List β => ∑ c ∈ Finset.univ.filter (f · = r),
        glueClass R n p (sandwichWord u v (Function.update x c (x c ++ [a])))).sum := by
    intro r
    rw [glueLifts, liftEnds_append]
    simp only [liftEnds, Multiset.singleton_bind, Multiset.bind_map, Multiset.map_bind,
      Multiset.map_map, Function.comp_def, Multiset.sum_bind, Finset.sum_map_val]
    simp only [← Multiset.sum_map_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => Finset.sum_congr rfl fun c _ =>
      congrArg (fun y : Fin m → List β => glueClass R n p (sandwichWord u v y))
          (funext fun d => ?_))
    by_cases hd : d = c
    · subst hd; simp
    · simp [hd]
  rw [hexp, hexp, ← Multiset.sum_map_neg]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  rw [← add_eq_zero_iff_eq_neg]
  let Y : Fin m → List ((α ⊕ β) ⊕ δ) := fun c => (u c).map fun q => .inl (.inl q)
  let B : Fin m → List ((α ⊕ β) ⊕ δ) := fun c =>
    (v c).map .inr ++ (x c).map fun q => .inl (.inr q)
  have key := sum_glueClass_slide (R := R) hp hn B Y (fun _ => []) (.inl (.inr a))
    (Finset.univ.filter fun c => f c = s ∨ f c = t)
    (fun c hc => by simpa [Y] using hsupp c (by simpa [Y] using hc)) (fun c => by simp [Y])
    (fun c d b hb => by simp [Y] at hb; obtain ⟨q, -, rfl⟩ := hb; simp [B])
    (fun _ _ _ _ => List.not_mem_nil) fun b => by
      rw [← sum_count_sandwichWord_ite hu hv (x := x) (a := a)
        (fun q => by rw [count_liftEnds hx]; exact hL q) b]
      exact Finset.sum_congr rfl fun c _ => by simp [B, Y, sandwichWord]
  rw [Finset.sum_congr rfl fun c _ => show glueClass R n p (blockWord B Y (fun _ => []) c
      (.inl (.inr a) :: Y c)) = glueClass R n p (sandwichWord u v
        (Function.update x c (x c ++ [a]))) from ?_] at key
  · have hdisj : Disjoint (Finset.univ.filter fun c => f c = s)
        (Finset.univ.filter fun c => f c = t) :=
      Finset.disjoint_filter.2 fun c _ h h' => hst (h.symm.trans h')
    rw [← Finset.sum_union hdisj, ← Finset.filter_or, ← key, Finset.filter_or, Finset.sum_union
        hdisj]
    rw [show (Finset.univ.filter fun c => f c = t) = (Finset.univ.filter fun c => f c = s).image τ
      from Finset.ext fun d => by
        simp only [Finset.mem_filter_univ, Finset.mem_image]
        exact ⟨hτ' d, fun ⟨c, hc, e⟩ => e ▸ (hτ c hc).1⟩,
      Finset.sum_image fun c hc c' hc' => hτi c c' (by simpa using hc) (by simpa using hc'),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨h1, Q, hQ⟩ := hτ c (Finset.mem_filter.1 hc).2
    have hne : c ≠ τ c := fun e => hst (by
      rw [← (Finset.mem_filter.1 hc).2, ← h1, ← e])
    exact glueClass_turn hp hQ _ _ (fun r hrb hra => by simp [blockWord, hrb, hra])
      (by simp [blockWord, piece, hne, hne.symm])
      (by simp [blockWord, hne.symm, ← add_assoc, pow_succ])
  · refine congrArg _ (funext fun d => ?_)
    rcases d with d | d
    · exact d.elim0
    by_cases hd : d = c
    · subst hd; simp [blockWord, B, Y, sandwichWord]
    · simp [blockWord, B, Y, sandwichWord, hd]

/-- A lifted end below the lower block that crosses a cup changes its sign. -/
theorem glueLifts_cup_single (hp : IsGluing p) (hn : Fintype.card ((α ⊕ β) ⊕ δ) = n)
    (hu : ∀ b, ∑ c, (u c).count b = 2) (hv : ∀ b, ∑ c, (v c).count b = 2) {s t : Fin m'}
    (hst : s ≠ t) (hsupp : ∀ c, v c ≠ [] → f c = s ∨ f c = t) (τ : Fin m → Fin m)
    (hτ : ∀ c, f c = s → f (τ c) = t ∧ IsCircleCup p c (τ c))
    (hτ' : ∀ d, f d = t → ∃ c, f c = s ∧ τ c = d)
    (hτi : ∀ c c', f c = s → f c' = s → τ c = τ c' → c = c') {L : List (Fin m' × β)} {a : β}
    (hL : ∀ b, (L.map Prod.snd).count b + (if b = a then 1 else 0) = 2) :
    glueLifts R n p f u v ((s, a) :: L) = -glueLifts R n p f u v ((t, a) :: L) := by
  have hexp : ∀ r, glueLifts R n p f u v ((r, a) :: L) =
      ((liftEnds f L).map fun x : Fin m → List β => ∑ c ∈ Finset.univ.filter (f · = r),
        glueClass R n p (sandwichWord u v (Function.update x c (a :: x c)))).sum := by
    intro r
    rw [glueLifts, liftEnds]
    simp only [Multiset.map_bind, Multiset.map_map, Function.comp_def, Multiset.sum_bind,
      Finset.sum_map_val]
  rw [hexp, hexp, ← Multiset.sum_map_neg]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  rw [← add_eq_zero_iff_eq_neg]
  let Y : Fin m → List ((α ⊕ β) ⊕ δ) := fun c => (v c).map .inr
  let W : Fin m → List ((α ⊕ β) ⊕ δ) := fun c =>
    (x c).map (fun q => .inl (.inr q)) ++ (u c).map fun q => .inl (.inl q)
  have key := sum_glueClass_slide (R := R) hp hn (fun _ => []) Y W (.inl (.inr a))
    (Finset.univ.filter fun c => f c = s ∨ f c = t)
    (fun c hc => by simpa [Y] using hsupp c (by simpa [Y] using hc)) (fun c => by simp [Y])
    (fun _ _ _ _ => List.not_mem_nil)
    (fun c d b hb => by simp [Y] at hb; obtain ⟨q, -, rfl⟩ := hb; simp [W]) fun b => by
      rw [← sum_count_sandwichWord_ite hu hv (x := x) (a := a)
        (fun q => by rw [count_liftEnds hx]; exact hL q) b]
      exact Finset.sum_congr rfl fun c _ => by simp [W, Y, sandwichWord]
  rw [Finset.sum_congr rfl fun c _ => show glueClass R n p (blockWord (fun _ => []) Y W c
      (Y c ++ [.inl (.inr a)])) = glueClass R n p (sandwichWord u v
        (Function.update x c (a :: x c))) from ?_] at key
  · have hdisj : Disjoint (Finset.univ.filter fun c => f c = s)
        (Finset.univ.filter fun c => f c = t) :=
      Finset.disjoint_filter.2 fun c _ h h' => hst (h.symm.trans h')
    rw [← Finset.sum_union hdisj, ← Finset.filter_or, key, Finset.filter_or, Finset.sum_union hdisj]
    rw [show (Finset.univ.filter fun c => f c = t) = (Finset.univ.filter fun c => f c = s).image τ
      from Finset.ext fun d => by
        simp only [Finset.mem_filter_univ, Finset.mem_image]
        exact ⟨hτ' d, fun ⟨c, hc, e⟩ => e ▸ (hτ c hc).1⟩,
      Finset.sum_image fun c hc c' hc' => hτi c c' (by simpa using hc) (by simpa using hc'),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨h1, Q, hQ⟩ := hτ c (Finset.mem_filter.1 hc).2
    have hne : c ≠ τ c := fun e => hst (by
      rw [← (Finset.mem_filter.1 hc).2, ← h1, ← e])
    exact glueClass_turn hp hQ _ _ (fun r hrb hra => by simp [blockWord, hrb, hra])
      (by simp [blockWord, piece, hne, hne.symm])
      (by simp [blockWord, hne, pow_add])
  · refine congrArg _ (funext fun d => ?_)
    rcases d with d | d
    · exact d.elim0
    by_cases hd : d = c
    · subst hd; simp [blockWord, W, Y, sandwichWord]
    · simp [blockWord, W, Y, sandwichWord, hd]

/-- Where an upward strand follows an upward one, a lifted end moves from the top of the first
to the bottom of the second. -/
theorem glueLifts_join_single {s t : Fin m'} (σ : Fin m → Fin m)
    (hσ : ∀ c, f c = s → f (σ c) = t ∧ u c = [] ∧ v (σ c) = [] ∧
      ∃ Q, p 0 ~r (c, true) :: (σ c, true) :: Q)
    (hσ' : ∀ d, f d = t → ∃ c, f c = s ∧ σ c = d)
    (hσi : ∀ c c', f c = s → f c' = s → σ c = σ c' → c = c') (hp : IsGluing p)
    (L : List (Fin m' × β)) (a : β) :
    glueLifts R n p f u v (L ++ [(s, a)]) = glueLifts R n p f u v ((t, a) :: L) := by
  rw [glueLifts, glueLifts, liftEnds_append, liftEnds]
  simp only [liftEnds, Multiset.singleton_bind, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_map, Function.comp_def, Multiset.sum_bind, Finset.sum_map_val]
  simp only [← Multiset.sum_map_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
  rw [show (Finset.univ.filter fun c => f c = t) = (Finset.univ.filter fun c => f c = s).image σ
    from Finset.ext fun d => by
      simp only [Finset.mem_filter_univ, Finset.mem_image]
      exact ⟨hσ' d, fun ⟨c, hc, e⟩ => e ▸ (hσ c hc).1⟩,
    Finset.sum_image fun c hc c' hc' => hσi c c' (by simpa using hc) (by simpa using hc')]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨-, huc, hvd, Q, hQ⟩ := hσ c (Finset.mem_filter.1 hc).2
  generalize σ c = d at hvd hQ ⊢
  have hnd : (((c, true) :: (d, true) :: Q).map Prod.fst).Nodup :=
    (hQ.perm.map Prod.fst).nodup_iff.1 (hp.nodup 0)
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hcd, hcQ⟩, hdQ, -⟩ := hnd
  have hQe : ∀ z ∈ Q, z.1 ≠ c ∧ z.1 ≠ d := fun z hz =>
    ⟨fun e => hcQ (e ▸ List.mem_map_of_mem hz), fun e => hdQ (e ▸ List.mem_map_of_mem hz)⟩
  let V := sandwichWord u v fun j => x j ++ Function.update (fun _ => ([] : List β)) c [a] j
  let V' := sandwichWord u v (Function.update x d (a :: x d))
  have hVQ : ∀ z ∈ Q, V (.inr z.1) = V' (.inr z.1) := fun z hz => by
    simp [V, V', sandwichWord, hQe z hz]
  show glueClass R n p V = glueClass R n p V'
  rw [glueClass_circle, glueClass_circle, glueSign_circle, glueSign_circle,
    (hQ.perm.map _).prod_eq, (hQ.perm.map _).prod_eq]
  refine congrArg₂ (fun (e : ℤ) w => e • w) ?_ (classOf_congr_order fun k => ?_)
  · simp only [List.map_cons, List.prod_cons, if_true, one_mul]
    exact congrArg List.prod (List.map_congr_left fun z hz => by rw [hVQ z hz])
  · rcases k with k | k
    · refine (isRotated_flatMap hQ _).trans (List.IsRotated.trans ?_ (isRotated_flatMap hQ _).symm)
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_congr (g := piece V') fun z hz => show piece V z = piece V' z by
          simp [piece, hVQ z hz]]
      refine ⟨0, (List.rotate_zero _).trans ?_⟩
      simp [piece, V, V', sandwichWord, huc, hvd, hcd, Ne.symm hcd]
    · exact k.elim0

/-- A list of lifted ends above the upper block crosses a cap backwards, each with a change of
sign. -/
theorem glueLifts_cap (hp : IsGluing p) (hn : Fintype.card ((α ⊕ β) ⊕ δ) = n)
    (hu : ∀ b, ∑ c, (u c).count b = 2) (hv : ∀ b, ∑ c, (v c).count b = 2) {s t : Fin m'}
    (hst : s ≠ t) (hsupp : ∀ c, u c ≠ [] → f c = s ∨ f c = t) (τ : Fin m → Fin m)
    (hτ : ∀ c, f c = s → f (τ c) = t ∧ IsCircleCap p c (τ c))
    (hτ' : ∀ d, f d = t → ∃ c, f c = s ∧ τ c = d)
    (hτi : ∀ c c', f c = s → f c' = s → τ c = τ c' → c = c') (L : List (Fin m' × β)) (l : List β)
    (hL : ∀ b, (L.map Prod.snd).count b + l.count b = 2) :
    glueLifts R n p f u v (L ++ l.map fun a => (s, a)) =
      (-1 : ℤ) ^ l.length • glueLifts R n p f u v (L ++ l.reverse.map fun a => (t, a)) := by
  induction l using List.reverseRecOn generalizing L with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc,
      glueLifts_cap_single hp hn hu hv hst hsupp τ hτ hτ' hτi fun b => ?_]
    · have h := glueLifts_append_comm (R := R) (n := n) (p := p) (f := f) (u := u) (v := v)
        (A := L) (B := l.map fun a => (s, a)) (C := [(t, a)]) (D := []) (by simp [hst])
      simp only [List.append_nil, ← List.append_assoc] at h
      rw [h, ih (L ++ [(t, a)]) fun b => ?_]
      · simp [pow_succ']
      · have := hL b
        simp only [List.map_append, List.map_cons, List.map_nil, List.count_append] at this ⊢
        omega
    · have := hL b
      simp only [List.map_append, List.map_map, Function.comp_def, List.map_id',
        List.count_append, List.count_singleton, beq_iff_eq] at this ⊢
      rw [if_congr eq_comm rfl rfl] at this
      omega

/-- A list of lifted ends below the lower block crosses a cup backwards, each with a change of
sign. -/
theorem glueLifts_cup (hp : IsGluing p) (hn : Fintype.card ((α ⊕ β) ⊕ δ) = n)
    (hu : ∀ b, ∑ c, (u c).count b = 2) (hv : ∀ b, ∑ c, (v c).count b = 2) {s t : Fin m'}
    (hst : s ≠ t) (hsupp : ∀ c, v c ≠ [] → f c = s ∨ f c = t) (τ : Fin m → Fin m)
    (hτ : ∀ c, f c = s → f (τ c) = t ∧ IsCircleCup p c (τ c))
    (hτ' : ∀ d, f d = t → ∃ c, f c = s ∧ τ c = d)
    (hτi : ∀ c c', f c = s → f c' = s → τ c = τ c' → c = c') (L : List (Fin m' × β)) (l : List β)
    (hL : ∀ b, (L.map Prod.snd).count b + l.count b = 2) :
    glueLifts R n p f u v ((l.map fun a => (s, a)) ++ L) =
      (-1 : ℤ) ^ l.length • glueLifts R n p f u v ((l.reverse.map fun a => (t, a)) ++ L) := by
  induction l generalizing L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.cons_append,
      glueLifts_cup_single hp hn hu hv hst hsupp τ hτ hτ' hτi fun b => ?_]
    · have h := glueLifts_append_comm (R := R) (n := n) (p := p) (f := f) (u := u) (v := v)
        (A := []) (B := [(t, a)]) (C := l.map fun a => (s, a)) (D := L) (by simp [hst.symm])
      simp only [List.nil_append, List.cons_append, List.append_assoc] at h
      rw [h, ih ((t, a) :: L) fun b => ?_]
      · simp [pow_succ']
      · have := hL b
        simp only [List.map_cons, List.count_cons] at this ⊢
        omega
    · have := hL b
      simp only [List.map_append, List.map_map, Function.comp_def, List.map_id',
        List.count_append, List.count_cons, beq_iff_eq] at this ⊢
      rw [if_congr eq_comm rfl rfl] at this
      omega

/-- A list of lifted ends moves from the bottom of an upward strand to the top of the upward one
before it. -/
theorem glueLifts_join {s t : Fin m'} (σ : Fin m → Fin m)
    (hσ : ∀ c, f c = s → f (σ c) = t ∧ u c = [] ∧ v (σ c) = [] ∧
      ∃ Q, p 0 ~r (c, true) :: (σ c, true) :: Q)
    (hσ' : ∀ d, f d = t → ∃ c, f c = s ∧ σ c = d)
    (hσi : ∀ c c', f c = s → f c' = s → σ c = σ c' → c = c') (hp : IsGluing p)
    (L : List (Fin m' × β)) (l : List β) :
    glueLifts R n p f u v ((l.map fun a => (t, a)) ++ L) =
      glueLifts R n p f u v (L ++ l.map fun a => (s, a)) := by
  induction l generalizing L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.cons_append, ← glueLifts_join_single σ hσ hσ' hσi hp,
      List.append_assoc, ih, List.append_assoc]
    rfl

/-- A pulled-back diagram between two others glues to the sum over its lifts. -/
theorem glue_stack_pullStrands_stack {i j k : ℕ} (hp : IsGluing p) (f : Fin m → Fin m')
    (U : ChordWord (Skeleton.strands m) (Fin i)) (w : ChordWord (Skeleton.strands m') (Fin j))
    (V : ChordWord (Skeleton.strands m) (Fin k)) :
    glue hp (stack (stack (classOf R i U.word) (pullStrands f (ofDiagram R (.mk w))))
        (classOf R k V.word)) =
      glueLifts R (i + j + k) p f (fun c => U.word (.inr c)) (fun c => V.word (.inr c))
        (ChordWord.ends w.word) := by
  rw [pullStrands_ofDiagram, ChordDiagram.pullSum_mk, glueLifts, lifts, Multiset.map_map,
    map_multiset_sum, ← LinearMap.flip_apply (stack (i := i + j) (j := k)), map_multiset_sum,
    map_multiset_sum, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  simp only [Function.comp_apply, LinearMap.flip_apply]
  have hx' : ∀ b, ∑ c, ((Sum.elim (fun c => c.elim0) x :
      (Skeleton.strands m).Component → List (Fin j)) c).count b = 2 := fun b =>
    (count_lifts (Multiset.mem_map_of_mem _ hx) b).trans (w.count_eq_two b)
  rw [stack_classOf' (Fintype.card_fin i) (Fintype.card_fin j) U.count_eq_two hx']
  let x' : ChordWord (Skeleton.strands m) (Fin j) := ⟨_, hx'⟩
  refine (congrArg (glue hp) (stack_classOf' (by simp) (Fintype.card_fin k)
    (U.stack x').count_eq_two V.count_eq_two)).trans ?_
  refine (glue_classOf hp _ (by simp) ((U.stack x').stack V).count_eq_two).trans
    (congrArg (glueClass R (i + j + k) p) (funext fun c => ?_))
  rcases c with c | c
  · exact c.elim0
  · simp [sandwichWord, ChordWord.stack, x', List.map_map, Function.comp_def]

end Gluing

end Canon.FiniteType
