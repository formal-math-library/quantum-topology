/-
Keyed pictures of slices.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Contract
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Insert

/-!
# Keyed pictures of slices

A slice of a sliced picture consists of parallel strands from a line above to a line below and of
one event between them. Its value is that of parallel strands, followed by the morphism of the
event on the lower line.

## Main results

* `Links5.StringNet.isForest_parallel`: parallel strands.
* `Links5.StringNet.isForest_node`: a vertex between parallel strands.
-/

namespace Links5.StringNet

open CategoryTheory MonoidalCategory Autonomous
open BordismPresentation.StringNets

universe w v u z

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι} {κ : Type z} {P : LetterPairing o flip}

/-- Keyed legs seen from the other side. -/
abbrev revKeyed (flip : ι → ι) (X : List (ι × κ)) : List (ι × κ) :=
  (X.map fun x => (flip x.1, x.2)).reverse

theorem map_fst_revKeyed (X : List (ι × κ)) :
    (revKeyed flip X).map Prod.fst = revFlip flip (X.map Prod.fst) := by
  simp [revFlip, Function.comp_def]

theorem map_snd_revKeyed (X : List (ι × κ)) :
    (revKeyed flip X).map Prod.snd = (X.map Prod.snd).reverse := by
  simp [Function.comp_def]

section

variable {nl A B : List (ι × κ)} {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)} {L L' : List ι}
  {c : listObj o [] ⟶ listObj o L} {U W : List ι}

/-- A strand inserted anywhere, for given words on its sides. -/
theorem isForest_pairAt (hP : P.IsCyclic) (hF : P.IsForest nl f (A ++ B) L c) (a : ι) {k : κ}
    (hk : k ∉ (A ++ B).map Prod.snd) (hU : A.map Prod.fst = U) (hW : B.map Prod.fst = W)
    (h : L = U ++ ([] ++ W)) (h' : L' = U ++ ([flip a, a] ++ W)) :
    P.IsForest nl f (A ++ (flip a, k) :: (a, k) :: B) L' (c ≫ inWord U W h h' (P.unit a)) := by
  subst hU hW
  exact hF.pairAt hP a hk h h'

end

/-- Parallel strands of a word, below and above. -/
theorem isForest_cup (hP : P.IsCyclic) : ∀ {X : List (ι × κ)}, (X.map Prod.snd).Nodup →
    P.IsForest ([] : List (ι × κ)) (𝟙 _) (revKeyed flip X ++ X)
      (revFlip flip (X.map Prod.fst) ++ X.map Prod.fst) (P.cup (X.map Prod.fst))
  | [], _ => .node
  | (a, k) :: X, hX => by
    obtain ⟨hk, hX'⟩ := List.nodup_cons.1 hX
    have key := isForest_pairAt (A := revKeyed flip X) (B := X)
      (L' := revFlip flip (a :: X.map Prod.fst) ++ a :: X.map Prod.fst) hP (isForest_cup hP hX') a
      (k := k) (by
        rw [List.map_append, map_snd_revKeyed, List.mem_append, List.mem_reverse, or_self]
        exact hk) (map_fst_revKeyed X) rfl rfl (by simp [revFlip_cons])
    have e : revKeyed flip X ++ (flip a, k) :: (a, k) :: X =
        revKeyed flip ((a, k) :: X) ++ (a, k) :: X := by simp [revKeyed]
    rw [e] at key
    exact key

theorem revKeyed_revKeyed (P : LetterPairing o flip) (X : List (ι × κ)) :
    revKeyed flip (revKeyed flip X) = X := by
  simp [revKeyed, Function.comp_def, P.flip_flip]

/-- Parallel strands from a word above to the same word below. -/
theorem isForest_parallel (hP : P.IsCyclic) {Y : List (ι × κ)} (hY : (Y.map Prod.snd).Nodup)
    {T L : List ι} (hT : Y.map Prod.fst = T)
    (h : revFlip flip (revFlip flip T) ++ revFlip flip T = L) :
    P.IsForest ([] : List (ι × κ)) (𝟙 _) (Y ++ revKeyed flip Y) L
      (P.cup (revFlip flip T) ≫ (castIso o h).hom) := by
  subst hT
  have key := isForest_cup hP (X := revKeyed flip Y) (by
    rw [map_snd_revKeyed]
    exact List.nodup_reverse.2 hY)
  rw [revKeyed_revKeyed P, map_fst_revKeyed] at key
  exact key.congr rfl h rfl

/-- **A node between strands.** -/
theorem isForest_node (hP : P.IsCyclic) {nl A B : List (ι × κ)}
    (f : listObj o [] ⟶ listObj o (nl.map Prod.fst)) {L L' : List ι}
    {c : listObj o [] ⟶ listObj o L} (hF : P.IsForest ([] : List (ι × κ)) (𝟙 _) (A ++ B) L c)
    (hk : ∀ k ∈ (A ++ B).map Prod.snd, k ∉ nl.map Prod.snd) {U W : List ι}
    (hU : A.map Prod.fst = U) (hW : B.map Prod.fst = W) (h : L = U ++ ([] ++ W))
    (h' : L' = U ++ (nl.map Prod.fst ++ W)) :
    P.IsForest nl f (A ++ (nl ++ B)) L' (c ≫ inWord U W h h' f) := by
  subst hU hW
  have h1 : P.IsForest ([] : List (ι × κ)) (𝟙 _) (B ++ A) (B.map Prod.fst ++ A.map Prod.fst) _ :=
    hF.turn (by simpa using h) rfl
  have h2 := LetterPairing.IsForest.insertAt hP _ (A := nl) (B := []) (f := f) (c := f)
    (L' := nl.map Prod.fst ++ ((B.map Prod.fst ++ A.map Prod.fst) ++ [])) le_rfl
    (LetterPairing.IsForest.node.congr (List.append_nil nl).symm rfl (Category.comp_id f)) h1
    (fun k hk' => by
      rw [List.append_nil]
      refine hk k ?_
      simp only [List.map_append, List.mem_append] at hk' ⊢
      tauto) (by simp) rfl
  have h3 : P.IsForest nl f (A ++ (nl ++ B)) L' _ :=
    LetterPairing.IsForest.turn (U := nl ++ B) (V := A) (L' := L') (by simp) (by simp [h'])
      (h2.congr (by simp) rfl (Category.comp_id _))
  refine h3.congr rfl rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, List.map_nil]
  rw [inWord_exchange_values (k₁ := rfl) (k₂ := by simp)]
  refine (LetterPairing.turn_comp_left hP (A := []) (B := A.map Prod.fst)
    (W := B.map Prod.fst ++ A.map Prod.fst) (S := B.map Prod.fst) (U := B.map Prod.fst)
    rfl (by simpa using h) _ _ _ _ rfl h h' (by simp) rfl (by simp) _ f).trans ?_
  rw [hP]

/-- Legs with other keys are not changed when the key `k'` becomes `k`. -/
theorem map_update_key [DecidableEq κ] {k k' : κ} {A : List (ι × κ)} (h : k' ∉ A.map Prod.snd) :
    A.map (fun x => (x.1, Function.update id k' k x.2)) = A := by
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id A)
  have hx' : x.2 ≠ k' := fun e => h (e ▸ List.mem_map_of_mem hx)
  rw [Function.update_of_ne hx', id, id]

/-- **Two neighbouring strands joined below**: the picture of the other strands, with a turn
between the legs above. -/
theorem isForest_turn [Infinite κ] (hP : P.IsCyclic) {A B : List (ι × κ)} {b : ι} {k : κ}
    (hY : (k :: (A ++ B).map Prod.snd).Nodup) {U W T L L' : List ι} (hU : A.map Prod.fst = U)
    (hW : B.map Prod.fst = W) (hT : T = U ++ ([b, flip b] ++ W))
    (e : revFlip flip (revFlip flip T) ++ revFlip flip T = L)
    (h : L = U ++ ([b, flip b] ++ (W ++ revFlip flip T)))
    (h' : L' = U ++ ([] ++ (W ++ revFlip flip T))) :
    P.IsForest ([] : List (ι × κ)) (𝟙 _) (A ++ (B ++ (revKeyed flip B ++
        ((b, k) :: (flip b, k) :: revKeyed flip A)))) L'
      ((P.cup (revFlip flip T) ≫ (castIso o e).hom) ≫
        inWord U (W ++ revFlip flip T) h h' (P.counit b)) := by
  classical
  obtain ⟨k', hk'⟩ := Infinite.exists_notMem_finset (k :: (A ++ B).map Prod.snd).toFinset
  rw [List.mem_toFinset] at hk'
  simp only [List.map_append, List.mem_cons, List.mem_append, not_or] at hk'
  have hT' : (A ++ (b, k) :: (flip b, k') :: B).map Prod.fst = T := by simp [hT, hU, hW]
  have hp : List.Perm ((A ++ (b, k) :: (flip b, k') :: B).map Prod.snd)
      (k' :: k :: (A ++ B).map Prod.snd) := by
    simp only [List.map_append, List.map_cons]
    exact List.perm_middle.trans ((List.perm_middle.cons k).trans (List.Perm.swap _ _ _))
  have h1 := isForest_parallel hP (Y := A ++ (b, k) :: (flip b, k') :: B) (o := o) (P := P) (T := T)
    (hp.nodup_iff.2 (List.nodup_cons.2 ⟨by simpa using hk', hY⟩)) hT' e
  have hW' : (B ++ revKeyed flip (A ++ (b, k) :: (flip b, k') :: B)).map Prod.fst =
      W ++ revFlip flip T := by rw [List.map_append, map_fst_revKeyed, hT', hW]
  subst hU
  generalize W ++ revFlip flip T = V at *
  subst hW'
  have hσ : LetterPairing.Joins (Function.update id k' k)
      {x | x ∈ (A ++ (b, k) :: (flip b, k') ::
        (B ++ revKeyed flip (A ++ (b, k) :: (flip b, k') :: B))).map Prod.snd} k k' := by
    refine ⟨fun e => hk'.1 e.symm, by simp [Function.update_of_ne (Ne.symm hk'.1)],
      fun i _ j _ hij => ?_⟩
    by_cases hi : i = k' <;> by_cases hj : j = k' <;> simp_all [Function.update_of_ne]
  have h2 := (h1.congr (by simp) rfl (Category.comp_id _)).contractAt hP (by simp) hσ h h'
  refine h2.congr ?_ rfl (Category.comp_id _)
  have hk := map_update_key (k := k) hk'.2.1
  have hk₂ := map_update_key (k := k) hk'.2.2
  have hr : ∀ {X : List (ι × κ)}, k' ∉ X.map Prod.snd → k' ∉ (revKeyed flip X).map Prod.snd :=
    fun h => by rwa [map_snd_revKeyed, List.mem_reverse]
  have e3 : revKeyed flip (A ++ (b, k) :: (flip b, k') :: B) =
      revKeyed flip B ++ (b, k') :: (flip b, k) :: revKeyed flip A := by
    simp [revKeyed, P.flip_flip]
  rw [e3]
  simp only [List.map_append, List.map_cons, hk, hk₂, map_update_key (hr hk'.2.1),
    map_update_key (hr hk'.2.2), Function.update_self, Function.update_of_ne (Ne.symm hk'.1), id]

/-- The keys of strands differ from one another and from those of the node. -/
theorem nodup_of_isForest {nl l : List (ι × κ)} {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)}
    {L : List ι} {c : listObj o [] ⟶ listObj o L} (hF : P.IsForest nl f l L c)
    (hn : (nl.map Prod.snd).Nodup) {Y : List κ}
    (hp : List.Perm (l.map Prod.snd) (Y ++ (Y ++ nl.map Prod.snd))) :
    Y.Nodup ∧ ∀ k ∈ Y, k ∉ nl.map Prod.snd := by
  classical
  have key : ∀ k ∈ Y, Y.count k ≤ 1 ∧ k ∉ nl.map Prod.snd := by
    intro k hk
    have h1 := List.count_pos_iff.2 hk
    have h2 := hF.count_key k
    have h3 := List.nodup_iff_count_le_one.1 hn k
    rw [hp.count_eq, List.count_append, List.count_append] at h2
    rcases h2 with ⟨h2, -⟩ | ⟨h2, h4⟩
    · omega
    · exact ⟨by omega, h4⟩
  refine ⟨List.nodup_iff_count_le_one.2 fun k => ?_, fun k hk => (key k hk).2⟩
  by_cases hk : k ∈ Y
  · exact (key k hk).1
  · rw [List.count_eq_zero.2 hk]
    exact zero_le_one

section Value

variable {nl A B : List (ι × κ)} {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)} {U W T L : List ι}
  {c : listObj o [] ⟶ listObj o L}

/-- **The value of a slice with a vertex.** -/
theorem eq_of_vertexSlice (hP : P.IsCyclic) (hC : P.IsCentral) (hn : (nl.map Prod.snd).Nodup)
    (hF : P.IsForest nl f (A ++ (nl ++ (B ++ revKeyed flip (A ++ B)))) L c)
    (hU : A.map Prod.fst = U) (hW : B.map Prod.fst = W) (hT : T = U ++ W)
    (e : revFlip flip (revFlip flip T) ++ revFlip flip T = U ++ ([] ++ (W ++ revFlip flip T)))
    (h : L = U ++ (nl.map Prod.fst ++ (W ++ revFlip flip T))) :
    c = P.cup (revFlip flip T) ≫ inWord U (W ++ revFlip flip T) e h f := by
  classical
  obtain ⟨hY, hYn⟩ := nodup_of_isForest hF hn (Y := (A ++ B).map Prod.snd) (by
    refine List.perm_iff_count.2 fun k => ?_
    simp only [List.map_append, map_snd_revKeyed, List.count_append, List.count_reverse]
    omega)
  have h1 := isForest_parallel hP (P := P) (Y := A ++ B) hY (T := T) (by simp [hU, hW, hT]) e
  have h2 := isForest_node hP f (h1.congr (List.append_assoc _ _ _) rfl (Category.comp_id _))
    (fun k hk => hYn k (by
      simp only [List.map_append, map_snd_revKeyed, List.mem_append, List.mem_reverse] at hk ⊢
      tauto)) hU (W := W ++ revFlip flip T) (by
        rw [List.map_append, map_fst_revKeyed, hW, List.map_append, hU, hW, hT]) rfl h
  have h3 := h2.value_unique hP hC hn _ le_rfl hF
  rw [← h3, Category.assoc, castIso_comp_inWord]

/-- **The value of a slice with a turn below.** -/
theorem eq_of_birthSlice (hP : P.IsCyclic) (hC : P.IsCentral) {a : ι} {k : κ}
    (hF : P.IsForest ([] : List (ι × κ)) (𝟙 _)
      (A ++ ((flip a, k) :: (a, k) :: (B ++ revKeyed flip (A ++ B)))) L c)
    (hU : A.map Prod.fst = U) (hW : B.map Prod.fst = W) (hT : T = U ++ W)
    (e : revFlip flip (revFlip flip T) ++ revFlip flip T = U ++ ([] ++ (W ++ revFlip flip T)))
    (h : L = U ++ ([flip a, a] ++ (W ++ revFlip flip T))) :
    c = P.cup (revFlip flip T) ≫ inWord U (W ++ revFlip flip T) e h (P.unit a) := by
  classical
  obtain ⟨hY, -⟩ := nodup_of_isForest hF List.nodup_nil (Y := k :: (A ++ B).map Prod.snd) (by
    refine List.perm_iff_count.2 fun k => ?_
    simp only [List.map_append, List.map_cons, map_snd_revKeyed, List.count_append,
      List.count_cons, List.count_reverse, List.map_nil, List.count_nil]
    omega)
  obtain ⟨hk, hY⟩ := List.nodup_cons.1 hY
  have h1 := isForest_parallel hP (P := P) (Y := A ++ B) hY (T := T) (by simp [hU, hW, hT]) e
  have h2 := isForest_pairAt hP (h1.congr (List.append_assoc _ _ _) rfl (Category.comp_id _)) a
    (k := k) (by
      simp only [List.map_append, map_snd_revKeyed, List.mem_append, List.mem_reverse] at hk ⊢
      tauto) hU (W := W ++ revFlip flip T) (by
        rw [List.map_append, map_fst_revKeyed, hW, List.map_append, hU, hW, hT]) rfl h
  have h3 := h2.value_unique hP hC (by simp) _ le_rfl hF
  rw [← h3, Category.assoc, castIso_comp_inWord]

/-- **The value of a slice with a turn above.** -/
theorem eq_of_deathSlice [Infinite κ] (hP : P.IsCyclic) (hC : P.IsCentral) {b : ι} {k : κ}
    (hF : P.IsForest ([] : List (ι × κ)) (𝟙 _)
      (A ++ (B ++ (revKeyed flip B ++ ((b, k) :: (flip b, k) :: revKeyed flip A)))) L c)
    (hU : A.map Prod.fst = U) (hW : B.map Prod.fst = W) (hT : T = U ++ ([b, flip b] ++ W))
    (e : revFlip flip (revFlip flip T) ++ revFlip flip T =
      U ++ ([b, flip b] ++ (W ++ revFlip flip T)))
    (h : L = U ++ ([] ++ (W ++ revFlip flip T))) :
    c = P.cup (revFlip flip T) ≫ inWord U (W ++ revFlip flip T) e h (P.counit b) := by
  classical
  obtain ⟨hY, -⟩ := nodup_of_isForest hF List.nodup_nil (Y := k :: (A ++ B).map Prod.snd) (by
    refine List.perm_iff_count.2 fun k => ?_
    simp only [List.map_append, List.map_cons, map_snd_revKeyed, List.count_append,
      List.count_cons, List.count_reverse, List.map_nil, List.count_nil]
    omega)
  have h2 := isForest_turn hP (o := o) (P := P) hY hU hW hT e rfl h
  have h3 := h2.value_unique hP hC (by simp) _ le_rfl hF
  rw [← h3, Category.assoc, castIso_comp_inWord]

end Value

end Links5.StringNet
