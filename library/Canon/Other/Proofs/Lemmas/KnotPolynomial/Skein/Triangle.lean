import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Reroute

/-!
# Sliding a triangle

At three crossings `p`, `q`, `r` the top strand passes `p` and `q`, the middle one `p` and `r` and
the bottom one `q` and `r`, each without anything between the two. The slide exchanges the two
visits of each strand. We show that a skein function takes the same value on both sides: the
patterns in which the top strand comes last are ascending on both, either as they stand or with
`r` switched, and after a smoothing at `r` each side is a rerouting of the other.
-/

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X]

section Lists

variable {V : Type*} [BEq V] [LawfulBEq V]

/-- Renaming the entries by a permutation keeps their indices. -/
lemma idxOf_map_perm (π : Equiv.Perm V) (l : List V) (a : V) :
    (l.map π).idxOf (π a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rcases eq_or_ne b a with rfl | hne
    · simp
    · simp [List.idxOf_cons, ih, beq_false_of_ne hne, beq_false_of_ne (π.injective.ne hne)]

/-- Of two neighbours in a list without repetitions the second has the next index. -/
lemma idxOf_succ_of_nodup {A C : List V} {x y : V} (h : (A ++ x :: y :: C).Nodup) :
    (A ++ x :: y :: C).idxOf y = (A ++ x :: y :: C).idxOf x + 1 := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at h
  have hx : x ∉ A := fun hA => h.2.2 x hA x (Or.inl rfl) rfl
  have hy : y ∉ A := fun hA => h.2.2 y hA y (Or.inr (Or.inl rfl)) rfl
  simp [List.idxOf_append, hx, hy, beq_false_of_ne h.2.1.1.1, List.idxOf_cons]
  omega

omit [BEq V] [LawfulBEq V] in
/-- Permuting each block permutes the flattened list. -/
lemma flatten_map_perm {f : List V → List V} {ts : List (List V)}
    (hf : ∀ b ∈ ts, (f b).Perm b) : (ts.map f).flatten.Perm ts.flatten := by
  induction ts with
  | nil => simp
  | cons b ts ih =>
    simpa using (hf b (by simp)).append (ih fun c hc => hf c (by simp [hc]))

variable [Finite V] {σ : Equiv.Perm V}

/-- A traversal that ends with `u`, `σ u` and in which `x`, `σ x` are adjacent for `x` in `xs`. -/
lemma exists_isTraversal_pairs {u : V} (hu : σ u ≠ u) {xs : List V} (huxs : σ u ∉ xs)
    (hxs : ∀ x ∈ xs, σ x ∉ xs) :
    ∃ ts, IsTraversal σ ts ∧ (∃ l, ts.flatten = l ++ [u, σ u]) ∧
      ∀ x ∈ xs, ts.flatten.idxOf (σ x) = ts.flatten.idxOf x + 1 := by
  have key : ∀ b, IsBlock σ b → ∃ l z, IsBlock σ (l ++ [z]) ∧ (l ++ [z]).Perm b ∧
      (σ u ∈ b → z = σ u) ∧ ∀ x ∈ xs, x ∈ b → x ∈ l := by
    intro b hb
    obtain ⟨z, hz, hzu, hzx⟩ : ∃ z ∈ b, (σ u ∈ b → z = σ u) ∧ ∀ x ∈ xs, x ∈ b → x ≠ z := by
      by_cases hub : σ u ∈ b
      · exact ⟨σ u, hub, fun _ => rfl, fun x hx _ e => huxs (e ▸ hx)⟩
      · by_cases hx : ∃ x ∈ xs, x ∈ b
        · obtain ⟨x, hx, hxb⟩ := hx
          exact ⟨σ x, hb.apply_mem_iff.2 hxb, fun h => absurd h hub,
            fun y hy _ e => hxs x hx (e ▸ hy)⟩
        · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hb.1
          exact ⟨a, ha, fun h => absurd h hub, fun x hx' hxb => absurd ⟨x, hx', hxb⟩ hx⟩
    obtain ⟨A, C, rfl⟩ := List.append_of_mem hz
    have hperm : ((C ++ A) ++ [z]).Perm (A ++ z :: C) := by
      rw [List.append_assoc]
      exact List.perm_append_comm.trans (by simp)
    refine ⟨C ++ A, z, ?_, hperm, hzu, fun x hx hxb => ?_⟩
    · simpa [List.append_assoc] using
        (show IsBlock σ ((A ++ [z]) ++ C) by simpa using hb).rotate_append
    · have := hperm.mem_iff.2 hxb
      simp only [List.mem_append, List.mem_singleton] at this
      exact List.mem_append.2 (this.resolve_right (hzx x hx hxb))
  have : Nonempty V := ⟨u⟩
  choose! lb zb hblk hperm hz hlb using key
  obtain ⟨ts₀, hts₀⟩ := exists_isTraversal σ
  obtain ⟨bu, hbu, hubu⟩ := List.mem_flatten.1 (hts₀.complete (σ u))
  let f := fun b => lb b ++ [zb b]
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hbu
  let ts := ((pre ++ post) ++ [bu]).map f
  have hmem : ∀ b, b ∈ (pre ++ post) ++ [bu] → IsBlock σ b := fun b hb => hts₀.isBlock b (by
    simp only [List.mem_append, List.mem_cons] at hb ⊢; tauto)
  have hfp : ts.flatten.Perm (pre ++ bu :: post).flatten :=
    (flatten_map_perm fun b hb => hperm b (hmem b hb)).trans (List.Perm.flatten (by
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left pre |>.trans (by simp)))
  have hts : IsTraversal σ ts := by
    refine ⟨fun b hb => ?_, hfp.nodup_iff.2 hts₀.nodup, fun a => hfp.mem_iff.2 (hts₀.complete a)⟩
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    exact hblk b₀ (hmem b₀ hb₀)
  refine ⟨ts, hts, ?_, fun x hx => ?_⟩
  · have hb := hblk bu (hmem bu (by simp))
    rw [hz bu (hmem bu (by simp)) hubu] at hb
    rcases List.eq_nil_or_concat (lb bu) with he | ⟨l, w, he⟩
    · obtain ⟨-, a, ha⟩ := hb
      rw [he] at ha
      obtain ⟨rfl, ha⟩ := ha
      exact absurd (σ.injective (ha : σ (σ u) = σ u)) hu
    · have hw : w = u := by
        obtain ⟨-, a, ha⟩ := hb
        rw [he, List.concat_eq_append, List.append_assoc, isPath_append] at ha
        obtain ⟨c, -, rfl, hc, -⟩ := ha
        exact (σ.injective hc).symm
      refine ⟨((pre ++ post).map f).flatten ++ l, ?_⟩
      simp [ts, f, he, hw, hz bu (hmem bu (by simp)) hubu]
  · obtain ⟨b, hb, hxb⟩ := List.mem_flatten.1 (hfp.mem_iff.2 (hts₀.complete x))
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    have hblk₀ := hblk b₀ (hmem b₀ hb₀)
    obtain ⟨A, C, hA⟩ := List.append_of_mem
      (hlb b₀ (hmem b₀ hb₀) x hx ((hperm b₀ (hmem b₀ hb₀)).mem_iff.1 hxb))
    obtain ⟨C', hC'⟩ : ∃ C', f b₀ = A ++ x :: σ x :: C' := by
      obtain ⟨-, a, ha⟩ := hblk₀
      rw [hA, List.append_assoc, isPath_append] at ha
      obtain ⟨c, -, rfl, hc⟩ := ha
      cases C with
      | nil => exact ⟨[], by simp [f, hA, (show zb b₀ = σ x from hc.1)]⟩
      | cons d C => exact ⟨C ++ [zb b₀], by simp [f, hA, (show d = σ x from hc.1)]⟩
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hb
    have hflat : ts.flatten = (P.flatten ++ A) ++ x :: σ x :: (C' ++ Q.flatten) := by
      have hPQ' : ts = P ++ f b₀ :: Q := hPQ
      rw [hPQ', List.flatten_append, List.flatten_cons, hC']
      simp
    rw [hflat]
    exact idxOf_succ_of_nodup (hflat ▸ hts.nodup)

end Lists

/-- The exchange of the two visits of each of the three strands of a triangle. -/
def slidePerm (p q r : X) (o : X → Bool) : Equiv.Perm (X × Bool) :=
  Equiv.swap (p, o p) (q, o q) * Equiv.swap (p, !o p) (r, o r) *
    Equiv.swap (q, !o q) (r, !o r)

variable {p q r : X} {o : X → Bool} {σ σ' : Equiv.Perm (X × Bool)}

section

variable (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)

include hpq hqr hrp

/-- The slide exchanges the two visits of each of the three strands. -/
lemma slidePerm_apply :
    slidePerm p q r o (p, o p) = (q, o q) ∧ slidePerm p q r o (q, o q) = (p, o p) ∧
    slidePerm p q r o (p, !o p) = (r, o r) ∧ slidePerm p q r o (r, o r) = (p, !o p) ∧
    slidePerm p q r o (q, !o q) = (r, !o r) ∧ slidePerm p q r o (r, !o r) = (q, !o q) := by
  simp [slidePerm, Equiv.swap_apply_def, hpq, hqr, hrp, hpq.symm, hqr.symm, hrp.symm]

/-- The slide is an involution. -/
lemma slidePerm_slidePerm (a : X × Bool) : slidePerm p q r o (slidePerm p q r o a) = a := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := slidePerm_apply (o := o) hpq hqr hrp
  obtain ⟨x, c⟩ := a
  by_cases hx : x = p ∨ x = q ∨ x = r
  · rcases hx with rfl | rfl | rfl <;> rcases Bool.eq_or_eq_not c (o x) with rfl | rfl <;>
      simp [h₁, h₂, h₃, h₄, h₅, h₆]
  · simp only [not_or] at hx
    simp [slidePerm, Equiv.swap_apply_def, hx.1, hx.2.1, hx.2.2]

end

/-- The slide fixes the visits away from the triangle. -/
lemma slidePerm_of_notMem {a : X × Bool} (h : a.1 ∉ ({p, q, r} : Finset X)) :
    slidePerm p q r o a = a := by
  obtain ⟨x, c⟩ := a
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [slidePerm, Equiv.swap_apply_def, h.1, h.2.1, h.2.2]

/-- The ascending pattern puts the later visit above. -/
lemma ascendingPattern_eq {l : List (X × Bool)} {x : X} {b : Bool}
    (h : l.idxOf (x, !b) < l.idxOf (x, b)) : ascendingPattern l x = b := by
  cases b <;> simp [ascendingPattern] <;> simp at h <;> omega

variable [Finite X] {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R} {S : Finset X}

/-- A rerouting near `p`, `q`, `r` that exchanges the two upper visits of the top strand keeps
the value when `r` is a marker. -/
lemma IsSkeinFunction.eq_of_isReroute_top (hF : IsSkeinFunction v z g n F) (hpq : p ≠ q)
    {φ : X × Bool → List (X × Bool)} {h : X × Bool → X × Bool}
    (hre : IsReroute σ σ' {p, q, r} φ h) (hS : IsFlat σ S) (hS' : IsFlat σ' S) (hn : S.card ≤ n)
    (hr : r ∉ S) (hTp : φ (p, o p) = [(q, o q)]) (hTq : φ (q, o q) = [(p, o p)])
    (hφ : ∀ a, ((φ a).map Prod.fst).Nodup)
    (hT : σ (p, o p) = (q, o q) ∨ σ (q, o q) = (p, o p)) (o' : X → Bool)
    (hop : o' p = o p) (hoq : o' q = o q) : F σ S o' = F σ' S o' := by
  refine hF.eq_of_isReroute hre hS hS' hn o' fun τ τ' T hτ hTf hTf' hTn hag hmem => ?_
  have hagT : τ (p, o p) = σ (p, o p) ∧ τ (q, o q) = σ (q, o q) :=
    ⟨hag _ (by simp), hag _ (by simp)⟩
  obtain ⟨ts, hts, l, hl, hl'⟩ : ∃ ts, IsTraversal τ ts ∧ ∃ l l', ts.flatten = l ++ l' ∧
      l'.Perm [(p, o p), (q, o q)] := by
    rcases hT with hT | hT
    · obtain ⟨ts, hts, ⟨l, hl⟩, -⟩ := exists_isTraversal_pairs (σ := τ) (u := (p, o p))
        (by rw [hagT.1, hT]; simp [hpq.symm]) (xs := []) (by simp) (by simp)
      rw [hagT.1, hT] at hl
      exact ⟨ts, hts, l, _, hl, List.Perm.refl _⟩
    · obtain ⟨ts, hts, ⟨l, hl⟩, -⟩ := exists_isTraversal_pairs (σ := τ) (u := (q, o q))
        (by rw [hagT.2, hT]; simp [hpq]) (xs := []) (by simp) (by simp)
      rw [hagT.2, hT] at hl
      exact ⟨ts, hts, l, _, hl, List.Perm.swap _ _ _⟩
  obtain ⟨hl, hl'⟩ := hl'
  have hl₀ : ∀ a ∈ l, a ≠ (p, o p) ∧ a ≠ (q, o q) := fun a ha => by
    have hd := (List.nodup_append.1 (hl ▸ hts.nodup)).2.2 a ha
    exact ⟨hd _ (hl'.mem_iff.2 (by simp)), hd _ (hl'.mem_iff.2 (by simp))⟩
  have hidx : ∀ a, (a = (p, o p) ∨ a = (q, o q)) → ∀ b, b ≠ (p, o p) → b ≠ (q, o q) →
      ts.flatten.idxOf b < ts.flatten.idxOf a := by
    intro a ha b hb hb'
    have hbl : b ∈ l := by
      have := hts.complete b
      rw [hl, List.mem_append] at this
      exact this.resolve_right fun hm => by simpa [hb, hb'] using hl'.mem_iff.1 hm
    have hal : a ∉ l := fun hm => by
      rcases ha with rfl | rfl
      · exact (hl₀ _ hm).1 rfl
      · exact (hl₀ _ hm).2 rfl
    rw [hl, List.idxOf_append_of_mem hbl, List.idxOf_append_of_notMem hal]
    have := List.idxOf_lt_length_of_mem hbl
    omega
  set a := ascendingPattern ts.flatten
  have hap : a p = o p := ascendingPattern_eq (hidx _ (Or.inl rfl) _ (by simp) (by simp [hpq]))
  have haq : a q = o q :=
    ascendingPattern_eq (hidx _ (Or.inr rfl) _ (by simp [hpq.symm]) (by simp))
  have hord : ts.flatten.Pairwise fun u w =>
      (u = (p, o p) ∨ u = (q, o q)) → (w = (p, o p) ∨ w = (q, o q)) := by
    rw [hl]
    refine List.pairwise_append.2 ⟨?_, ?_, fun u hu w hw _ => ?_⟩
    · exact List.Pairwise.imp_of_mem (fun {u w} hu _ _ h => absurd h (by simp [hl₀ u hu]))
        (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
    · exact List.Pairwise.imp_of_mem
        (fun {u w} _ hw _ _ => by simpa using hl'.mem_iff.1 hw)
        (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
    · simpa using hl'.mem_iff.1 hw
  have ha : IsAscending T a ts.flatten := isAscending_ascendingPattern T hts.nodup
  refine ⟨a, fun x hxT hxP => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl | rfl
    · rw [hap, hop]
    · rw [haq, hoq]
    · exact absurd ((hmem _ (by simp)).1 hxT) hr
  have ha' : IsAscending T a (ts.map (List.flatMap φ)).flatten := by
    rw [IsReroute.flatten_map_flatMap]
    refine List.pairwise_flatMap.2 ⟨fun u _ => ?_, (ha.and (hord.and hts.nodup)).imp ?_⟩
    · exact (List.pairwise_map.1 (hφ u)).imp fun hne he => absurd he hne
    rintro u w ⟨huw, hto, hne⟩ c hc d hd he hcT
    by_cases hcP : c.1 ∈ ({p, q, r} : Finset X)
    · have hsafe : (c.1 = p ∨ c.1 = q) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcP
        rcases hcP with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ((hmem _ (by simp)).1 (h ▸ hcT)) hr
      have hac : a c.1 = o c.1 := by rcases hsafe with h | h <;> simp [h, hap, haq]
      rw [hac]
      by_contra hd₂
      obtain rfl : d = (c.1, !o c.1) := Prod.ext he.symm (Bool.eq_not.2 (Ne.symm hd₂))
      have hcd : c ≠ (c.1, !o c.1) := fun e => hne (hτ.eq_of_mem u w _ hc (e ▸ hd))
      have hc' : c = (c.1, o c.1) := by
        refine Prod.ext rfl ?_
        by_contra h
        exact hcd (Prod.ext rfl (Bool.eq_not.2 h))
      have hu : u = (p, o p) ∨ u = (q, o q) := by
        rcases hsafe with h | h
        · exact Or.inr (hτ.eq_of_mem u _ c hc (by rw [hTq, hc', h]; simp))
        · exact Or.inl (hτ.eq_of_mem u _ c hc (by rw [hTp, hc', h]; simp))
      rcases hto hu with rfl | rfl
      · rw [hTp, List.mem_singleton, Prod.mk.injEq] at hd
        obtain ⟨e₁, e₂⟩ := hd
        rw [e₁] at e₂
        simp at e₂
      · rw [hTq, List.mem_singleton, Prod.mk.injEq] at hd
        obtain ⟨e₁, e₂⟩ := hd
        rw [e₁] at e₂
        simp at e₂
    · have hout : ∀ {s e : X × Bool}, e ∈ φ s → e.1 ∉ ({p, q, r} : Finset X) → e = s := by
        intro s e hes heP
        by_cases hsP : s.1 ∈ ({p, q, r} : Finset X)
        · exact absurd (hτ.fst_mem s hsP e hes) heP
        · rwa [(hτ.eq_of_notMem s hsP).1, List.mem_singleton] at hes
      obtain rfl := hout hc hcP
      obtain rfl := hout hd (he ▸ hcP)
      exact huw he hcT
  rw [hF.value τ T ts a hTf hTn hts ha, hF.value τ' T _ a hTf' hTn (hτ.isTraversal hts) ha',
    hτ.numCycles_eq]

variable (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)

include hpq hqr hrp

/-- The two sides of a slide have the same value after a smoothing at `r`, when the middle strand
runs from `p` to `r`. -/
lemma IsSkeinFunction.eq_smooth_slide_aux (hF : IsSkeinFunction v z g n F)
    (hconj : ∀ a, σ' (slidePerm p q r o a) = slidePerm p q r o (σ a)) (hS : IsFlat σ S)
    (hS' : IsFlat σ' S) (hn : S.card ≤ n) (hr : r ∈ S)
    (hT : σ (p, o p) = (q, o q) ∨ σ (q, o q) = (p, o p)) (hM : σ (p, !o p) = (r, o r))
    (hB : σ (q, !o q) = (r, !o r) ∨ σ (r, !o r) = (q, !o q)) (o' : X → Bool)
    (hop : o' p = o p) (hoq : o' q = o q) :
    F (smoothPerm σ r) (S.erase r) o' = F (smoothPerm σ' r) (S.erase r) o' := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := slidePerm_apply (o := o) hpq hqr hrp
  set π := slidePerm p q r o with hπ
  have hT' : smoothPerm σ r (p, o p) = (q, o q) ∨ smoothPerm σ r (q, o q) = (p, o p) := by
    rwa [smoothPerm_apply_of_ne (v := (p, o p)) hrp.symm,
      smoothPerm_apply_of_ne (v := (q, o q)) hqr]
  have hfix : ∀ a : X × Bool, a.1 ∉ ({p, q, r} : Finset X) → π a = a := fun a ha =>
    slidePerm_of_notMem ha
  have hin : ∀ a : X × Bool, a.1 ∈ ({p, q, r} : Finset X) → (π a).1 ∈ ({p, q, r} : Finset X) :=
    fun a ha => by
      by_contra hc
      exact hc (by rwa [π.injective (hfix _ hc)])
  rcases hB with hB | hB
  · let ρ := Equiv.swap ((p, !o p) : X × Bool) (q, !o q) * π
    have hρfix : ∀ a : X × Bool, a.1 ∉ ({p, q, r} : Finset X) → ρ a = a := fun a ha => by
      have e : π a = a := hfix a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      obtain ⟨x, c⟩ := a
      simp [ρ, e, Equiv.swap_apply_def, ha.1, ha.2.1]
    have hρconj : ∀ a, smoothPerm σ' r (ρ a) = ρ (smoothPerm σ r a) := by
      intro a
      have hsw : ∀ b, Equiv.swap (r, o r) (r, !o r) b = Equiv.swap (r, false) (r, true) b := by
        intro b; cases o r <;> simp [Equiv.swap_comm (r, true)]
      have hπsw : ∀ b, π (Equiv.swap (p, !o p) (q, !o q) b) =
          Equiv.swap (r, o r) (r, !o r) (π b) := fun b => by
        rw [← h₃, ← h₅]; exact π.injective.map_swap _ _ _
      have hσsw : ∀ b, σ (Equiv.swap (p, !o p) (q, !o q) b) =
          Equiv.swap (r, o r) (r, !o r) (σ b) := fun b => by
        rw [← hM, ← hB]; exact σ.injective.map_swap _ _ _
      have hππ : ∀ b, π (π b) = b := slidePerm_slidePerm hpq hqr hrp
      have hsw₂ : ∀ b, Equiv.swap (p, !o p) (q, !o q) (π b) =
          π (Equiv.swap (r, o r) (r, !o r) b) := fun b => by
        apply π.injective
        rw [hπsw, hππ, hππ]
      simp only [smoothPerm, Equiv.Perm.mul_apply, ρ, ← hsw]
      rw [hsw₂, ← hπsw, hconj, hσsw, ← hsw₂]
    refine hF.eq_of_isReroute_top hpq (IsReroute.of_conj ρ hρfix hρconj) (hS.smooth hr)
      (hS'.smooth hr) (Finset.card_erase_le.trans hn) (by simp) ?_ ?_ (fun a => by simp) hT' o'
      hop hoq
    · simp [ρ, h₁, Equiv.swap_apply_def, hpq.symm]
    · simp [ρ, h₂, Equiv.swap_apply_def, hpq]
  · let φ : X × Bool → List (X × Bool) := fun a =>
      if a = (p, !o p) ∨ a = (q, !o q) then []
      else if a = (r, !o r) then [(q, !o q), (r, !o r), (p, !o p)]
      else if a = (r, o r) then [(r, o r)] else [π a]
    let h : X × Bool → X × Bool := fun a =>
      if a = (r, o r) then (r, o r) else if a = (q, !o q) then π (σ a) else π a
    have hh : ∀ a, a ≠ (r, o r) → a ≠ (q, !o q) → h a = π a := fun a e₁ e₂ => by
      simp [h, e₁, e₂]
    have hne₁ : ∀ a, a ≠ (p, !o p) → σ a ≠ (r, o r) := fun a ha e =>
      ha (σ.injective (e.trans hM.symm))
    have hne₂ : ∀ a, a ≠ (r, !o r) → σ a ≠ (q, !o q) := fun a ha e =>
      ha (σ.injective (e.trans hB.symm))
    have hgen : ∀ a, a ≠ (p, !o p) → a ≠ (r, !o r) → h (σ a) = π (σ a) := fun a e₁ e₂ =>
      hh _ (hne₁ a e₁) (hne₂ a e₂)
    have e₁ : smoothPerm σ' r (q, !o q) = (r, !o r) := by
      rw [smoothPerm_apply_of_ne (v := (q, !o q)) hqr]
      conv_lhs => rw [← h₆]
      rw [hconj, hB, h₅]
    have e₂ : smoothPerm σ' r (r, !o r) = (p, !o p) := by
      rw [smoothPerm_apply_visit, Bool.not_not]
      conv_lhs => rw [← h₃]
      rw [hconj, hM, h₄]
    have e₃ : smoothPerm σ' r (p, !o p) = π (σ (r, o r)) := by
      rw [smoothPerm_apply_of_ne (v := (p, !o p)) hrp.symm]
      conv_lhs => rw [← h₄]
      rw [hconj]
    have e₄ : smoothPerm σ' r (r, o r) = π (σ (q, !o q)) := by
      rw [smoothPerm_apply_visit]
      conv_lhs => rw [← h₅]
      rw [hconj]
    have hpath : ∀ a, IsPath (smoothPerm σ' r) (h a) (φ a) (h (smoothPerm σ r a)) := by
      intro a
      rcases eq_or_ne a (p, !o p) with rfl | ha₁
      · rw [smoothPerm_apply_of_ne hrp.symm, hM]
        simp [φ, h, h₃, IsPath, hpq]
      rcases eq_or_ne a (q, !o q) with rfl | ha₂
      · rw [smoothPerm_apply_of_ne hqr, hgen _ ha₁ (by simp [hqr])]
        simp [φ, h, IsPath, hqr]
      rcases eq_or_ne a (r, !o r) with rfl | ha₃
      · rw [smoothPerm_apply_visit, Bool.not_not, hgen _ (by simp [hrp]) (by simp)]
        simp only [φ, ha₁, ha₂, or_self, if_false, if_true, hh _ (by simp) ha₂, h₆]
        exact ⟨rfl, e₁.symm, e₁ ▸ e₂.symm, by rw [e₁, e₂, e₃]; rfl⟩
      rcases eq_or_ne a (r, o r) with rfl | ha₄
      · rw [smoothPerm_apply_visit, hB]
        simp only [φ, ha₁, ha₂, ha₃, or_self, if_false, if_true]
        exact ⟨by simp [h], by simpa [IsPath, h, hqr] using e₄⟩
      simp only [φ, ha₁, ha₂, ha₃, ha₄, or_self, if_false, hh a ha₄ ha₂]
      refine ⟨rfl, ?_⟩
      have har : a.1 ≠ r := fun e => by
        obtain ⟨x, c⟩ := a
        obtain rfl : x = r := e
        rcases Bool.eq_or_eq_not c (o x) with rfl | rfl
        · exact ha₄ rfl
        · exact ha₃ rfl
      have hπr : (π a).1 ≠ r := fun e => by
        obtain ⟨x, c⟩ := a
        have hππ := slidePerm_slidePerm (o := o) hpq hqr hrp (x, c)
        rw [← hπ] at hππ
        rcases Bool.eq_or_eq_not (π (x, c)).2 (o r) with e' | e'
        · rw [show π (x, c) = (r, o r) from Prod.ext e e', h₄] at hππ
          exact ha₁ hππ.symm
        · rw [show π (x, c) = (r, !o r) from Prod.ext e e', h₆] at hππ
          exact ha₂ hππ.symm
      rw [smoothPerm_apply_of_ne har, hgen a ha₁ ha₃, ← hconj]
      exact (smoothPerm_apply_of_ne hπr :)
    have hre : IsReroute (smoothPerm σ r) (smoothPerm σ' r) {p, q, r} φ h := by
      refine ⟨hpath, fun a ha => ?_, fun a ha b hb => ?_, fun a => ?_, fun a a' b hb hb' => ?_,
        fun b => ?_, fun a => ?_⟩
      · have e : π a = a := hfix a ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have hne : ∀ x c, x ∈ [p, q, r] → a ≠ (x, c) := by
          rintro x c hx rfl; simp_all
        simp [φ, h, e, hne p _ (by simp), hne q _ (by simp), hne r _ (by simp)]
      · simp only [φ] at hb
        split_ifs at hb with e₁ e₂ e₃
        · simp at hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> simp
        · obtain rfl : b = (r, o r) := by simpa using hb
          simp
        · obtain rfl : b = π a := by simpa using hb
          exact hin a ha
      · simp only [φ]
        split_ifs <;> simp [hpq.symm, hqr, hrp]
      · have key : ∀ c, b ∈ φ c → c = if b = (q, !o q) ∨ b = (r, !o r) ∨ b = (p, !o p) then
            (r, !o r) else if b = (r, o r) then (r, o r) else π b := by
          intro c hc
          simp only [φ] at hc
          split_ifs at hc with e₁ e₂ e₃
          · simp at hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rw [if_pos hc]; exact e₂
          · obtain rfl : b = (r, o r) := by simpa using hc
            simp [e₃, hrp]
            exact fun hh => absurd hh (by simp [hqr.symm])
          · obtain rfl : b = π c := by simpa using hc
            have hππ := slidePerm_slidePerm (o := o) hpq hqr hrp c
            rw [← hπ] at hππ
            have hb₁ : ∀ w, π c = w → c = π w := fun w e => by rw [← e, hππ]
            simp only [not_or] at e₁
            rw [if_neg, if_neg, hππ]
            · exact fun e => e₁.1 ((hb₁ _ e).trans h₄)
            · rintro (e | e | e)
              · exact e₂ ((hb₁ _ e).trans h₅)
              · exact e₁.2 ((hb₁ _ e).trans h₆)
              · exact e₃ ((hb₁ _ e).trans h₃)
        exact (key a hb).trans (key a' hb').symm
      · refine ⟨if b = (q, !o q) ∨ b = (r, !o r) ∨ b = (p, !o p) then (r, !o r)
          else if b = (r, o r) then (r, o r) else π b, ?_⟩
        have hππ := slidePerm_slidePerm (o := o) hpq hqr hrp b
        rw [← hπ] at hππ
        split_ifs with e₁ e₂
        · simpa [φ, hrp, hqr.symm] using e₁
        · simp [φ, e₂, hrp, hqr.symm]
        · simp only [not_or] at e₁
          have hb₁ : ∀ w, π b = w → b = π w := fun w e => by rw [← e, hππ]
          have f₁ : π b ≠ (p, !o p) := fun e => e₂ ((hb₁ _ e).trans h₃)
          have f₂ : π b ≠ (q, !o q) := fun e => e₁.2.1 ((hb₁ _ e).trans h₅)
          have f₃ : π b ≠ (r, !o r) := fun e => e₁.1 ((hb₁ _ e).trans h₆)
          have f₄ : π b ≠ (r, o r) := fun e => e₁.2.2 ((hb₁ _ e).trans h₄)
          simp [φ, f₁, f₂, f₃, f₄, hππ]
      · by_cases ha : a = (p, !o p)
        · subst ha
          rw [smoothPerm_apply_of_ne (v := (p, !o p)) hrp.symm, hM]
          exact Or.inr (Or.inl (by simp [φ, hrp, hqr.symm]))
        by_cases ha' : a = (q, !o q)
        · subst ha'
          rw [smoothPerm_apply_of_ne (v := (q, !o q)) hqr]
          by_cases hb : σ (q, !o q) = (p, !o p)
          · rw [hb, smoothPerm_apply_of_ne (v := (p, !o p)) hrp.symm, hM]
            exact Or.inr (Or.inr (by simp [φ, hrp, hqr.symm]))
          · refine Or.inr (Or.inl ?_)
            have := hne₂ (q, !o q) (by simp [hqr])
            simp only [φ, hb, this, or_self, if_false]
            split_ifs <;> simp
        · refine Or.inl ?_
          simp only [φ, ha, ha', or_self, if_false]
          split_ifs <;> simp
    refine hF.eq_of_isReroute_top hpq hre (hS.smooth hr) (hS'.smooth hr)
      (Finset.card_erase_le.trans hn) (by simp) ?_ ?_ (fun a => ?_) hT' o' hop hoq
    · simp [φ, hpq, hrp.symm, h₁]
    · simp [φ, hpq.symm, hqr, h₂]
    · simp only [φ]
      split_ifs <;> simp [hpq.symm, hqr, hrp]

/-- A slide of a triangle keeps the value. -/
theorem IsSkeinFunction.eq_of_slide (hF : IsSkeinFunction v z g n F)
    (hconj : ∀ a, σ' (slidePerm p q r o a) = slidePerm p q r o (σ a)) (hS : IsFlat σ S)
    (hS' : IsFlat σ' S) (hn : S.card ≤ n)
    (hT : σ (p, o p) = (q, o q) ∨ σ (q, o q) = (p, o p))
    (hM : σ (p, !o p) = (r, o r) ∨ σ (r, o r) = (p, !o p))
    (hB : σ (q, !o q) = (r, !o r) ∨ σ (r, !o r) = (q, !o q)) :
    F σ S o = F σ' S o := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := slidePerm_apply (o := o) hpq hqr hrp
  set π := slidePerm p q r o with hπ
  have hfix : ∀ a : X × Bool, a.1 ∉ ({p, q, r} : Finset X) → π a = a := fun a ha =>
    slidePerm_of_notMem ha
  refine hF.eq_of_isReroute (IsReroute.of_conj π hfix hconj) hS hS' hn o
    fun τ τ' T hτ hTf hTf' hTn hag hmem => ?_
  have hc : ∀ a, τ' (π a) = π (τ a) := fun a => (hτ.isPath a).2
  have hagp : ∀ x c, x ∈ ({p, q, r} : Finset X) → τ (x, c) = σ (x, c) := fun x c hx =>
    hag (x, c) hx
  obtain ⟨ts, hts, iT, iM, iB, hlast⟩ : ∃ ts, IsTraversal τ ts ∧
      let i := fun a => ts.flatten.idxOf a
      (i (p, o p) + 1 = i (q, o q) ∨ i (q, o q) + 1 = i (p, o p)) ∧
      (i (p, !o p) + 1 = i (r, o r) ∨ i (r, o r) + 1 = i (p, !o p)) ∧
      (i (q, !o q) + 1 = i (r, !o r) ∨ i (r, !o r) + 1 = i (q, !o q)) ∧
      ∀ a, a ≠ (p, o p) → a ≠ (q, o q) → i a < i (p, o p) ∧ i a < i (q, o q) := by
    obtain ⟨u, u', hu, hu'⟩ : ∃ u u', τ u = u' ∧
        (u = (p, o p) ∧ u' = (q, o q) ∨ u = (q, o q) ∧ u' = (p, o p)) := by
      rcases hT with e | e
      · exact ⟨_, _, (hagp _ _ (by simp)).trans e, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, (hagp _ _ (by simp)).trans e, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨x, x', hx, hx'⟩ : ∃ x x', τ x = x' ∧
        (x = (p, !o p) ∧ x' = (r, o r) ∨ x = (r, o r) ∧ x' = (p, !o p)) := by
      rcases hM with e | e
      · exact ⟨_, _, (hagp _ _ (by simp)).trans e, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, (hagp _ _ (by simp)).trans e, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨y, y', hy, hy'⟩ : ∃ y y', τ y = y' ∧
        (y = (q, !o q) ∧ y' = (r, !o r) ∨ y = (r, !o r) ∧ y' = (q, !o q)) := by
      rcases hB with e | e
      · exact ⟨_, _, (hagp _ _ (by simp)).trans e, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, (hagp _ _ (by simp)).trans e, Or.inr ⟨rfl, rfl⟩⟩
    have hd : u' ≠ u ∧ u' ≠ x ∧ u' ≠ y ∧ x' ≠ x ∧ x' ≠ y ∧ y' ≠ x ∧ y' ≠ y := by
      rcases hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hpq, hqr, hrp, hpq.symm, hqr.symm, hrp.symm]
    obtain ⟨ts, hts, ⟨l, hl⟩, hadj⟩ := exists_isTraversal_pairs (σ := τ) (u := u)
      (by rw [hu]; exact hd.1) (xs := [x, y]) (by rw [hu]; simp [hd.2.1, hd.2.2.1])
      (by simp only [List.forall_mem_cons, hx, hy]; simp [hd.2.2.2])
    refine ⟨ts, hts, ?_⟩
    have jx := hadj x (by simp)
    have jy := hadj y (by simp)
    rw [hx] at jx
    rw [hy] at jy
    rw [hu] at hl
    have hnd : (l ++ [u, u']).Nodup := hl ▸ hts.nodup
    have hul : u ∉ l ∧ u' ∉ l := by
      have hd' := (List.nodup_append.1 hnd).2.2
      exact ⟨fun h => hd' _ h _ (by simp) rfl, fun h => hd' _ h _ (by simp) rfl⟩
    have ju : ts.flatten.idxOf u' = ts.flatten.idxOf u + 1 := by
      rw [hl]; exact idxOf_succ_of_nodup hnd
    have hlt : ∀ a, a ≠ u → a ≠ u' → ts.flatten.idxOf a < ts.flatten.idxOf u := fun a e e' => by
      have hal : a ∈ l := by
        have := hts.complete a
        simpa [hl, e, e'] using this
      rw [hl, List.idxOf_append_of_mem hal, List.idxOf_append_of_notMem hul.1]
      have := List.idxOf_lt_length_of_mem hal
      omega
    dsimp only
    rcases hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by omega, by omega, by omega, fun a e e' => ?_⟩ <;>
      first | (have := hlt a e e'; omega) | (have := hlt a e' e; omega)
  simp only at iT iM iB hlast
  have hts' := hτ.isTraversal hts
  have hflat : (ts.map (List.flatMap fun a => [π a])).flatten = ts.flatten.map π := by
    rw [IsReroute.flatten_map_flatMap]
    exact (List.map_eq_flatMap ..).symm
  set L := ts.flatten with hL
  set a := ascendingPattern L with ha_def
  have lp := hlast (p, !o p) (by simp) (by simp [hpq])
  have lq := hlast (q, !o q) (by simp [hpq.symm]) (by simp)
  have lr := hlast (r, o r) (by simp [hrp]) (by simp [hqr.symm])
  have lr' := hlast (r, !o r) (by simp [hrp]) (by simp [hqr.symm])
  have hinj : ∀ {u w : X × Bool}, u ≠ w → L.idxOf u ≠ L.idxOf w := fun {u w} hne he =>
    hne ((List.idxOf_inj (hts.complete u)).1 he)
  have d₁ := hinj (show ((r, o r) : X × Bool) ≠ (r, !o r) by simp)
  have d₂ := hinj (show ((p, !o p) : X × Bool) ≠ (q, !o q) by simp [hpq])
  have d₃ := hinj (show ((p, !o p) : X × Bool) ≠ (r, !o r) by simp [hrp.symm])
  have d₄ := hinj (show ((q, !o q) : X × Bool) ≠ (r, o r) by simp [hqr])
  have hap : a p = o p := ascendingPattern_eq lp.1
  have haq : a q = o q := ascendingPattern_eq lq.2
  have hidx : ∀ w, (L.map π).idxOf (π w) = L.idxOf w := idxOf_map_perm π L
  have ha' : ascendingPattern (L.map π) = a := by
    funext x
    by_cases hxP : x ∈ ({p, q, r} : Finset X)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl
      · rw [hap]
        refine ascendingPattern_eq ?_
        rw [← h₄, ← h₂, hidx, hidx]
        exact lr.2
      · rw [haq]
        refine ascendingPattern_eq ?_
        rw [← h₆, ← h₁, hidx, hidx]
        exact lr'.1
      · rcases lt_or_gt_of_ne d₁ with hlt | hlt
        · rw [ha_def, ascendingPattern_eq (l := L) (x := x) (b := !o x) (by simpa using hlt)]
          refine ascendingPattern_eq ?_
          rw [Bool.not_not, ← h₃, ← h₅, hidx, hidx]
          omega
        · rw [ha_def, ascendingPattern_eq (l := L) (x := x) (b := o x) hlt]
          refine ascendingPattern_eq ?_
          rw [← h₃, ← h₅, hidx, hidx]
          omega
    · have e : ∀ c, π (x, c) = (x, c) := fun c => hfix (x, c) hxP
      simp only [ha_def, ascendingPattern]
      rw [← e false, ← e true, hidx, hidx, e, e]
  have hval : F τ T a = F τ' T a := by
    rw [hF.value τ T ts a hTf hTn hts (isAscending_ascendingPattern T hts.nodup),
      hF.value τ' T _ a hTf' hTn hts' (hflat ▸ ha' ▸ isAscending_ascendingPattern T
        (hts.nodup.map π.injective)), hτ.numCycles_eq]
  by_cases hr : r ∈ T → a r = o r
  · refine ⟨a, fun x hxT hxP => ?_, hval⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl | rfl
    exacts [hap, haq, hr hxT]
  push Not at hr
  obtain ⟨hrT, hne⟩ := hr
  refine ⟨switchAt a r, fun x _ hxP => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl | rfl
    · rw [switchAt_apply_of_ne hrp.symm, hap]
    · rw [switchAt_apply_of_ne hqr, haq]
    · rw [switchAt_apply_self]
      exact (Bool.eq_not.2 (Ne.symm hne)).symm
  refine eq_of_solvesSkein (U := T) (M := {r}) (by simpa using hrT) (hF.skein τ T hTf hTn)
    (hF.skein τ' T hTf' hTn) (hF.dependsOn τ T hTf hTn) (hF.dependsOn τ' T hTf' hTn) (o := a)
    (fun x hx pp hpp _ => ?_) hval fun y _ hy => switchAt_apply_of_ne (by simpa using hy)
  obtain rfl : x = r := by simpa using hx
  simp only [smoothTerm]
  congr 1
  have hcard := Finset.card_erase_le.trans (a := (T.erase x).card) hTn
  have hop : ∀ y, y ∈ T → y ≠ x → pp y = a y := fun y hy hyx => hpp y hy (by simpa using hyx)
  let o' : X → Bool := fun y => if y = p then o p else if y = q then o q else pp y
  have ho' : F (smoothPerm τ x) (T.erase x) pp = F (smoothPerm τ x) (T.erase x) o' ∧
      F (smoothPerm τ' x) (T.erase x) pp = F (smoothPerm τ' x) (T.erase x) o' := by
    have : ∀ y ∈ (T.erase x : Set X), pp y = o' y := fun y hy => by
      obtain ⟨hyx, hyT⟩ := Finset.mem_erase.1 hy
      simp only [o']
      split_ifs with e e'
      · subst e; rw [hop _ hyT hyx, hap]
      · subst e'; rw [hop _ hyT hyx, haq]
      · rfl
    exact ⟨hF.dependsOn _ _ (hTf.smooth hrT) (Finset.card_erase_le.trans hTn) this,
      hF.dependsOn _ _ (hTf'.smooth hrT) (Finset.card_erase_le.trans hTn) this⟩
  rw [ho'.1, ho'.2]
  have hopp : o' p = o p := by simp [o']
  have hoqq : o' q = o q := by simp [o', hpq.symm]
  have hT₁ : τ (p, o p) = (q, o q) ∨ τ (q, o q) = (p, o p) := by
    rwa [hagp _ _ (by simp), hagp _ _ (by simp)]
  have hB₁ : τ (q, !o q) = (x, !o x) ∨ τ (x, !o x) = (q, !o q) := by
    rwa [hagp _ _ (by simp), hagp _ _ (by simp)]
  rcases hM with hM | hM
  · exact hF.eq_smooth_slide_aux hpq hqr hrp hc hTf hTf' hTn hrT hT₁
      ((hagp _ _ (by simp)).trans hM) hB₁ o' hopp hoqq
  · have hM₁ : τ (x, o x) = (p, !o p) := (hagp _ _ (by simp)).trans hM
    have hππ : ∀ w, π (π w) = w := slidePerm_slidePerm hpq hqr hrp
    refine (hF.eq_smooth_slide_aux hpq hqr hrp (σ := τ') (σ' := τ) (fun w => ?_) hTf' hTf hTn hrT
      ?_ ?_ ?_ o' hopp hoqq).symm
    · rw [← hπ, ← hππ (τ (π w)), ← hc, hππ]
    · rcases hT₁ with e | e
      · exact Or.inr (by rw [← h₁, hc, e, h₂])
      · exact Or.inl (by rw [← h₂, hc, e, h₁])
    · rw [← h₄, hc, hM₁, h₃]
    · rcases hB₁ with e | e
      · exact Or.inr (by rw [← h₅, hc, e, h₆])
      · exact Or.inl (by rw [← h₆, hc, e, h₅])

end SkeinState

end Canon
