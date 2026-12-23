import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LoopSwap

/-!
# Existence of skein functions

For every commutative ring with a unit `v`, an element `z` and values `g c` such that
`z g (c + 1) = (v⁻¹ - v) g c` for positive `c`, flat states have a function that satisfies the
skein relation and takes the value `g c` on the ascending patterns of `c` components. This is the
combinatorial core of the existence of the HOMFLY-PT polynomial.
-/

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X] [Finite X] {R : Type*} [CommRing R]
  {v : Rˣ} {z : R} {g : ℕ → R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
  {σ : Equiv.Perm (X × Bool)} {S : Finset X}

omit [DecidableEq X] in
/-- Two blocks without repetitions that start at the same visit are equal. -/
lemma IsBlock.eq_of_head {b₁ b₂ l₁ l₂ : List (X × Bool)} {u : X × Bool} (h₁ : IsBlock σ b₁)
    (h₂ : IsBlock σ b₂) (n₁ : b₁.Nodup) (n₂ : b₂.Nodup) (e₁ : b₁ = u :: l₁)
    (e₂ : b₂ = u :: l₂) : b₁ = b₂ := by
  have hp : b₁.Perm b₂ := (List.perm_ext_iff_of_nodup n₁ n₂).2 fun a => by
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · exact (mem_iff_of_sameCycle (fun _ => h₂.apply_mem_iff)
        (h₁.sameCycle (v := u) (by simp [e₁]) ha)).1 (by simp [e₂])
    · exact (mem_iff_of_sameCycle (fun _ => h₁.apply_mem_iff)
        (h₂.sameCycle (v := u) (by simp [e₂]) ha)).1 (by simp [e₁])
  obtain ⟨-, v₁, hv₁⟩ := h₁
  obtain ⟨-, v₂, hv₂⟩ := h₂
  subst e₁ e₂
  obtain rfl : u = v₁ := hv₁.1
  obtain rfl : u = v₂ := hv₂.1
  rw [hv₁.eq_iterate.1, hv₂.eq_iterate.1, hp.length_eq]

variable (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)
  (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S) (hn : S.card ≤ n + 1)

include hg hF hS hn

/-- Any two adjacent components may change places. -/
lemma transports_swap {pre post : List (List (X × Bool))} {A B : List (X × Bool)}
    (hts : IsTraversal σ (pre ++ B :: A :: post)) :
    Transports v z g F σ S (pre ++ B :: A :: post) (pre ++ A :: B :: post) := by
  by_cases hA : ∀ a ∈ A, a.1 ∈ S → (a.1, !a.2) ∉ A
  · exact transports_swap_of_simple hF hS hn hts hA
  push Not at hA
  obtain ⟨⟨x, b⟩, ha, hx, hb⟩ := hA
  obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem ha
  have hmem : (x, !b) ∈ A₂ ++ A₁ := by
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    rcases hb with hb | hb | hb
    · exact Or.inr hb
    · simp at hb
    · exact Or.inl hb
  obtain ⟨L, M, hLM⟩ := List.append_of_mem hmem
  have hblock : IsBlock σ ((x, b) :: (A₂ ++ A₁)) := by
    simpa using (hts.isBlock (A₁ ++ (x, b) :: A₂) (by simp)).rotate_append
  have hperm : ((x, b) :: (A₂ ++ A₁)).Perm (A₁ ++ (x, b) :: A₂) := by
    simpa using List.perm_append_comm (l₁ := (x, b) :: A₂) (l₂ := A₁)
  have hts₁ : IsTraversal σ (pre ++ B :: ((x, b) :: (A₂ ++ A₁)) :: post) := by
    simpa using IsTraversal.replace_block (pre := pre ++ [B]) (by simpa using hts) hblock hperm
  have hts₂ : IsTraversal σ (pre ++ ((x, b) :: (A₂ ++ A₁)) :: B :: post) :=
    hts₁.perm ((List.Perm.swap _ _ _).append_left pre)
  have h₁ : Transports v z g F σ S (pre ++ B :: (A₁ ++ (x, b) :: A₂) :: post)
      (pre ++ B :: ((x, b) :: (A₂ ++ A₁)) :: post) := by
    simpa using transports_rotate_append hg hF hS hn (pre := pre ++ [B]) (post := post) (l := A₁)
      (m := (x, b) :: A₂) (by simpa using hts)
  have h₂ : Transports v z g F σ S (pre ++ B :: ((x, b) :: (A₂ ++ A₁)) :: post)
      (pre ++ ((x, b) :: (A₂ ++ A₁)) :: B :: post) := by
    rw [hLM] at hts₁ ⊢
    exact transports_swap_of_loop hF hS hn hx hts₁
  have h₃ : Transports v z g F σ S (pre ++ ((x, b) :: (A₂ ++ A₁)) :: B :: post)
      (pre ++ (A₁ ++ (x, b) :: A₂) :: B :: post) := by
    simpa using transports_rotate_append hg hF hS hn (pre := pre) (post := B :: post)
      (l := (x, b) :: A₂) (m := A₁) (by simpa using hts₂)
  exact (h₁.trans h₂ hts₁.nodup).trans h₃ hts₂.nodup

/-- A component may be moved to the front of any stretch. -/
lemma transports_move {pre t₂ : List (List (X × Bool))} {b : List (X × Bool)}
    (t₁ : List (List (X × Bool))) (hts : IsTraversal σ (pre ++ (t₁ ++ b :: t₂))) :
    Transports v z g F σ S (pre ++ (t₁ ++ b :: t₂)) (pre ++ b :: (t₁ ++ t₂)) := by
  induction t₁ generalizing pre with
  | nil => simpa using transports_refl hts
  | cons a t₁ ih =>
    have h₁ := ih (pre := pre ++ [a]) (by simpa using hts)
    have hts₁ : IsTraversal σ (pre ++ a :: b :: (t₁ ++ t₂)) :=
      hts.perm ((List.Perm.cons a List.perm_middle).append_left pre)
    simp only [List.append_assoc, List.singleton_append] at h₁
    exact h₁.trans (transports_swap hg hF hS hn hts₁) hts₁.nodup

/-- Any two traversals are joined. -/
lemma transports_all {ts ts' : List (List (X × Bool))} {pre : List (List (X × Bool))}
    (h : IsTraversal σ (pre ++ ts)) (h' : IsTraversal σ (pre ++ ts')) :
    Transports v z g F σ S (pre ++ ts) (pre ++ ts') := by
  induction ts' generalizing pre ts with
  | nil =>
    have : ts.length = 0 := by
      have := h.length_eq.trans h'.length_eq.symm; simpa using this
    rw [List.eq_nil_of_length_eq_zero this]
    exact transports_refl h'
  | cons b' ts' ih =>
    obtain ⟨u, l, rfl⟩ := List.exists_cons_of_ne_nil (h'.isBlock b' (by simp)).1
    have hu : u ∉ pre.flatten := fun hu => by
      have := h'.nodup
      simp only [List.flatten_append, List.nodup_append] at this
      exact this.2.2 u hu u (by simp) rfl
    have hu' : u ∈ ts.flatten := by
      have := h.complete u
      simp only [List.flatten_append, List.mem_append] at this
      exact this.resolve_left hu
    obtain ⟨b, hb, hub⟩ := List.mem_flatten.1 hu'
    obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hb
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hub
    have hts₁ : IsTraversal σ (pre ++ (m₁ ++ u :: m₂) :: (t₁ ++ t₂)) :=
      h.perm (List.perm_middle.append_left pre)
    have hts₂ : IsTraversal σ (pre ++ (u :: m₂ ++ m₁) :: (t₁ ++ t₂)) :=
      hts₁.replace_block (hts₁.isBlock (m₁ ++ u :: m₂) (by simp)).rotate_append
        List.perm_append_comm
    have heq : u :: m₂ ++ m₁ = u :: l := by
      refine IsBlock.eq_of_head (hts₂.isBlock _ (by simp)) (h'.isBlock _ (by simp)) ?_ ?_
        (l₁ := m₂ ++ m₁) (l₂ := l) rfl rfl
      · exact (List.nodup_flatten.1 hts₂.nodup).1 _ (by simp)
      · exact (List.nodup_flatten.1 h'.nodup).1 _ (by simp)
    have h₁ := (transports_move hg hF hS hn t₁ h).trans
      (transports_rotate_append hg hF hS hn hts₁) hts₁.nodup
    rw [heq] at h₁ hts₂
    have h₂ := ih (pre := pre ++ [u :: l]) (ts := t₁ ++ t₂) (by simpa using hts₂)
        (by simpa using h')
    simp only [List.append_assoc, List.singleton_append] at h₂
    exact h₁.trans h₂ hts₂.nodup

/-- The next level exists on each flat state. -/
lemma exists_level_succ :
    ∃ f, SolvesSkein v⁻¹ (-v) S (smoothTerm z F σ S) f ∧ DependsOn f (S : Set X) ∧
      ∀ ts o, IsTraversal σ ts → IsAscending S o ts.flatten → f o = g (numCycles σ) := by
  obtain ⟨ts₀, hts₀⟩ := exists_isTraversal σ
  obtain ⟨f, hf, hdep, hfa⟩ := exists_solvesSkein (Finset.Subset.refl S)
    (hF.isCompatible hS hn) (hF.dependsOn_smoothTerm hS hn) (ascendingPattern ts₀.flatten)
    (g (numCycles σ))
  exact ⟨f, hf, hdep, fun ts o hts ho => transports_all hg hF hS hn (pre := [])
    hts₀ hts f hf hdep _ _ (isAscending_ascendingPattern S hts₀.nodup) ho hfa⟩

omit hF hS hn in
/-- Skein functions exist at every level. -/
theorem exists_isSkeinFunction (n : ℕ) :
    ∃ F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R, IsSkeinFunction v z g n F := by
  classical
  induction n with
  | zero =>
    refine ⟨fun σ _ _ => g (numCycles σ), ⟨fun σ S _ hn x hx => ?_, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl⟩⟩
    simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at hx
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨fun σ S o => if h : IsFlat σ S ∧ n < S.card ∧ S.card ≤ n + 1 then
      (exists_level_succ hg hF h.1 h.2.2).choose o else F σ S o, ?_⟩
    have hsmall : ∀ (σ : Equiv.Perm (X × Bool)) (S : Finset X), S.card ≤ n →
        ¬ (IsFlat σ S ∧ n < S.card ∧ S.card ≤ n + 1) := fun σ S h hc => absurd hc.2.1 h.not_gt
    refine ⟨fun σ S hS hn x hx o hox => ?_, fun σ S hS hn o o' h => ?_,
      fun σ S ts o hS hn hts ho => ?_⟩
    · have hcard : (S.erase x).card ≤ n := by rw [Finset.card_erase_of_mem hx]; omega
      simp only [smoothTerm, dif_neg (hsmall _ _ hcard)]
      by_cases hc : IsFlat σ S ∧ n < S.card ∧ S.card ≤ n + 1
      · simp only [dif_pos hc]
        exact (exists_level_succ hg hF hc.1 hc.2.2).choose_spec.1 x hx o hox
      · simp only [dif_neg hc]
        exact hF.skein σ S hS (by push Not at hc; by_contra hlt; have := hc hS (by omega); omega)
          x hx o hox
    · by_cases hc : IsFlat σ S ∧ n < S.card ∧ S.card ≤ n + 1
      · simp only [dif_pos hc]
        exact (exists_level_succ hg hF hc.1 hc.2.2).choose_spec.2.1 h
      · simp only [dif_neg hc]
        exact hF.dependsOn σ S hS
          (by push Not at hc; by_contra hlt; have := hc hS (by omega); omega) h
    · by_cases hc : IsFlat σ S ∧ n < S.card ∧ S.card ≤ n + 1
      · simp only [dif_pos hc]
        exact (exists_level_succ hg hF hc.1 hc.2.2).choose_spec.2.2 ts o hts ho
      · simp only [dif_neg hc]
        exact hF.value σ S ts o hS
          (by push Not at hc; by_contra hlt; have := hc hS (by omega); omega) hts ho

end SkeinState

end Canon
