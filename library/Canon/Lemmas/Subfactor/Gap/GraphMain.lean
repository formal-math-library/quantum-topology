import Canon.Lemmas.Subfactor.Gap.ForkCases
import Canon.Lemmas.Subfactor.Gap.ForkExists
import Canon.Lemmas.Subfactor.Gap.ForkThree
import Canon.Lemmas.Subfactor.Gap.Partition

/-!
# The graph half of the index gap

Three weighted graded graphs with the same eigenvalue `d`, `4 < d² < (5 + √13) / 2`, that are
linked as the principal graphs of a standard λ-lattice, of its dual and of the dual of its dual
(`Subfactor.Gap.DimLink`, `Subfactor.Gap.TpoLink`): if the first is a chain up to depth `2`, it
is a chain up to every depth (`Subfactor.Gap.isChain_of_links`).

At the first depth where the first graph stops being a chain, all three graphs fork
(`Subfactor.Gap.WGraph.IsGraded.exists_isFork`, `Subfactor.Gap.DimLink.isChain_succ_iff`). A fork
one of whose branches has no child contradicts the triple point obstruction against the next
graph (`Subfactor.Gap.TpoLink.false_of_up_eq_zero`); a fork both of whose branches have children
has one child on each side, and the obstruction then makes a branch of the next graph childless
(`Subfactor.Gap.TpoLink.false_of_isFork`).
-/

namespace Subfactor.Gap

variable {V₁ V₂ V₃ : Type*}

section Assembly

variable {G₁ : WGraph V₁} {G₂ : WGraph V₂} {G₃ : WGraph V₃} {d : ℝ}

/-- A fork one of whose branches is a leaf contradicts the triple point obstruction against a
second graph with a fork at the same depth. -/
theorem TpoLink.false_of_up_eq_zero (ht : TpoLink G₁ G₂ d) (h₁ : G₁.IsGraded d)
    (h₂ : G₂.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2) {n : ℕ}
    {c₁ : ℕ → V₁} {c₂ : ℕ → V₂} {P Q : V₁} {P' Q' : V₂} (hf₁ : G₁.IsFork n c₁ P Q)
    (hf₂ : G₂.IsFork n c₂ P' Q') (hup : G₁.up P = 0) : False := by
  classical
  have hmf : ∀ y, G₁.depth y = n + 3 → G₁.adj P y + G₁.adj Q y = 1 := fun y hy =>
    hf₁.adj_add_adj h₁ hd0 hd hd' hy
  obtain ⟨M, hMsub, ⟨y₁, hy₁, hy₁M⟩, ⟨y₂, hy₂, hy₂M⟩, hP', hQ'⟩ :=
    ht.exists_part h₁ h₂ hf₁ hf₂ hmf
  have hPz : ∀ y, G₁.depth y = n + 3 → G₁.adj P y = 0 := by
    intro y hy
    refine (h₁.up_eq_zero_iff P).1 hup y ?_
    rw [hy, hf₁.depth_left]
  have hd₁ := h₁.mem_level.1 hy₁
  have hd₂ := h₁.mem_level.1 hy₂
  have hy₁M' : y₁ ∉ M := fun hm => hy₁M.1 hm (hPz y₁ hd₁)
  have hQ₂ : G₁.adj Q y₂ ≠ 0 := by
    have := hmf y₂ hd₂
    rw [hPz y₂ hd₂] at this
    omega
  have hQ₁ : G₁.adj Q y₁ ≠ 0 := by
    have := hmf y₁ hd₁
    rw [hPz y₁ hd₁] at this
    omega
  have hy₂M' : y₂ ∈ M := hy₂M.2 hQ₂
  have hne : y₁ ≠ y₂ := fun hh => hy₁M' (hh ▸ hy₂M')
  rcases n with _ | _ | m
  · exact hf₁.false_of_up_eq_zero_two h₁ hd0 hd hd' hmf hup
      (Finset.one_lt_card.2 ⟨y₁, hy₁, y₂, hy₂, hne⟩)
  · exact hf₁.false_of_up_eq_zero_three hf₂ h₁ h₂ hd0 hd hd' hmf hup hMsub ⟨y₂, hy₂M'⟩
      ⟨y₁, Finset.mem_sdiff.2 ⟨hy₁, hy₁M'⟩⟩ hP' hQ'
  · have := hf₁.nonneg_of_two_children h₁ hd0 hd hd₁ hd₂ hQ₁ hQ₂ hne
    have := sq_sub_five_mul_add_three_neg hd hd'
    linarith

/-- Three graphs linked by the triple point obstruction cannot fork at the same depth. -/
theorem TpoLink.false_of_isFork (ht₁₂ : TpoLink G₁ G₂ d) (ht₂₃ : TpoLink G₂ G₃ d)
    (h₁ : G₁.IsGraded d) (h₂ : G₂.IsGraded d) (h₃ : G₃.IsGraded d) (hd0 : 0 < d)
    (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2) {n : ℕ} {c₁ : ℕ → V₁} {c₂ : ℕ → V₂}
    {c₃ : ℕ → V₃} {P Q : V₁} {P' Q' : V₂} {P'' Q'' : V₃} (hf₁ : G₁.IsFork n c₁ P Q)
    (hf₂ : G₂.IsFork n c₂ P' Q') (hf₃ : G₃.IsFork n c₃ P'' Q'') : False := by
  classical
  by_cases hP : G₁.up P = 0
  · exact ht₁₂.false_of_up_eq_zero h₁ h₂ hd0 hd hd' hf₁ hf₂ hP
  by_cases hQ : G₁.up Q = 0
  · exact ht₁₂.false_of_up_eq_zero h₁ h₂ hd0 hd hd' hf₁.symm hf₂ hQ
  have hmf : ∀ y, G₁.depth y = n + 3 → G₁.adj P y + G₁.adj Q y = 1 := fun y hy =>
    hf₁.adj_add_adj h₁ hd0 hd hd' hy
  obtain ⟨M, hMsub, ⟨y₁, hy₁, hy₁M⟩, ⟨y₂, hy₂, hy₂M⟩, hP', hQ'⟩ :=
    ht₁₂.exists_part h₁ h₂ hf₁ hf₂ hmf
  -- a child of each branch
  obtain ⟨z, hz, hPz⟩ : ∃ z, G₁.depth z = n + 3 ∧ G₁.adj P z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hP ((h₁.up_eq_zero_iff P).2 fun y hy => hcon y ?_)
    rw [hy, hf₁.depth_left]
  obtain ⟨y, hy, hQy⟩ : ∃ y, G₁.depth y = n + 3 ∧ G₁.adj Q y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hQ ((h₁.up_eq_zero_iff Q).2 fun y hy => hcon y ?_)
    rw [hy, hf₁.depth_right]
  have hQz : G₁.adj Q z = 0 := by
    have := hmf z hz
    omega
  have hPy : G₁.adj P y = 0 := by
    have := hmf y hy
    omega
  have hzy : z ≠ y := fun hh => hQy (hh ▸ hQz)
  -- the inequality for a branch with a child and a branch with two children
  have key : ∀ {A B : V₁} (_ : G₁.IsFork n c₁ A B) {a b b' : V₁}, G₁.depth a = n + 3 →
      G₁.depth b = n + 3 → G₁.depth b' = n + 3 → G₁.adj A a ≠ 0 → G₁.adj B b ≠ 0 →
      G₁.adj B b' ≠ 0 → b ≠ b' → False := by
    intro A B hf a b b' ha hb hb' hAa hBb hBb' hbb'
    rcases n with _ | m
    · refine hf.false_of_le_up_two h₁ hd0 hd hd' ?_ ?_
      · have := h₁.sum_le_up A {a} (by
          intro t ht
          rw [Finset.mem_singleton] at ht
          subst ht
          exact ⟨by rw [ha, hf.depth_left], hAa⟩)
        rw [Finset.sum_singleton] at this
        linarith [h₁.one_le_wt a]
      · have := h₁.sum_le_up B {b, b'} (by
          intro t ht
          rw [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact ⟨by rw [hb, hf.depth_right], hBb⟩
          · exact ⟨by rw [hb', hf.depth_right], hBb'⟩)
        rw [Finset.sum_pair hbb'] at this
        linarith [h₁.one_le_wt b, h₁.one_le_wt b']
    · have := hf.nonneg_of_children h₁ hd0 hd ha hb hb' hAa hBb hBb' hbb'
      have := sq_sub_six_mul_add_seven_neg hd hd'
      linarith
  by_cases h3 : ∃ t, G₁.depth t = n + 3 ∧ t ≠ z ∧ t ≠ y
  · obtain ⟨t, ht, htz, hty⟩ := h3
    by_cases hQt : G₁.adj Q t = 0
    · have hPt : G₁.adj P t ≠ 0 := by
        have := hmf t ht
        omega
      exact key hf₁.symm hy hz ht hQy hPz hPt htz.symm
    · exact key hf₁ hz hy ht hPz hQy hQt hty.symm
  · push Not at h3
    have hlev : ∀ t ∈ G₁.level (n + 3), t = z ∨ t = y := by
      intro t ht
      by_contra hcon
      push Not at hcon
      exact hcon.2 (h3 t (h₁.mem_level.1 ht) hcon.1)
    have hzM : z ∈ M ↔ y ∈ M := by
      rcases hlev y₁ hy₁ with rfl | rfl <;> rcases hlev y₂ hy₂ with rfl | rfl
      · exact absurd (hy₂M.1 (hy₁M.2 hPz)) (not_not.2 hQz)
      · exact ⟨fun _ => hy₂M.2 hQy, fun _ => hy₁M.2 hPz⟩
      · constructor
        · intro hm
          exact absurd (hy₂M.1 hm) (not_not.2 hQz)
        · intro hm
          exact absurd (hy₁M.1 hm) (not_not.2 hPy)
      · exact absurd (hy₁M.1 (hy₂M.2 hQy)) (not_not.2 hPy)
    by_cases hz' : z ∈ M
    · have hy' : y ∈ M := hzM.1 hz'
      have hempty : G₁.level (n + 3) \ M = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro t ht
        rcases hlev t ht with rfl | rfl
        · exact hz'
        · exact hy'
      rw [hempty, Finset.sum_empty] at hQ'
      exact ht₂₃.false_of_up_eq_zero h₂ h₃ hd0 hd hd' hf₂.symm hf₃ hQ'
    · have hy' : y ∉ M := fun hm => hz' (hzM.2 hm)
      have hempty : M = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rcases hlev t (hMsub ht) with rfl | rfl
        · exact hz' ht
        · exact hy' ht
      rw [hempty, Finset.sum_empty] at hP'
      exact ht₂₃.false_of_up_eq_zero h₂ h₃ hd0 hd hd' hf₂ hf₃ hP'

end Assembly

/-- **The graph half of the index gap.** Three weighted graded graphs with the same eigenvalue
`d`, `4 < d² < (5 + √13) / 2`, linked as the principal graphs of a standard λ-lattice, of its
dual and of the dual of its dual: if the first is a chain up to depth `2`, it is a chain up to
every depth. -/
theorem isChain_of_links (G₁ : WGraph V₁) (G₂ : WGraph V₂) (G₃ : WGraph V₃) {d : ℝ}
    (h₁ : G₁.IsGraded d) (h₂ : G₂.IsGraded d) (h₃ : G₃.IsGraded d) (hd0 : 0 < d)
    (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2) (hirr : G₁.IsChain 2)
    (hdim₁₂ : DimLink G₁ G₂) (hdim₂₃ : DimLink G₂ G₃)
    (htpo₁₂ : TpoLink G₁ G₂ d) (htpo₂₃ : TpoLink G₂ G₃ d) : ∀ n, G₁.IsChain n := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => G₁.base, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rcases n with _ | _ | m
    · exact h₁.isChain_one
    · exact hirr
    · by_contra hnot
      obtain ⟨c₁, hc₁⟩ := ih
      obtain ⟨c₂, hc₂⟩ := hdim₁₂.isChain h₁ h₂ ⟨c₁, hc₁⟩
      obtain ⟨c₃, hc₃⟩ := hdim₂₃.isChain h₂ h₃ ⟨c₂, hc₂⟩
      have hnot₂ : ¬ G₂.IsChain (m + 3) := fun h =>
        hnot ((hdim₁₂.isChain_succ_iff h₁ h₂ hc₁ hc₂).2 h)
      have hnot₃ : ¬ G₃.IsChain (m + 3) := fun h =>
        hnot₂ ((hdim₂₃.isChain_succ_iff h₂ h₃ hc₂ hc₃).2 h)
      obtain ⟨P, Q, hf₁⟩ := h₁.exists_isFork hd0 hd hd' hc₁ hnot
      obtain ⟨P', Q', hf₂⟩ := h₂.exists_isFork hd0 hd hd' hc₂ hnot₂
      obtain ⟨P'', Q'', hf₃⟩ := h₃.exists_isFork hd0 hd hd' hc₃ hnot₃
      exact htpo₁₂.false_of_isFork htpo₂₃ h₁ h₂ h₃ hd0 hd hd' hf₁ hf₂ hf₃

end Subfactor.Gap
