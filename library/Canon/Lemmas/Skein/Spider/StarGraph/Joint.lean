/-
The joints of a plane graph.
-/
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Skein.Spider.StarGraph.Basic

/-!
# The joints of a plane graph

The joint of an edge of a plane graph cut into legs can be moved to any inner point of the edge.

## Main results

* `Skein.IsStarGraph.exists_joint_at`
-/

open Set Jordan

namespace Skein.IsStarGraph

variable {Λ : Type*} {D : Set ℂ} {P : ℕ → ℂ} {N : ℕ} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- The joint of an edge is moved to another point of the edge. -/
theorem exists_joint_at (h : IsStarGraph D P N V a c f) (hP : ∀ k, P k ∉ D) {l : Λ} (hl : f l ∈ D)
    {y : ℂ} (hy : y ∈ a l) (hyc : ∀ n, c n ≠ y) :
    ∃ (a' : Λ → Set ℂ) (f' : Λ → ℂ), IsStarGraph D P N V a' c f' ∧ ⋃ n, a' n = ⋃ n, a n ∧
      f' l = y ∧ ∀ n, a' n = a n ∧ f' n = f n ∨ f n ∈ D ∧ f' n = y ∧ a' n ⊆ a l ∪ a n := by
  classical
  by_cases hyf : y = f l
  · exact ⟨a, f, h, rfl, hyf.symm, fun n => Or.inl ⟨rfl, rfl⟩⟩
  have hyD : y ∈ D := h.inner l y hy hyf
  obtain ⟨m, hml, hfm, huniq⟩ : ∃ m, m ≠ l ∧ f m = f l ∧ ∀ n, f n = f l → n = l ∨ n = m := by
    rcases h.foot l with h' | ⟨k, -, hk, -⟩
    · exact h'.2
    · exact absurd (hk ▸ hl) (hP k)
  obtain ⟨b₁, b₂, hb₁, hb₂, hun, hint⟩ := (h.isArc l).exists_split hy (hyc l).symm hyf
  have hb₁l : b₁ ⊆ a l := hun ▸ subset_union_left
  have hb₂l : b₂ ⊆ a l := hun ▸ subset_union_right
  have hcb₂ : c l ∉ b₂ := fun h' => hyc l (hint.subset ⟨hb₁.left_mem, h'⟩)
  have hfb₁ : f l ∉ b₁ := fun h' => hyf (hint.subset ⟨h', hb₂.right_mem⟩).symm
  -- two legs off the edge do not contain the new joint
  have hoff : ∀ n, n ≠ l → n ≠ m → y ∉ a n := fun n hnl hnm hyn => by
    rcases h.inter l n hnl.symm y hy hyn with e | e
    · exact hyc l e.1.symm
    · exact hyf e.1
  have hmb : IsArc (a m ∪ b₂) (c m) y := by
    refine (h.isArc m).union (hfm ▸ hb₂.symm) (Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨(h.isArc m).right_mem, hfm ▸ hb₂.right_mem⟩))
    rintro z ⟨hz, hz'⟩
    rcases h.inter m l hml z hz (hb₂l hz') with e | e
    · exact absurd (e.2 ▸ hz') hcb₂
    · exact e.1
  set a' : Λ → Set ℂ := fun n => if n = l then b₁ else if n = m then a m ∪ b₂ else a n with ha'
  set f' : Λ → ℂ := fun n => if n = l ∨ n = m then y else f n with hf'
  have hal : a' l = b₁ := if_pos rfl
  have ham : a' m = a m ∪ b₂ := by simp [ha', hml]
  have han : ∀ n, n ≠ l → n ≠ m → a' n = a n := fun n h1 h2 => by simp [ha', h1, h2]
  have hfl : f' l = y := by simp [hf']
  have hfm' : f' m = y := by simp [hf']
  have hfn : ∀ n, n ≠ l → n ≠ m → f' n = f n := fun n h1 h2 => by simp [hf', h1, h2]
  have hfn' : ∀ n, n ≠ l → n ≠ m → f' n ≠ y := fun n h1 h2 e =>
    hoff n h1 h2 (e ▸ hfn n h1 h2 ▸ (h.isArc n).right_mem)
  have hcase : ∀ {C : Λ → Prop}, C l → C m → (∀ n, n ≠ l → n ≠ m → C n) → ∀ n, C n :=
    fun {C} h1 h2 h3 n => by
      by_cases hnl : n = l
      · exact hnl ▸ h1
      by_cases hnm : n = m
      · exact hnm ▸ h2
      exact h3 n hnl hnm
  have hlD : ∀ z ∈ a l, z ∈ D := fun z hz => by
    by_cases e : z = f l
    · exact e ▸ hl
    · exact h.inner l z hz e
  have hmD : ∀ z ∈ a m, z ∈ D := fun z hz => by
    by_cases e : z = f m
    · exact e ▸ hfm ▸ hl
    · exact h.inner m z hz e
  have hlm : ∀ z ∈ a' l, z ∈ a' m → z = c l ∧ z = c m ∨ z = f' l ∧ z = f' m := by
    rw [hal, ham, hfl, hfm']
    rintro z hz (hz' | hz')
    · rcases h.inter l m hml.symm z (hb₁l hz) hz' with e | e
      · exact Or.inl e
      · exact absurd (e.1 ▸ hz) hfb₁
    · exact Or.inr ⟨hint.subset ⟨hz, hz'⟩, hint.subset ⟨hz, hz'⟩⟩
  have hln : ∀ n, n ≠ l → n ≠ m → ∀ z ∈ a' l, z ∈ a' n → z = c l ∧ z = c n := by
    intro n hnl hnm z hz hz'
    rw [hal] at hz
    rw [han n hnl hnm] at hz'
    rcases h.inter l n hnl.symm z (hb₁l hz) hz' with e | e
    · exact e
    · exact absurd (e.1 ▸ hz) hfb₁
  have hmn : ∀ n, n ≠ l → n ≠ m → ∀ z ∈ a' m, z ∈ a' n → z = c m ∧ z = c n := by
    intro n hnl hnm z hz hz'
    rw [ham] at hz
    rw [han n hnl hnm] at hz'
    rcases hz with hz | hz
    · rcases h.inter m n hnm.symm z hz hz' with e | e
      · exact e
      · exact absurd (huniq n (e.2 ▸ e.1.trans hfm)) (by tauto)
    · rcases h.inter l n hnl.symm z (hb₂l hz) hz' with e | e
      · exact absurd (e.1 ▸ hz) hcb₂
      · exact absurd (huniq n (e.2 ▸ e.1)) (by tauto)
  refine ⟨a', f', ⟨h.finite, h.subset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.centre⟩, ?_, hfl, ?_⟩
  · exact hcase (by rwa [hal, hfl]) (by rwa [ham, hfm']) fun n h1 h2 => by
      rw [han n h1 h2, hfn n h1 h2]
      exact h.isArc n
  · refine hcase (fun z hz _ => hlD z (hb₁l (hal ▸ hz))) (fun z hz _ => ?_) fun n h1 h2 => by
      rw [han n h1 h2, hfn n h1 h2]
      exact h.inner n
    rw [ham] at hz
    exact hz.elim (hmD z) fun hz => hlD z (hb₂l hz)
  · refine hcase (hcase (absurd rfl) (fun _ => hlm) fun n h1 h2 _ z hz hz' =>
      Or.inl (hln n h1 h2 z hz hz')) (hcase (fun _ z hz hz' => ?_) (absurd rfl)
      fun n h1 h2 _ z hz hz' => Or.inl (hmn n h1 h2 z hz hz')) fun n h1 h2 =>
      hcase (fun _ z hz hz' => Or.inl (hln n h1 h2 z hz' hz).symm)
        (fun _ z hz hz' => Or.inl (hmn n h1 h2 z hz' hz).symm) fun k h3 h4 => ?_
    · exact (hlm z hz' hz).imp And.symm And.symm
    · rw [han n h1 h2, han k h3 h4, hfn n h1 h2, hfn k h3 h4]
      exact h.inter n k
  · exact fun i => hcase (hfl ▸ hyc i) (hfm' ▸ hyc i) fun n h1 h2 =>
      hfn n h1 h2 ▸ h.centre_ne i n
  · have hlV : ∀ z ∈ a l, z ∈ V → z ∉ b₂ := fun z hz hzV hz' => hcb₂ (h.vertex l z hz hzV ▸ hz')
    refine hcase (fun z hz hzV => h.vertex l z (hb₁l (hal ▸ hz)) hzV) (fun z hz hzV => ?_)
      fun n h1 h2 => han n h1 h2 ▸ h.vertex n
    rw [ham] at hz
    exact hz.elim (fun hz => h.vertex m z hz hzV) fun hz => absurd hz (hlV z (hb₂l hz) hzV)
  · have hu : ∀ n, f' n = y → n = l ∨ n = m := fun n e => by
      by_contra hn
      exact hfn' n (fun e' => hn (Or.inl e')) (fun e' => hn (Or.inr e')) e
    refine hcase (Or.inl ⟨hfl ▸ hyD, m, hml, hfm'.trans hfl.symm, fun n e => hu n (e.trans hfl)⟩)
      (Or.inl ⟨hfm' ▸ hyD, l, hml.symm, hfl.trans hfm'.symm,
        fun n e => (hu n (e.trans hfm')).symm⟩) fun n h1 h2 => ?_
    have hback : ∀ k, f' k = f' n → f k = f n := fun k e => by
      have h3 : k ≠ l := fun e' => hfn' n h1 h2 (e ▸ e' ▸ hfl)
      have h4 : k ≠ m := fun e' => hfn' n h1 h2 (e ▸ e' ▸ hfm')
      rwa [hfn k h3 h4, hfn n h1 h2] at e
    rcases h.foot n with ⟨h3, k, h4, h5, h6⟩ | ⟨k, h3, h4, h5⟩
    · have h8 : k ≠ l := fun e => (huniq n (e ▸ h5).symm).elim h1 h2
      have h9 : k ≠ m := fun e => (huniq n ((e ▸ h5).symm.trans hfm)).elim h1 h2
      exact Or.inl ⟨hfn n h1 h2 ▸ h3, k, h4, by rw [hfn k h8 h9, hfn n h1 h2, h5],
        fun i e => h6 i (hback i e)⟩
    · exact Or.inr ⟨k, h3, (hfn n h1 h2).trans h4, fun i e => h5 i (hback i e)⟩
  · intro k hk
    obtain ⟨n, hn⟩ := h.place k hk
    exact ⟨n, (hfn n (fun e => hP k (hn ▸ e ▸ hl)) fun e => hP k (hn ▸ e ▸ hfm ▸ hl)).trans hn⟩
  · refine Subset.antisymm (iUnion_subset (hcase ?_ ?_ fun n h1 h2 => ?_))
      (iUnion_subset (hcase ?_ ?_ fun n h1 h2 => ?_))
    · exact hal ▸ hb₁l.trans (subset_iUnion a l)
    · exact ham ▸ union_subset (subset_iUnion a m) (hb₂l.trans (subset_iUnion a l))
    · exact han n h1 h2 ▸ subset_iUnion a n
    · rw [← hun]
      exact union_subset (hal ▸ subset_iUnion a' l)
        ((subset_union_right.trans ham.ge).trans (subset_iUnion a' m))
    · exact (subset_union_left.trans ham.ge).trans (subset_iUnion a' m)
    · exact (han n h1 h2).ge.trans (subset_iUnion a' n)
  · exact hcase (Or.inr ⟨hl, hfl, hal ▸ hb₁l.trans subset_union_left⟩)
      (Or.inr ⟨hfm ▸ hl, hfm', ham ▸ union_subset subset_union_right
        (hb₂l.trans subset_union_left)⟩) fun n h1 h2 => Or.inl ⟨han n h1 h2, hfn n h1 h2⟩

end Skein.IsStarGraph
