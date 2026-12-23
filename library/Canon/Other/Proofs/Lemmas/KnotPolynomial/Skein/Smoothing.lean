import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Traversal
import Mathlib.Tactic.Abel

/-!
# Cycles after a smoothing

How the blocks of a traversal change when a crossing is smoothed, and how blocks are completed
to traversals.
-/

namespace Canon

namespace SkeinState

variable {V : Type*} {σ τ : Equiv.Perm V}

/-- A block for `σ` is a block for a permutation that agrees with `σ` on it. -/
lemma IsBlock.congr {b : List V} (h : IsBlock σ b) (he : ∀ a ∈ b, τ a = σ a) : IsBlock τ b :=
  ⟨h.1, let ⟨v, hv⟩ := h.2; ⟨v, hv.congr he⟩⟩

/-- A union of blocks is invariant. -/
lemma mem_flatten_iff_of_isBlock {ts : List (List V)} (h : ∀ b ∈ ts, IsBlock σ b) (v : V) :
    σ v ∈ ts.flatten ↔ v ∈ ts.flatten := by
  simp only [List.mem_flatten]
  exact exists_congr fun b => and_congr_right fun hb => (h b hb).apply_mem_iff

/-- A block of a traversal may be replaced by a block with the same visits. -/
lemma IsTraversal.replace_block {pre post : List (List V)} {b b' : List V}
    (h : IsTraversal σ (pre ++ b :: post)) (hb' : IsBlock σ b') (hp : b'.Perm b) :
    IsTraversal σ (pre ++ b' :: post) := by
  have hperm : (pre ++ b' :: post).flatten.Perm (pre ++ b :: post).flatten := by
    simpa using (hp.append_right post.flatten).append_left pre.flatten
  refine ⟨fun c hc => ?_, hperm.nodup_iff.2 h.nodup, fun v => hperm.mem_iff.2 (h.complete v)⟩
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · exact h.isBlock c (by simp [hc])
  · exact hb'
  · exact h.isBlock c (by simp [hc])

variable {X : Type*} [DecidableEq X] {π : Equiv.Perm (X × Bool)} {x : X} {b : Bool}

omit [DecidableEq X] in
/-- A list with neither visit of `x` has no visit at `x`. -/
lemma fst_ne_of_notMem {l : List (X × Bool)} (h : (x, b) ∉ l) (h' : (x, !b) ∉ l) :
    ∀ a ∈ l, a.1 ≠ x := by
  rintro ⟨y, c⟩ ha rfl
  rcases Bool.eq_or_eq_not c b with rfl | rfl
  · exact h ha
  · exact h' ha

/-- A smoothing at a crossing of a component with itself splits the component. -/
lemma IsBlock.smoothPerm_self {I J : List (X × Bool)}
    (h : IsBlock π ((x, b) :: (I ++ (x, !b) :: J)))
    (hnd : ((x, b) :: (I ++ (x, !b) :: J)).Nodup) :
    IsBlock (smoothPerm π x) (I ++ [(x, !b)]) ∧ IsBlock (smoothPerm π x) (J ++ [(x, b)]) := by
  obtain ⟨-, v, rfl, hp⟩ := h
  obtain ⟨u, hI, rfl, hJ⟩ := isPath_append.1 hp
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hbI, -, hbJ⟩, hIn, ⟨hbJ', -⟩, hIJ⟩ := hnd
  have hI' : (x, !b) ∉ I := fun hm => hIJ _ hm _ (Or.inl rfl) rfl
  refine ⟨⟨by simp, π (x, b), ?_⟩, ⟨by simp, π (x, !b), ?_⟩⟩
  · exact (hI.congr fun a ha => smoothPerm_apply_of_ne (fst_ne_of_notMem hbI hI' a ha)).append
      ⟨rfl, by simp [smoothPerm_apply_visit, IsPath]⟩
  · exact (hJ.congr fun a ha => smoothPerm_apply_of_ne (fst_ne_of_notMem hbJ hbJ' a ha)).append
      ⟨rfl, by simp [smoothPerm_apply_visit, IsPath]⟩

/-- A smoothing at a crossing of two components merges them. -/
lemma IsBlock.smoothPerm_merge {A₁ A₂ B₁ B₂ : List (X × Bool)}
    (hB : IsBlock π (B₁ ++ (x, b) :: B₂)) (hA : IsBlock π (A₁ ++ (x, !b) :: A₂))
    (hnd : (B₁ ++ (x, b) :: B₂ ++ (A₁ ++ (x, !b) :: A₂)).Nodup) :
    IsBlock (smoothPerm π x) (B₁ ++ [(x, b)] ++ (A₂ ++ A₁ ++ [(x, !b)]) ++ B₂) := by
  obtain ⟨-, u, rfl, hB'⟩ := hB.rotate_append
  obtain ⟨-, u', rfl, hA'⟩ := hA.rotate_append
  have hperm : (B₁ ++ (x, b) :: B₂ ++ (A₁ ++ (x, !b) :: A₂)).Perm
      ([(x, b)] ++ [(x, !b)] ++ ((B₂ ++ B₁) ++ (A₂ ++ A₁))) := by
    simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe]
    simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    abel
  have hnd' := hperm.nodup_iff.1 hnd
  have hne : ∀ a ∈ (B₂ ++ B₁) ++ (A₂ ++ A₁), a.1 ≠ x := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd'
    exact fst_ne_of_notMem hnd'.1.2 hnd'.2.1
  have key : IsBlock (smoothPerm π x)
      ([(x, b)] ++ (A₂ ++ A₁ ++ [(x, !b)]) ++ B₂ ++ B₁) := by
    refine ⟨by simp, (x, b), ?_⟩
    have h₁ : IsPath (smoothPerm π x) (π (x, !b)) (A₂ ++ A₁) (x, !b) := hA'.congr fun a ha =>
      smoothPerm_apply_of_ne (hne a (List.mem_append_right _ ha))
    have h₂ : IsPath (smoothPerm π x) (π (x, b)) (B₂ ++ B₁) (x, b) := hB'.congr fun a ha =>
      smoothPerm_apply_of_ne (hne a (List.mem_append_left _ ha))
    have h₃ : IsPath (smoothPerm π x) (x, b) [(x, b)] (π (x, !b)) :=
      ⟨rfl, smoothPerm_apply_visit π x b⟩
    have h₄ : IsPath (smoothPerm π x) (x, !b) [(x, !b)] (π (x, b)) :=
      ⟨rfl, by simp [IsPath, smoothPerm_apply_visit]⟩
    simpa [List.append_assoc] using ((h₃.append (h₁.append h₄)).append h₂)
  simpa [List.append_assoc] using key.rotate_append (m := B₁)

/-- A traversal of the smoothed state differs only at the blocks through the crossing. -/
lemma IsTraversal.smoothPerm {pre mid mid' post : List (List (X × Bool))}
    (h : IsTraversal π (pre ++ mid ++ post)) (hx : ∀ c, (x, c) ∈ mid.flatten)
    (hmid : ∀ d ∈ mid', IsBlock (SkeinState.smoothPerm π x) d)
    (hp : mid'.flatten.Perm mid.flatten) :
    IsTraversal (SkeinState.smoothPerm π x) (pre ++ mid' ++ post) := by
  have hperm : (pre ++ mid' ++ post).flatten.Perm (pre ++ mid ++ post).flatten := by
    simpa using (hp.append_right post.flatten).append_left pre.flatten
  refine ⟨fun d hd => ?_, hperm.nodup_iff.2 h.nodup, fun v => hperm.mem_iff.2 (h.complete v)⟩
  have hnd := h.nodup
  simp only [List.flatten_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, hpm⟩, -, hmq⟩ := hnd
  have hother : d ∈ pre ∨ d ∈ post → IsBlock (SkeinState.smoothPerm π x) d := fun hd => by
    refine (h.isBlock d (by simp; tauto)).congr fun ⟨y, c⟩ ha => smoothPerm_apply_of_ne ?_
    rintro rfl
    rcases hd with hd | hd
    · exact hpm _ (List.mem_flatten.2 ⟨d, hd, ha⟩) _ (hx c) rfl
    · exact hmq _ (List.mem_append_right _ (hx c)) _ (List.mem_flatten.2 ⟨d, hd, ha⟩) rfl
  simp only [List.mem_append] at hd
  rcases hd with (hd | hd) | hd
  · exact hother (Or.inl hd)
  · exact hmid d hd
  · exact hother (Or.inr hd)

/-- Disjoint blocks can be completed to a traversal. -/
lemma exists_isTraversal_append [Finite V] {ts : List (List V)} (h : ∀ b ∈ ts, IsBlock σ b)
    (hnd : ts.flatten.Nodup) : ∃ R, IsTraversal σ (ts ++ R) := by
  obtain ⟨R, hR, hndR, hcompl⟩ := exists_blocks _ hnd (mem_flatten_iff_of_isBlock h)
  refine ⟨R, fun b hb => (List.mem_append.1 hb).elim (h b) (hR b), ?_, fun v => ?_⟩
  · simpa using hndR
  · simpa using hcompl v

end SkeinState

end Canon
