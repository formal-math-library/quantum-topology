/-
Folding a row of neighbouring edges.
-/
import Canon.Lemmas.Surface.FatGraph.NeighbourRow
import Canon.Lemmas.Surface.FatGraph.FoldRealised

/-!
# Folds of rows

When all images are single darts and the edges of a row of neighbours end at different unmarked
vertices, away from their tail, the row is folded edge by edge into one edge by a realised map.

* `Surface.FatGraph.exists_fold_row`: the fold of a row.
-/

noncomputable section

namespace Surface

namespace FatGraph

open FatMap

variable {H : FatGraph}

/-- **Folding a row of neighbours.**  All images are single darts, and the edges of the row end at
different unmarked vertices, none of them that of the tail. -/
theorem exists_fold_row : ∀ (m : ℕ) {G : FatGraph} (h : FatMap G H) (a : G.Dart),
    (∀ d, (h.word d).length = 1) → (∀ i < m, h.Adjacent ((G.σ ^ i) a)) →
    (∀ i ≤ m, ∀ j ≤ m, (G.σ ^ i) a = (G.σ ^ j) a → i = j) →
    (∀ i ≤ m, ¬ G.SameVertex a (G.τ ((G.σ ^ i) a))) →
    (∀ i ≤ m, G.τ ((G.σ ^ i) a) ∉ G.marked) →
    (∀ i ≤ m, ∀ j ≤ m, G.SameVertex (G.τ ((G.σ ^ i) a)) (G.τ ((G.σ ^ j) a)) → i = j) →
    ∃ (G₁ : FatGraph) (p : FatMap G G₁) (h' : FatMap G₁ H), h'.comp p = h ∧
      p.IsRealised ∧ (∀ e, ∃ d, e ∈ p.word d) ∧
      (∀ i ≤ m, p.base ((G.σ ^ i) a) = p.base a) ∧
      ∀ u, ¬ G.SameVertex a u → (∀ i ≤ m, ¬ G.SameVertex (G.τ ((G.σ ^ i) a)) u) →
        (p.base u ∈ G₁.marked ↔ u ∈ G.marked) ∧ G₁.σ (p.base u) = p.base (G.σ u) ∧
        ∀ w, p.base u = p.base w → u = w := by
  intro m
  induction m with
  | zero =>
    intro G h a _ _ _ _ _ _
    refine ⟨G, FatMap.id G, h, comp_id h, isRealised_id G, fun e => ⟨e, by simp⟩,
      fun i hi => by simp [Nat.le_zero.1 hi], fun u _ _ => ?_⟩
    simp
  | succ m ih =>
    intro G h a hu hf hne hloop hmk hheads
    have hv : ∀ i, G.SameVertex a ((G.σ ^ i) a) := fun i => sameVertex_σ_pow a i
    have hv1 : G.SameVertex a (G.σ a) := sameVertex_σ a
    let F : h.IsFoldable a :=
      { length_eq_one := hu
        lt_next := (hf 0 m.succ_pos).1
        not_lt := fun u k₁ k₂ => (hf 0 m.succ_pos).2 u ⟨k₁, k₂⟩
        not_loop := hloop 0 (Nat.zero_le _)
        not_loop_next := fun hs => hloop 1 (by omega) (hv1.trans hs)
        head_notMem := hmk 0 (Nat.zero_le _)
        head_next_notMem := hmk 1 (by omega)
        heads := fun hs => absurd (hheads 0 (by omega) 1 (by omega) hs) (by omega) }
    have hnh : ∀ u, G.SameVertex a u → ¬ IsFoldable.IsHead G a u := fun u hu' hd =>
      hd.elim (fun h0 => hloop 0 (Nat.zero_le _) (hu'.trans h0.symm))
        fun h0 => hloop 1 (by omega) (hu'.trans h0.symm)
    -- the tail of the row is not merged
    have hinj : ∀ i j, i ≤ m + 1 → j ≤ m + 1 → 0 < i → 0 < j →
        F.proj ((G.σ ^ i) a) = F.proj ((G.σ ^ j) a) → i = j := by
      intro i j hi hj hi0 hj0 e
      rcases IsFoldable.merge_eq_merge (F.proj_eq_iff.1 e) with
        e | ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact hne i hi j hj e
      · exact absurd (hne i hi 0 (by omega) (by simpa using e)) (by omega)
      · exact absurd (hne j hj 0 (by omega) (by simpa using e)) (by omega)
      · exact absurd (e ▸ IsFoldable.isHead_left G a) (hnh _ (hv i))
      · exact absurd (e ▸ IsFoldable.isHead_right G a) (hnh _ (hv i))
    have hrow : ∀ i ≤ m, (F.graph.σ ^ i) (F.proj a) = F.proj ((G.σ ^ (i + 1)) a) := by
      intro i
      induction i with
      | zero => intro _; simpa using F.proj_next
      | succ i ihi =>
        intro hi
        rw [pow_succ', Equiv.Perm.mul_apply, ihi (by omega), F.σ_proj (fun e =>
          absurd (hne (i + 1) (by omega) 0 (by omega) (by simpa using e)) (by omega))
          (hnh _ (hv _)), pow_succ' G.σ (i + 1), Equiv.Perm.mul_apply]
    have hrF : ∀ i < m, F.restMap.Adjacent ((F.graph.σ ^ i) (F.proj a)) := by
      intro i hi
      have hfi := hf (i + 1) (by omega)
      rw [← F.comp_restMap] at hfi
      obtain ⟨h1, h2⟩ := hfi
      have hσ : F.graph.σ (F.proj ((G.σ ^ (i + 1)) a)) =
          F.proj (G.σ ((G.σ ^ (i + 1)) a)) := by
        rw [← hrow i (by omega), ← Equiv.Perm.mul_apply, ← pow_succ', hrow (i + 1) (by omega),
          pow_succ' G.σ (i + 1), Equiv.Perm.mul_apply]
      rw [hrow i (by omega)]
      refine ⟨?_, fun u => ?_⟩
      · rw [hσ]
        refine ((lt_comp_first F.restMap F.foldMap _ _).1 h1).resolve_right fun k => ?_
        have e : F.proj ((G.σ ^ (i + 1)) a) = F.proj ((G.σ ^ (i + 1 + 1)) a) := by
          rw [pow_succ' G.σ (i + 1), Equiv.Perm.mul_apply]
          exact k.1
        exact absurd (hinj _ _ (by omega) (by omega) (by omega) (by omega) e) (by omega)
      · rw [hσ]
        rintro ⟨l1, l2⟩
        obtain ⟨d, hd⟩ := F.proj_surjective u.1
        have hu₀ : (u.2 : ℕ) = 0 := Nat.lt_one_iff.1 u.2.2
        rw [eq_first_of_eq_zero hu₀, ← hd] at l1 l2
        refine h2 ((F.restMap.comp F.foldMap).first d) ⟨?_, ?_⟩ <;> rw [lt_comp_first]
        exacts [Or.inl l1, Or.inl l2]
    have hrN : ∀ i ≤ m, ∀ j ≤ m,
        (F.graph.σ ^ i) (F.proj a) = (F.graph.σ ^ j) (F.proj a) → i = j := by
      intro i hi j hj e
      rw [hrow i hi, hrow j hj] at e
      have := hinj _ _ (by omega) (by omega) (by omega) (by omega) e
      omega
    have hrL : ∀ i ≤ m,
        ¬ F.graph.SameVertex (F.proj a) (F.graph.τ ((F.graph.σ ^ i) (F.proj a))) := by
      intro i hi hs
      rw [hrow i hi, ← F.proj_τ] at hs
      rcases F.proj_merged_iff.1 hs with hs | ⟨hs, -⟩
      · exact hloop (i + 1) (by omega) hs
      · exact hnh a (SameVertex.refl G a) hs
    have hrK : ∀ i ≤ m, F.graph.τ ((F.graph.σ ^ i) (F.proj a)) ∉ F.graph.marked := by
      intro i hi
      rw [hrow i hi, ← F.proj_τ, F.mem_marked_proj]
      exact hmk (i + 1) (by omega)
    have hrD : ∀ i ≤ m, ∀ j ≤ m, F.graph.SameVertex (F.graph.τ ((F.graph.σ ^ i) (F.proj a)))
        (F.graph.τ ((F.graph.σ ^ j) (F.proj a))) → i = j := by
      intro i hi j hj hs
      rw [hrow i hi, hrow j hj, ← F.proj_τ, ← F.proj_τ] at hs
      rcases F.proj_merged_iff.1 hs with hs | ⟨h1, h2⟩
      · have := hheads _ (by omega) _ (by omega) hs
        omega
      · have key : ∀ k ≤ m, IsFoldable.IsHead G a (G.τ ((G.σ ^ (k + 1)) a)) → k = 0 := by
          intro k hk hd
          rcases hd with hd | hd
          · exact absurd (hheads 0 (by omega) (k + 1) (by omega) hd) (by omega)
          · have := hheads 1 (by omega) (k + 1) (by omega) hd
            omega
        rw [key i hi h1, key j hj h2]
    obtain ⟨G₂, q, h'', hc', hqr, hqs, hqrow, hqun⟩ :=
      ih F.restMap (F.proj a) (fun _ => rfl) hrF hrN hrL hrK hrD
    refine ⟨G₂, q.comp F.foldMap, h'', by rw [← comp_assoc, hc', F.comp_restMap],
      hqr.comp_map F.isRealised_foldMap, ?_, ?_, ?_⟩
    · intro e
      obtain ⟨d₁, hd₁⟩ := hqs e
      obtain ⟨d, rfl⟩ := F.proj_surjective d₁
      refine ⟨d, ?_⟩
      rw [comp_word, List.mem_flatMap]
      exact ⟨F.proj d, List.mem_singleton.2 rfl, hd₁⟩
    · intro i hi
      rw [comp_base, comp_base]
      obtain _ | i := i
      · simp
      · show q.base (F.proj ((G.σ ^ (i + 1)) a)) = q.base (F.proj a)
        rw [← hrow i (by omega), hqrow i (by omega)]
    · intro u hau hhu
      have hh : ¬ IsFoldable.IsHead G a u := fun hd =>
        hd.elim (hhu 0 (Nat.zero_le _)) (hhu 1 (by omega))
      obtain ⟨a1, a2, a3⟩ := hqun (F.proj u)
        (fun hs => (F.proj_merged_iff.1 hs).elim hau fun k => hh k.2)
        (fun i hi hs => by
          rw [hrow i hi, ← F.proj_τ] at hs
          exact (F.proj_merged_iff.1 hs).elim (hhu (i + 1) (by omega)) fun k => hh k.2)
      have hua : u ≠ a := fun e => hau (e ▸ SameVertex.refl G a)
      refine ⟨a1.trans F.mem_marked_proj, a2.trans (congrArg q.base (F.σ_proj hua hh)),
        fun w hw => ?_⟩
      rcases IsFoldable.merge_eq_merge (F.proj_eq_iff.1 (a3 _ hw)) with
        e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e hua
      · exact absurd (e ▸ hv1) hau
      · exact absurd (e ▸ IsFoldable.isHead_left G a) hh
      · exact absurd (e ▸ IsFoldable.isHead_right G a) hh


end FatGraph

end Surface

end
