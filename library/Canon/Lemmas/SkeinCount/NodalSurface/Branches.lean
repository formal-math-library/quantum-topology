/-
The branches of the nodes of a space are taken apart.
-/
import Canon.Lemmas.SkeinCount.NodalSurface.Model

/-!
# Taking the branches of nodes apart

Let a compact space have finitely many nodes.  There is a space over it in which the two branches of
each node are disjoint, and which is the same off the nodes.

## Main definition

* `SkeinsOnBranes.IsBranchSystem`: the branches of the nodes of a space.

## Main result

* `SkeinsOnBranes.IsBranchSystem.exists_normalisation`.
-/

open Metric Set Topology

noncomputable section

namespace SkeinsOnBranes

/-- The coordinates of norm at most one on the branches of a node. -/
def NodeKind.disc (k : NodeKind) : Set ℂ :=
  k.half ∩ closedBall 0 1

/-- The maps `β d i` are **the branches of nodes** `β d i 0` of the kind `k d`, which are pairwise
disjoint. -/
structure IsBranchSystem {J Z : Type} [TopologicalSpace Z] (k : J → NodeKind)
    (β : J → Bool → ℂ → Z) : Prop where
  continuousOn : ∀ d i, ContinuousOn (β d i) (k d).disc
  eq_iff : ∀ d i, ∀ s ∈ (k d).disc, ∀ d' j, ∀ t ∈ (k d').disc,
    β d i s = β d' j t ↔ d = d' ∧ s = t ∧ (t = 0 ∨ k d = .elliptic ∨ i = j)
  isOpen : ∀ d, ∀ ρ ≤ 1, IsOpen {z | ∃ i, ∃ t ∈ (k d).half, ‖t‖ < ρ ∧ β d i t = z}

variable {J Z : Type} [TopologicalSpace Z] {k : J → NodeKind} {β : J → Bool → ℂ → Z}

/-- **The branches of nodes are taken apart**: there is a compact space `S` over `Z` with one point
`γ d i 0` for each branch of a node and one point over every other point. -/
theorem IsBranchSystem.exists_normalisation [CompactSpace Z] [T2Space Z] [Finite J]
    (h : IsBranchSystem k β) : ∃ (S : Type) (_ : TopologicalSpace S) (ν : S → Z)
      (γ : J → Bool → ℂ → S), CompactSpace S ∧ T2Space S ∧ Continuous ν ∧ Function.Surjective ν ∧
      (∀ d i, ContinuousOn (γ d i) (k d).disc) ∧ (∀ d i, ∀ t ∈ (k d).disc, ν (γ d i t) = β d i t) ∧
      (∀ d i j, γ d i 0 = γ d j 0 ↔ k d = .elliptic ∨ i = j) ∧
      (∀ s s', ν s = ν s' → s = s' ∨ ∃ d i j, s = γ d i 0 ∧ s' = γ d j 0) ∧
      ∀ d i, γ d i '' ((k d).half ∩ closedBall 0 (1 / 2)) ∈ 𝓝 (γ d i 0) := by
  classical
  -- the height of a point of a branch
  let wt (d : J) (i : Bool) : ℝ := if i = true ∧ k d ≠ .elliptic then 1 else 0
  let P (d : J) (ρ : ℝ) : Set Z := {z | ∃ i, ∃ t ∈ (k d).half, ‖t‖ < ρ ∧ β d i t = z}
  let T : Set (Z × ℝ) := (⋃ (d) (i), (fun t => (β d i t, wt d i * (1 - ‖t‖))) '' (k d).disc) ∪
    (fun z => (z, 0)) '' {z | ∀ d, z ∉ P d 1}
  have hwt {d i j} : wt d i = wt d j ↔ k d = .elliptic ∨ i = j := by
    by_cases hd : k d = .elliptic <;> cases i <;> cases j <;> simp [wt, hd]
  have hwt1 (d i) : wt d i = 0 ∨ wt d i = 1 := by
    simp only [wt]
    split_ifs
    exacts [.inr rfl, .inl rfl]
  have h0 (d) : (0 : ℂ) ∈ (k d).disc := ⟨fun _ => le_rfl, by simp⟩
  have hT : IsCompact T := by
    refine (isCompact_iUnion fun d => isCompact_iUnion fun i => ?_).union ?_
    · exact ((isCompact_closedBall 0 1).inter_left (k d).isClosed_half).image_of_continuousOn
        ((h.continuousOn d i).prodMk (by fun_prop))
    · refine IsCompact.image ?_ (by fun_prop)
      rw [ofPred_forall]
      exact (isClosed_iInter fun d => (h.isOpen d 1 le_rfl).isClosed_compl).isCompact
  have hmem {d i t} (ht : t ∈ (k d).disc) : (β d i t, wt d i * (1 - ‖t‖)) ∈ T :=
    .inl (mem_iUnion₂.2 ⟨d, i, t, ht, rfl⟩)
  have hex (d i t) : ∃ s : T, t ∈ (k d).disc → (s : Z × ℝ) = (β d i t, wt d i * (1 - ‖t‖)) := by
    by_cases ht : t ∈ (k d).disc
    exacts [⟨⟨_, hmem ht⟩, fun _ => rfl⟩, ⟨⟨_, hmem (i := i) (h0 d)⟩, fun h => (ht h).elim⟩]
  choose γ hγ using hex
  -- the points over a point of a branch, and over the other points
  have hPT {p : T} {d i t} (ht : t ∈ (k d).half) (ht1 : ‖t‖ < 1) (hp : β d i t = (p : Z × ℝ).1) :
      ∃ j, (t = 0 ∨ k d = .elliptic ∨ i = j) ∧ (p : Z × ℝ).2 = wt d j * (1 - ‖t‖) := by
    rcases p.2 with h1 | ⟨z, hz, h1⟩
    · obtain ⟨d', j, t', ht', h1⟩ := mem_iUnion₂.1 h1
      rw [← h1] at hp ⊢
      obtain ⟨rfl, rfl, h2⟩ := (h.eq_iff d i t ⟨ht, mem_closedBall_zero_iff.2 ht1.le⟩ d' j t'
        ht').1 hp
      exact ⟨j, h2, rfl⟩
    · rw [← h1] at hp
      exact (hz d ⟨i, t, ht, ht1, hp⟩).elim
  have hPT' {p : T} (hp : ∀ d, (p : Z × ℝ).1 ∉ P d 1) : (p : Z × ℝ).2 = 0 := by
    rcases p.2 with h1 | ⟨z, hz, h1⟩
    · obtain ⟨d, j, t, ht, h1⟩ := mem_iUnion₂.1 h1
      have h2 : ‖t‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 ht.2) <| not_lt.1 fun h2 =>
        hp d ⟨j, t, ht.1, h2, congrArg Prod.fst h1⟩
      simp [← h1, h2]
    · rw [← h1]
  refine ⟨T, inferInstance, fun s => (s : Z × ℝ).1, γ, isCompact_iff_compactSpace.1 hT,
    inferInstance, by fun_prop, fun z => ?_, fun d i => ?_,
    fun d i t ht => congrArg Prod.fst (hγ d i t ht), fun d i j => ?_, fun s s' hs => ?_,
    fun d i => ?_⟩
  · by_cases hz : ∃ d, z ∈ P d 1
    · obtain ⟨d, i, t, ht, ht1, rfl⟩ := hz
      exact ⟨⟨_, hmem ⟨ht, mem_closedBall_zero_iff.2 ht1.le⟩⟩, rfl⟩
    · exact ⟨⟨(z, 0), .inr ⟨z, not_exists.1 hz, rfl⟩⟩, rfl⟩
  · refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
      ((h.continuousOn d i).prodMk (by fun_prop : ContinuousOn (fun t => wt d i * (1 - ‖t‖)) _))
        fun t ht => hγ d i t ht)
  · rw [← hwt, Subtype.ext_iff, hγ d i 0 (h0 d), hγ d j 0 (h0 d), Prod.ext_iff]
    simp [h.eq_iff d i 0 (h0 d) d j 0 (h0 d)]
  · have hs : (s : Z × ℝ).1 = (s' : Z × ℝ).1 := hs
    by_cases hz : ∃ d, (s : Z × ℝ).1 ∈ P d 1
    · obtain ⟨d, i, t, ht, ht1, hz⟩ := hz
      obtain ⟨j, hj, h1⟩ := hPT ht ht1 hz
      obtain ⟨j', hj', h1'⟩ := hPT ht ht1 (hz.trans hs)
      by_cases ht0 : t = 0
      · subst ht0
        have h2 {p : T} {j} (hp : β d i 0 = (p : Z × ℝ).1)
            (h3 : (p : Z × ℝ).2 = wt d j * (1 - ‖(0 : ℂ)‖)) : p = γ d j 0 := by
          refine Subtype.ext ?_
          rw [hγ d j 0 (h0 d)]
          exact Prod.ext (hp.symm.trans ((h.eq_iff d i 0 (h0 d) d j 0 (h0 d)).2
            ⟨rfl, rfl, .inl rfl⟩)) h3
        exact .inr ⟨d, j, j', h2 hz h1, h2 (hz.trans hs) h1'⟩
      · refine .inl (Subtype.ext (Prod.ext hs ?_))
        rw [h1, h1', hwt.2]
        have h3 := hj.resolve_left ht0
        have h4 := hj'.resolve_left ht0
        by_cases hk : k d = .elliptic
        · exact .inl hk
        · exact .inr ((h3.resolve_left hk).symm.trans (h4.resolve_left hk))
    · have h1 := not_exists.1 hz
      refine .inl (Subtype.ext (Prod.ext hs ?_))
      rw [hPT' h1, hPT' (p := s') fun d => hs ▸ h1 d]
  · have h1 : IsOpen {s : T | (s : Z × ℝ).1 ∈ P d (1 / 2) ∧ |(s : Z × ℝ).2 - wt d i| < 1 / 2} :=
      ((h.isOpen d (1 / 2) (by norm_num)).preimage
        (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt (f := fun s : T => |(s : Z × ℝ).2 - wt d i|) (by fun_prop) continuous_const)
    refine Filter.mem_of_superset (h1.mem_nhds ?_) ?_
    · rw [mem_ofPred_eq, hγ d i 0 (h0 d)]
      exact ⟨⟨i, 0, (h0 d).1, by norm_num, rfl⟩, by norm_num⟩
    · rintro s ⟨⟨j, t, ht, ht1, hz⟩, hs⟩
      obtain ⟨j', hj', h2⟩ := hPT ht (ht1.trans (by norm_num)) hz
      have ht' : t ∈ (k d).disc := ⟨ht, mem_closedBall_zero_iff.2 (ht1.le.trans (by norm_num))⟩
      have h3 : wt d j' = wt d i := by
        rw [h2] at hs
        rcases hwt1 d j' with h3 | h3 <;> rcases hwt1 d i with h4 | h4 <;> rw [h3, h4] at hs ⊢
        · norm_num at hs
        · rw [sub_zero, one_mul, abs_lt] at hs
          linarith
      refine ⟨t, ⟨ht, mem_closedBall_zero_iff.2 ht1.le⟩, Subtype.ext ?_⟩
      rw [hγ d i t ht']
      refine Prod.ext (((h.eq_iff d i t ht' d j t ht').2 ⟨rfl, rfl, ?_⟩).trans hz) (h3 ▸ h2.symm)
      have h4 := hwt.1 h3
      by_cases hk : k d = .elliptic
      · exact .inr (.inl hk)
      · exact hj'.imp_right fun h5 => .inr
          ((h5.resolve_left hk).trans (h4.resolve_left hk)).symm

end SkeinsOnBranes
