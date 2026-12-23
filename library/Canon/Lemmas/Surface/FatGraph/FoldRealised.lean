/-
Folds are realised.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpVertices
import Canon.Lemmas.Surface.FatGraph.Collapse.EdgeWalk
import Canon.Lemmas.Surface.FatGraph.EdgeMerge
import Canon.Lemmas.Surface.FatGraph.FoldRotation

/-!
# Folds are realised

The blow-up of a fold merges two neighbouring edges; when their common tail is marked, the piece
of the circle between them is collapsed first.

* `Surface.FatGraph.FatMap.IsFoldable.isRealised_foldMap`: folds are realised.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap.IsFoldable

variable {h : FatMap G H} {a : G.Dart} (F : h.IsFoldable a)

/-- The image in the blown up folded graph of a dart of the blown up graph. -/
def blowUpProj : G.blowUp.Dart → F.graph.blowUp.Dart
  | .inl d => .inl (F.proj d)
  | .inr (u, b) => .inr (⟨F.proj u.1, F.mem_marked_proj.2 u.2⟩, b)

/-- The dart after the first fold dart along the boundary is the second one at a marked tail. -/
theorem blowUpProj_τ (z : G.blowUp.Dart) :
    F.blowUpProj (G.blowUp.τ z) = F.graph.blowUp.τ (F.blowUpProj z) := by
  rcases z with d | ⟨u, b⟩
  · exact congrArg Sum.inl (F.proj_τ d)
  · rfl

include F in
/-- A dart at a marked vertex is at no head. -/
theorem not_isHead_of_mem {u : G.Dart} (hu : u ∈ G.marked) : ¬ IsHead G a u :=
  fun k => k.notMem F hu

include F in
/-- Marked darts other than the first fold dart have different images. -/
theorem eq_of_proj_eq_of_mem {u v : G.Dart} (hu : u ∈ G.marked) (hv : v ∈ G.marked)
    (hua : u ≠ a) (hva : v ≠ a) (e : F.proj u = F.proj v) : u = v := by
  rcases merge_eq_merge (F.proj_eq_iff.1 e) with k | ⟨k, -⟩ | ⟨-, k⟩ | ⟨k, -⟩ | ⟨-, k⟩
  · exact k
  · exact absurd k hua
  · exact absurd k hva
  · exact absurd (k ▸ hu) F.head_notMem
  · exact absurd (k ▸ hv) F.head_notMem

/-- The blown up fold carries every dart of an edge to one dart. -/
theorem edgeWord_foldMap (d : G.Dart) :
    F.foldMap.edgeWord d = [Sum.inl (F.proj d)] := by
  have hj : ∀ {x y : G.Dart}, G.SameVertex x y → (x ∈ G.marked → x = y) →
      F.foldMap.junction (F.foldMap.first x) (F.foldMap.first y) = [] := by
    intro x y hxy hm
    by_cases hx : x ∈ G.marked
    · rw [hm hx, junction_self]
    · refine F.foldMap.junction_of_notMem (F.foldMap.sameVertex_first hxy) ?_
      rw [over_first, F.foldMap_base, F.mem_marked_proj]
      exact hx
  have h₁ : (F.foldMap.word d).length = 1 := rfl
  rw [edgeWord_eq, hj (sameVertex_rep d) (fun k => rep_of_mem (rep_mem_marked.1 k)),
    hj (sameVertex_rep (G.τ d)).symm (fun k => (rep_of_mem k).symm), h₁,
    innerWord_succ F.foldMap (h₁.symm ▸ Nat.one_pos), junctionAt_zero]
  rfl

/-- The circle between the two folded darts at a marked tail is collapsed. -/
theorem forwardArc_foldMap_self :
    F.foldMap.forwardArc (F.foldMap.first a) (F.foldMap.first (G.σ a)) = [] := by
  unfold forwardArc
  split_ifs with h₁ h₂
  · rfl
  · exact absurd ⟨by rw [over_first, over_first]; exact F.proj_next, F.proj_next, F.lt_next⟩ h₂
  · rfl

/-- Other pieces of circles go to pieces of circles. -/
theorem forwardArc_foldMap {u : G.Dart} (hu : u ∈ G.marked) (hua : u ≠ a) :
    F.foldMap.forwardArc (F.foldMap.first u) (F.foldMap.first (G.σ u)) =
      [Sum.inr (⟨F.proj u, F.mem_marked_proj.2 hu⟩, true)] := by
  have hσ := F.σ_proj hua (F.not_isHead_of_mem hu)
  have hlt : ¬ ((F.foldMap.first u).over = (F.foldMap.first (G.σ u)).over ∧
      F.foldMap.lt (F.foldMap.first u) (F.foldMap.first (G.σ u))) := by
    rintro ⟨-, e, l⟩
    rcases merge_eq_merge (F.proj_eq_iff.1 e) with k | ⟨k, -⟩ | ⟨k, k'⟩ | ⟨k, -⟩ | ⟨k, -⟩
    · exact h.lt_irrefl (h.first u) (by
        have l' : h.lt (h.first u) (h.first (G.σ u)) := l
        rwa [← (show u = G.σ u from k)] at l')
    · exact hua k
    · have l' : h.lt (h.first u) (h.first (G.σ u)) := l
      rw [show G.σ u = a from k', show u = G.σ a from k] at l'
      exact h.lt_asymm F.lt_next l'
    · exact F.head_notMem (k ▸ hu)
    · exact F.head_next_notMem (k ▸ hu)
  have hm : (F.foldMap.first u).over ∈ F.graph.marked := by
    rw [over_first, F.foldMap_base]
    exact F.mem_marked_proj.2 hu
  have hsteps : F.graph.steps (F.foldMap.first u).over (F.foldMap.first (G.σ u)).over = 1 := by
    rw [over_first, over_first]
    show F.graph.steps (F.proj u) (F.proj (G.σ u)) = 1
    rw [← hσ]
    exact steps_σ_self _
  rw [forwardArc, dif_pos hm, if_neg hlt]
  simp only [hsteps, List.range_one]
  exact congrArg (fun z => [Sum.inr z]) (Prod.ext (Subtype.ext
    ((congrArg (fun z => (F.graph.σ ^ 0) z) (over_first _ _)).trans rfl)) rfl)

/-- The boundary passes from an edge to a circle at a marked head. -/
theorem next_blowUpProj_inl_of_mem {d : G.Dart} (hd : G.τ d ∈ G.marked) :
    F.graph.blowUp.next (F.blowUpProj (.inl d)) =
      F.blowUpProj (.inr (⟨G.τ d, hd⟩, true)) := by
  show F.graph.blowUp.σ (.inl (F.graph.τ (F.proj d))) = _
  rw [← F.proj_τ]
  exact dif_pos (F.mem_marked_proj.2 hd)

/-- The boundary passes from an edge to the next one at an unmarked head. -/
theorem next_blowUpProj_inl_of_notMem {d : G.Dart} (hd : G.τ d ∉ G.marked) (h₁ : G.τ d ≠ a)
    (h₂ : d ≠ G.σ a) : F.graph.blowUp.next (F.blowUpProj (.inl d)) =
      F.blowUpProj (.inl (foldStep G a (G.τ d))) := by
  show F.graph.blowUp.σ (.inl (F.graph.τ (F.proj d))) = _
  rw [← F.proj_τ]
  refine (dif_neg (fun k => hd (F.mem_marked_proj.1 k))).trans ?_
  exact congrArg Sum.inl (F.σ_proj_step h₁ fun e => h₂ (by
    rw [← G.τ_τ d, e, G.τ_τ]))

/-- The boundary passes from a circle to an edge. -/
theorem next_blowUpProj_inr_true (u : {d // d ∈ G.marked}) (hu : u.1 ≠ a) :
    F.graph.blowUp.next (F.blowUpProj (.inr (u, true))) = F.blowUpProj (.inl (G.σ u.1)) :=
  congrArg Sum.inl (F.σ_proj hu (F.not_isHead_of_mem u.2))

/-- The boundary runs back along a circle. -/
theorem next_blowUpProj_inr_false (u v : {d // d ∈ G.marked}) (hv : G.σ v.1 = u.1)
    (hva : v.1 ≠ a) :
    F.graph.blowUp.next (F.blowUpProj (.inr (u, false))) = F.blowUpProj (.inr (v, false)) := by
  refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
  show F.graph.σ⁻¹ (F.proj u.1) = F.proj v.1
  rw [Equiv.Perm.inv_eq_iff_eq, F.σ_proj hva (F.not_isHead_of_mem v.2), hv]

/-- The blown up fold maps a dart which it does not collapse next to its image. -/
theorem sameVertex_blowUpBase (z : G.blowUp.Dart)
    (hz : ∀ hm : a ∈ G.marked, z ≠ .inr (⟨a, hm⟩, false)) :
    F.graph.blowUp.SameVertex (F.foldMap.blowUpBase z) (F.blowUpProj z) := by
  rcases z with d | ⟨u, _ | _⟩
  · show F.graph.blowUp.SameVertex (.inl (F.proj (rep G d))) (.inl (F.proj d))
    by_cases hd : d ∈ G.marked
    · rw [rep_of_mem hd]
      exact SameVertex.refl _ _
    · refine blowUp_sameVertex_inl (F.proj_merged_iff.2 (Or.inl (sameVertex_rep d))) fun k => ?_
      exact hd (rep_mem_marked.1 (F.mem_marked_proj.1 k))
  · show F.graph.blowUp.SameVertex (.inl (F.proj (G.σ u.1)))
      (.inr (⟨F.proj u.1, _⟩, false))
    have hua : u.1 ≠ a := fun e =>
      hz (e ▸ u.2) (congrArg (fun u => Sum.inr (u, false)) (Subtype.ext e))
    rw [← F.σ_proj hua (F.not_isHead_of_mem u.2)]
    exact (blowUp_sameVertex_inr_inl (H := F.graph)
      ⟨F.proj u.1, F.mem_marked_proj.2 u.2⟩).symm
  · exact blowUp_sameVertex_inl_inr (F.mem_marked_proj.2 u.2)

include F in
/-- The two folded edges are no loops and end apart in the blown up graph. -/
theorem blowUp_ends :
    ¬ G.blowUp.SameVertex (.inl a) (.inl (G.τ a)) ∧
      ¬ G.blowUp.SameVertex (.inl (G.σ a)) (.inl (G.τ (G.σ a))) ∧
      ¬ G.blowUp.SameVertex (.inl (G.τ a)) (.inl (G.τ (G.σ a))) :=
  ⟨fun k => F.not_loop (sameVertex_tailDart k), fun k => F.not_loop_next (sameVertex_tailDart k),
    fun k => F.heads (sameVertex_tailDart k)⟩

/-- With an unmarked tail the blown up fold merges two neighbouring edges. -/
theorem exists_isInducedBy_of_notMem (ha : a ∉ G.marked)
    {pb : WalkMap G.blowUp F.graph.blowUp} (hw : pb.word = F.foldMap.blowUpWord)
    (hb : pb.base = F.foldMap.blowUpBase) : ∃ Φ, pb.IsInducedBy Φ := by
  have hua : ∀ u : {d // d ∈ G.marked}, u.1 ≠ a := fun u e => ha (e ▸ u.2)
  have hne : ∀ (z : G.blowUp.Dart) (hm : a ∈ G.marked), z ≠ .inr (⟨a, hm⟩, false) :=
    fun z hm => absurd hm ha
  have hword : ∀ z, pb.word z = [F.blowUpProj z] := by
    rw [hw]
    rintro (d | ⟨u, _ | _⟩)
    · exact F.edgeWord_foldMap d
    · exact congrArg F.graph.blowUp.revWalk (F.forwardArc_foldMap u.2 (hua u))
    · exact F.forwardArc_foldMap u.2 (hua u)
  let w : WalkMap G.blowUp F.graph.blowUp :=
    { base := F.blowUpProj
      word := fun z => [F.blowUpProj z]
      base_σ := fun z => by
        refine (F.sameVertex_blowUpBase z (hne z)).symm.trans ?_
        refine SameVertex.trans ?_ (F.sameVertex_blowUpBase _ (hne _))
        rw [← hb]
        exact pb.base_σ z
      word_τ := fun z => by
        rw [F.blowUpProj_τ]
        rfl
      isWalk := fun z => by
        rw [F.blowUpProj_τ]
        exact isWalk_singleton _ }
  have hσ : G.blowUp.σ (.inl a) = (.inl (G.σ a) : G.blowUp.Dart) := dif_neg ha
  obtain ⟨he₁, he₂, he₃⟩ := F.blowUp_ends
  have hmerge : w.IsEdgeMerge (.inl a) := by
    refine ⟨⟨?_, he₁, ?_⟩, ?_, fun z => rfl, ?_, ?_, ?_, ?_⟩
    · rw [hσ]
      exact fun e => F.ne_next (Sum.inl.inj e).symm
    · rw [hσ]
      exact he₂
    · rw [hσ]
      exact he₃
    · rw [hσ]
      exact congrArg Sum.inl F.proj_next.symm
    · rintro (y | ⟨⟨y, hy⟩, b⟩)
      · exact ⟨.inl y.1, congrArg Sum.inl (F.proj_val y)⟩
      · exact ⟨.inr (⟨y.1, hy⟩, b), congrArg Sum.inr (Prod.ext (Subtype.ext (F.proj_val y)) rfl)⟩
    · rw [hσ]
      rintro (u | ⟨u, b⟩) (v | ⟨v, c⟩) e h₁ h₂ h₃ h₄
      · rcases merge_eq_merge (F.proj_eq_iff.1 (Sum.inl.inj e)) with k | ⟨-, k⟩ | ⟨k, -⟩ |
          ⟨-, k⟩ | ⟨k, -⟩
        · exact congrArg Sum.inl k
        · exact absurd (congrArg Sum.inl k) h₃
        · exact absurd (congrArg Sum.inl k) h₁
        · exact absurd (congrArg Sum.inl k) h₄
        · exact absurd (congrArg Sum.inl k) h₂
      · cases e
      · cases e
      · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 (Sum.inr.inj e)
        obtain rfl := Subtype.ext (F.eq_of_proj_eq_of_mem u.2 v.2 (hua u) (hua v)
          (congrArg Subtype.val e₁))
        rfl
    · rw [hσ]
      have hnb : G.blowUp.next (.inl (G.σ a)) = .inl (G.σ (G.τ (G.σ a))) :=
        dif_neg F.head_next_notMem
      rintro (d | ⟨u, _ | _⟩) h₁ h₂
      · have h₁' : G.τ d ≠ a := fun e => h₁ (congrArg Sum.inl (by rw [← e, G.τ_τ]))
        by_cases hd : G.τ d ∈ G.marked
        · have hn : G.blowUp.next (.inl d) = .inr (⟨G.τ d, hd⟩, true) := dif_pos hd
          rw [hn]
          exact (F.next_blowUpProj_inl_of_mem hd).trans
            (if_neg (fun e => Sum.inr_ne_inl e)).symm
        · have hn : G.blowUp.next (.inl d) = .inl (G.σ (G.τ d)) := dif_neg hd
          rw [hn, hnb]
          refine (F.next_blowUpProj_inl_of_notMem hd h₁' fun e => h₂ (congrArg Sum.inl e)).trans ?_
          rw [foldStep]
          split_ifs with k k' k'
          · rfl
          · exact absurd (congrArg Sum.inl k) k'
          · exact absurd (Sum.inl.inj k') k
          · rfl
      · have hv : G.σ⁻¹ u.1 ∈ G.marked := by
          rw [← G.σ_mem_marked]
          simp [u.2]
        have hn : G.blowUp.next (.inr (u, false)) = .inr (⟨G.σ⁻¹ u.1, hv⟩, false) := rfl
        rw [hn]
        exact (F.next_blowUpProj_inr_false u ⟨_, hv⟩ (by simp) (fun e => ha (e ▸ hv))).trans
          (if_neg (fun e => Sum.inr_ne_inl e)).symm
      · have hn : G.blowUp.next (.inr (u, true)) = .inl (G.σ u.1) := rfl
        rw [hn]
        refine (F.next_blowUpProj_inr_true u (hua u)).trans (if_neg fun e => ?_).symm
        exact F.head_notMem (Sum.inl.inj e ▸ (G.σ_mem_marked _).2 u.2)
  obtain ⟨Φ, hΦ⟩ := hmerge.exists_isInducedBy
  obtain ⟨P, hP⟩ := pb.exists_isSpaceMap
  obtain ⟨W, hW⟩ := w.exists_isSpaceMap
  refine ⟨Φ, hΦ.congr hW hP (WalkMap.homotopic_of_pathEquiv (g := pb) (g' := w) (fun z => ?_)
    (fun z => PathEquiv.of_eq (hword z)) hP hW)⟩
  rw [hb]
  exact F.sameVertex_blowUpBase z (hne z)

/-- With a marked tail the blown up fold collapses the piece of the circle between the two edges
and merges them. -/
theorem exists_isInducedBy_of_mem (ha : a ∈ G.marked)
    {pb : WalkMap G.blowUp F.graph.blowUp} (hw : pb.word = F.foldMap.blowUpWord)
    (hb : pb.base = F.foldMap.blowUpBase) : ∃ Φ, pb.IsInducedBy Φ := by
  have hbm : G.σ a ∈ G.marked := (G.σ_mem_marked a).2 ha
  obtain ⟨he₁, he₂, he₃⟩ := F.blowUp_ends
  let c : G.blowUp.Dart := .inr (⟨a, ha⟩, true)
  have hτc : G.blowUp.τ c = .inr (⟨a, ha⟩, false) := rfl
  have hσc : G.blowUp.σ (G.blowUp.τ c) = .inl (G.σ a) := rfl
  -- the piece of the circle can be collapsed
  have hl : ¬ G.blowUp.SameVertex c (G.blowUp.τ c) := fun k => by
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq k
    have hp : G.σ⁻¹ a ∈ G.marked := by rw [← G.σ_mem_marked]; simp [ha]
    have hs : G.blowUp.σ c = .inr (⟨G.σ⁻¹ a, hp⟩, false) := rfl
    have hinv : ∀ n : ℕ, (G.blowUp.σ ^ n) c = c ∨ (G.blowUp.σ ^ n) c = .inl a ∨
        (G.blowUp.σ ^ n) c = .inr (⟨G.σ⁻¹ a, hp⟩, false) := fun n => by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with e | e | e <;> rw [e]
        · exact Or.inr (Or.inr hs)
        · exact Or.inl (G.blowUp_σ_inl ha)
        · exact Or.inr (Or.inl (congrArg Sum.inl (by simp)))
    rcases hinv n with e | e | e <;> rw [hn] at e
    · exact G.blowUp.τ_ne c e
    · exact Sum.inr_ne_inl (hτc.symm.trans e)
    · exact F.ne_next (Equiv.Perm.inv_eq_iff_eq.1
        (congrArg (fun z => z.1.1) (Sum.inr.inj (hτc.symm.trans e))).symm)
  have he : G.blowUp.IsCollapsibleEdge c :=
    ⟨hl, fun k => k, Or.inr (by rw [hσc, hτc]; exact Sum.inl_ne_inr)⟩
  obtain ⟨q, hq, hqk, hqn⟩ := he.exists_collapseWalk
  let X := G.blowUp.collapseEdge he
  have hon : ∀ {z}, G.blowUp.OnEdge c z →
      z = .inr (⟨a, ha⟩, true) ∨ z = .inr (⟨a, ha⟩, false) := fun k => k
  have hinl : ∀ d, ¬ G.blowUp.OnEdge c (.inl d) := fun d k =>
    (hon k).elim Sum.inl_ne_inr Sum.inl_ne_inr
  have hinr : ∀ {u : {d // d ∈ G.marked}} {b}, ¬ G.blowUp.OnEdge c (.inr (u, b)) → u.1 ≠ a :=
    fun {u b} k e => k (by
      obtain rfl : u = ⟨a, ha⟩ := Subtype.ext e
      cases b
      exacts [Or.inr rfl, Or.inl rfl])
  have hinr' : ∀ {u : {d // d ∈ G.marked}} {b}, u.1 ≠ a → ¬ G.blowUp.OnEdge c (.inr (u, b)) :=
    fun {u b} e k => (hon k).elim (fun k => e (congrArg (fun z => z.1.1) (Sum.inr.inj k)))
      fun k => e (congrArg (fun z => z.1.1) (Sum.inr.inj k))
  have hne : ∀ {z}, ¬ G.blowUp.OnEdge c z → ∀ hm : a ∈ G.marked, z ≠ .inr (⟨a, hm⟩, false) :=
    fun {z} k hm e => k (Or.inr e)
  have hpc : pb.word c = [] := by
    rw [hw]
    exact F.forwardArc_foldMap_self
  have hpn : ∀ z, G.blowUp.OnEdge c z → pb.word z = [] := by
    rintro z (rfl | rfl)
    · exact hpc
    · rw [pb.word_τ, hpc]
      rfl
  have hpk : ∀ z, ¬ G.blowUp.OnEdge c z → pb.word z = [F.blowUpProj z] := by
    rw [hw]
    rintro (d | ⟨u, _ | _⟩) k
    · exact F.edgeWord_foldMap d
    · exact congrArg F.graph.blowUp.revWalk (F.forwardArc_foldMap u.2 (hinr k))
    · exact F.forwardArc_foldMap u.2 (hinr k)
  -- the ends of the piece of the circle have one image
  have hpe : ∀ z, G.blowUp.AtEnds c z → F.graph.blowUp.SameVertex (pb.base c) (pb.base z) := by
    rintro z (k | k)
    · exact pb.sameVertex_base k
    · have := pb.isWalk c
      rw [hpc] at this
      exact SameVertex.trans this (pb.sameVertex_base k)
  have hpX : ∀ x y : X.Dart, X.SameVertex x y →
      F.graph.blowUp.SameVertex (pb.base x.1) (pb.base y.1) := fun x y k => by
    rcases he.sameVertex_iff.1 k with k | ⟨k₁, k₂⟩
    · exact pb.sameVertex_base k
    · exact (hpe _ k₁).symm.trans (hpe _ k₂)
  let w : WalkMap X F.graph.blowUp :=
    { base := fun x => F.blowUpProj x.1
      word := fun x => [F.blowUpProj x.1]
      base_σ := fun x => by
        refine (F.sameVertex_blowUpBase x.1 (hne x.2)).symm.trans ?_
        refine SameVertex.trans ?_ (F.sameVertex_blowUpBase _ (hne (X.σ x).2))
        rw [← hb]
        exact hpX x (X.σ x) (sameVertex_σ x)
      word_τ := fun x => by
        show [F.blowUpProj (G.blowUp.τ x.1)] = _
        rw [F.blowUpProj_τ]
        rfl
      isWalk := fun x => by
        show F.graph.blowUp.IsWalk (F.blowUpProj x.1) [F.blowUpProj x.1]
          (F.blowUpProj (G.blowUp.τ x.1))
        rw [F.blowUpProj_τ]
        exact isWalk_singleton _ }
  let a' : X.Dart := ⟨.inl a, hinl a⟩
  let b' : X.Dart := ⟨.inl (G.σ a), hinl _⟩
  -- the boundary of the collapsed graph
  have hnext : ∀ (x : X.Dart) (z : G.blowUp.Dart), G.blowUp.next x.1 = z →
      ¬ G.blowUp.OnEdge c z → (X.next x).1 = z := fun x z e k => by
    show skipEdge G.blowUp c G.blowUp.σ (G.blowUp.τ x.1) = z
    rw [skipEdge, if_neg (by rwa [show G.blowUp.σ (G.blowUp.τ x.1) = z from e])]
    exact e
  have hskip : ∀ x y z : G.blowUp.Dart, G.blowUp.σ x = y → G.blowUp.OnEdge c y →
      G.blowUp.σ (G.blowUp.τ y) = z → ¬ G.blowUp.OnEdge c z →
        skipEdge G.blowUp c G.blowUp.σ x = z := by
    intro x y z e hy e' hz
    unfold skipEdge
    rw [e, if_pos hy, e', if_neg hz]
  have hσ : X.σ a' = b' :=
    Subtype.ext (hskip (.inl a) c _ (G.blowUp_σ_inl ha) (Or.inl rfl) hσc (hinl _))
  have htail : ∀ x y : X.Dart, X.SameVertex x y → G.SameVertex (tailDart G x.1) (tailDart G y.1) :=
    fun x y k => by
    have hc : ∀ {z}, G.blowUp.AtEnds c z → G.SameVertex a (tailDart G z) := fun hz =>
      hz.elim sameVertex_tailDart fun hz => (sameVertex_σ a).trans (sameVertex_tailDart hz)
    rcases he.sameVertex_iff.1 k with k | ⟨k₁, k₂⟩
    · exact sameVertex_tailDart k
    · exact (hc k₁).symm.trans (hc k₂)
  have hmerge : w.IsEdgeMerge a' := by
    refine ⟨⟨?_, fun k => F.not_loop (htail _ _ k), ?_⟩, ?_, fun z => rfl, ?_, ?_, ?_, ?_⟩
    · rw [hσ]
      exact fun e => F.ne_next (Sum.inl.inj (congrArg Subtype.val e)).symm
    · rw [hσ]
      exact fun k => F.not_loop_next (htail _ _ k)
    · rw [hσ]
      exact fun k => F.heads (htail _ _ k)
    · rw [hσ]
      exact congrArg Sum.inl F.proj_next.symm
    · rintro (y | ⟨⟨y, hy⟩, β⟩)
      · exact ⟨⟨.inl y.1, hinl _⟩, congrArg Sum.inl (F.proj_val y)⟩
      · by_cases hya : y.1 = a
        · refine ⟨⟨.inr (⟨G.σ a, hbm⟩, β), hinr' F.ne_next.symm⟩, ?_⟩
          refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
          show F.proj (G.σ a) = y
          rw [← F.proj_next, ← F.proj_val y, hya]
        · exact ⟨⟨.inr (⟨y.1, hy⟩, β), hinr' hya⟩,
            congrArg Sum.inr (Prod.ext (Subtype.ext (F.proj_val y)) rfl)⟩
    · rw [hσ]
      rintro ⟨u | ⟨u, β⟩, hu⟩ ⟨v | ⟨v, γ⟩, hv⟩ e h₁ h₂ h₃ h₄
      · rcases merge_eq_merge (F.proj_eq_iff.1 (Sum.inl.inj e)) with k | ⟨-, k⟩ | ⟨k, -⟩ |
          ⟨-, k⟩ | ⟨k, -⟩
        · exact Subtype.ext (congrArg Sum.inl k)
        · exact absurd (Subtype.ext (congrArg Sum.inl k)) h₃
        · exact absurd (Subtype.ext (congrArg Sum.inl k)) h₁
        · exact absurd (Subtype.ext (congrArg Sum.inl k)) h₄
        · exact absurd (Subtype.ext (congrArg Sum.inl k)) h₂
      · cases e
      · cases e
      · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 (Sum.inr.inj e)
        obtain rfl := Subtype.ext (F.eq_of_proj_eq_of_mem u.2 v.2 (hinr hu) (hinr hv)
          (congrArg Subtype.val e₁))
        rfl
    · rw [hσ]
      have hnb : (X.next b').1 = .inl (G.σ (G.τ (G.σ a))) :=
        hnext b' _ (dif_neg F.head_next_notMem) (hinl _)
      intro x h₁ h₂
      show F.graph.blowUp.next (F.blowUpProj x.1) = _
      rcases x with ⟨d | ⟨u, _ | _⟩, hx⟩
      · have h₁' : G.τ d ≠ a := fun e =>
          h₁ (Subtype.ext (congrArg Sum.inl (by rw [← e, G.τ_τ])))
        by_cases hd : G.τ d ∈ G.marked
        · have hn := hnext ⟨.inl d, hx⟩ (.inr (⟨G.τ d, hd⟩, true)) (dif_pos hd) (hinr' h₁')
          rw [if_neg fun e => Sum.inr_ne_inl (hn.symm.trans (congrArg Subtype.val e))]
          show _ = F.blowUpProj (X.next ⟨.inl d, hx⟩).1
          rw [hn]
          exact F.next_blowUpProj_inl_of_mem hd
        · have hn := hnext ⟨.inl d, hx⟩ (.inl (G.σ (G.τ d))) (dif_neg hd) (hinl _)
          refine (F.next_blowUpProj_inl_of_notMem hd h₁' fun e =>
            h₂ (Subtype.ext (congrArg Sum.inl e))).trans ?_
          rw [foldStep]
          split_ifs with k k' k'
          · show _ = F.blowUpProj (X.next b').1
            rw [hnb]
          · exact absurd (Subtype.ext (hn.trans (congrArg Sum.inl k))) k'
          · exact absurd (Sum.inl.inj (hn.symm.trans (congrArg Subtype.val k'))) k
          · show _ = F.blowUpProj (X.next ⟨.inl d, hx⟩).1
            rw [hn]
      · have hua : u.1 ≠ a := hinr hx
        have hv : G.σ⁻¹ u.1 ∈ G.marked := by
          rw [← G.σ_mem_marked]
          simp [u.2]
        by_cases hub : G.σ⁻¹ u.1 = a
        · -- past the collapsed piece
          have hu : u.1 = G.σ a := Equiv.Perm.inv_eq_iff_eq.1 hub
          have hp : G.σ⁻¹ a ∈ G.marked := by rw [← G.σ_mem_marked]; simp [ha]
          have hpa : G.σ⁻¹ a ≠ a := fun e => F.ne_next (Equiv.Perm.inv_eq_iff_eq.1 e)
          have hn : (X.next ⟨.inr (u, false), hx⟩).1 = .inr (⟨G.σ⁻¹ a, hp⟩, false) := by
            exact hskip (.inr (u, true)) (G.blowUp.τ c) _
              (congrArg Sum.inr (Prod.ext (Subtype.ext hub) rfl)) (Or.inr rfl)
              (by rw [G.blowUp.τ_τ]; rfl) (hinr' hpa)
          rw [if_neg fun e => Sum.inr_ne_inl (hn.symm.trans (congrArg Subtype.val e))]
          show _ = F.blowUpProj (X.next ⟨.inr (u, false), hx⟩).1
          rw [hn]
          have hpr : F.blowUpProj (.inr (u, false)) = F.blowUpProj (.inr (⟨a, ha⟩, false)) :=
            congrArg Sum.inr (Prod.ext (Subtype.ext (show F.proj u.1 = F.proj a by
              rw [hu, F.proj_next])) rfl)
          show F.graph.blowUp.next (F.blowUpProj (.inr (u, false))) = _
          rw [hpr]
          exact F.next_blowUpProj_inr_false ⟨a, ha⟩ ⟨_, hp⟩ (by simp) hpa
        · have hn := hnext ⟨.inr (u, false), hx⟩ (.inr (⟨G.σ⁻¹ u.1, hv⟩, false)) rfl (hinr' hub)
          rw [if_neg fun e => Sum.inr_ne_inl (hn.symm.trans (congrArg Subtype.val e))]
          show _ = F.blowUpProj (X.next ⟨.inr (u, false), hx⟩).1
          rw [hn]
          exact F.next_blowUpProj_inr_false u ⟨_, hv⟩ (by simp) hub
      · have hn := hnext ⟨.inr (u, true), hx⟩ (.inl (G.σ u.1)) rfl (hinl _)
        rw [if_neg fun e => F.head_notMem ((Sum.inl.inj (hn.symm.trans (congrArg Subtype.val
          (e : X.next ⟨.inr (u, true), hx⟩ = X.τ a')))) ▸ (G.σ_mem_marked _).2 u.2)]
        show _ = F.blowUpProj (X.next ⟨.inr (u, true), hx⟩).1
        rw [hn]
        exact F.next_blowUpProj_inr_true u (hinr hx)
  obtain ⟨Φ₁, h₁⟩ := hq.exists_isInducedBy
  obtain ⟨Φ₂, h₂⟩ := hmerge.exists_isInducedBy
  obtain ⟨Q, hQ⟩ := q.exists_isSpaceMap
  obtain ⟨W, hW⟩ := w.exists_isSpaceMap
  obtain ⟨P, hP⟩ := pb.exists_isSpaceMap
  refine ⟨_, h₁.comp h₂ hQ hW hP (WalkMap.homotopic_comp (g := q) (g' := w) (w := pb)
    (fun z => ?_) (fun z => ?_) hQ hW hP)⟩
  · show F.graph.blowUp.SameVertex (pb.base z) (F.blowUpProj (q.base z).1)
    refine SameVertex.trans ?_ (hb ▸ F.sameVertex_blowUpBase _ (hne (q.base z).2) :)
    by_cases k : G.blowUp.OnEdge c z
    · exact (hpe z (atEnds_of_onEdge k)).symm.trans (hpe _ (hqn z k).2)
    · rw [(hqk z k).2]
  · refine PathEquiv.of_eq ?_
    by_cases k : G.blowUp.OnEdge c z
    · rw [hpn z k, (hqn z k).1]
      rfl
    · rw [hpk z k, (hqk z k).1]
      rfl

/-- **Folds are realised.** -/
theorem isRealised_foldMap : F.foldMap.IsRealised := by
  obtain ⟨pb, hw, hb⟩ := F.foldMap.exists_blowUpMap
  by_cases ha : a ∈ G.marked
  · obtain ⟨Φ, hΦ⟩ := F.exists_isInducedBy_of_mem ha hw hb
    exact (isRealised_iff _).2 ⟨Φ, pb, hw, hb, hΦ⟩
  · obtain ⟨Φ, hΦ⟩ := F.exists_isInducedBy_of_notMem ha hw hb
    exact (isRealised_iff _).2 ⟨Φ, pb, hw, hb, hΦ⟩

end FatMap.IsFoldable

end FatGraph

end Surface

end
