/-
The rotation of a folded graph at the merged head.
-/
import Canon.Lemmas.Surface.FatGraph.Fold

/-!
# The rotation at the merged head

At the vertex into which the two heads of a fold are merged, the rotation reads the darts of the
first head after the merged dart and then those of the second one.

* `Surface.FatGraph.FatMap.IsFoldable.σ_proj_step`: the rotation at all darts but two.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- A dart followed by another at its vertex, with none between, is sent to it by the rotation. -/
theorem σ_eq_of_no_btw {x y : G.Dart} (hxy : G.SameVertex x y) (hne : x ≠ y)
    (h : ∀ z, ¬ G.Btw x z y) : G.σ x = y :=
  by_contra fun k => h _ (btw_σ hxy hne k)

/-- A dart which is alone at its vertex is fixed. -/
theorem σ_eq_of_alone {x : G.Dart} (h : ∀ z, G.SameVertex x z → z = x) : G.σ x = x :=
  h _ (sameVertex_σ x)

namespace FatMap.IsFoldable

variable {h : FatMap G H} {a : G.Dart} (F : h.IsFoldable a) {u z : G.Dart}

/-- No dart of the vertex of a dart lies between it and the next one. -/
theorem not_ord_next (hz : G.SameVertex u z) (hu : z ≠ u) (hv : z ≠ G.σ u) :
    ¬ Ord h u z (G.σ u) := fun k => by
  have hO := isCyclicOrder_ord h
  exact hO.asymm k (hO.rotate (h.ordered (h.first _) (h.first _) (h.first _) rfl rfl rfl
    (btw_σ hz hu.symm hv.symm)))

include F in
/-- Nothing lies between the two merged darts at the heads. -/
theorem not_ord_heads (w : G.Dart) : ¬ Ord h (G.τ (G.σ a)) w (G.τ a) :=
  F.adjacent (by rw [merge_τ, merge_τ]; simp [merge, F.ne_next, F.ne_τ]) (F.less_rev F.lt_next)

include F in
/-- A dart of the other head lies between neighbours at one head only if its folded dart does,
which it does not. -/
theorem not_ord_next_of_other {e e' : G.Dart} (hee : merge G a e = merge G a e')
    (hz : G.SameVertex e z) (hu : G.SameVertex e' u) (hne : ¬ G.SameVertex e e')
    (he : (e = G.τ a ∧ e' = G.τ (G.σ a)) ∨ (e = G.τ (G.σ a) ∧ e' = G.τ a))
    (hu' : u ≠ G.τ (G.σ a)) (hσ : G.σ u ≠ G.τ a) :
    ¬ Ord h u z (G.σ u) := by
  intro k
  have hO := isCyclicOrder_ord h
  have hne₁ : ∀ {p q : G.Dart}, G.SameVertex e p → G.SameVertex e' q → p ≠ q := fun hp hq c =>
    hne (hp.trans (by rw [c]; exact hq.symm))
  have hσu : G.SameVertex e' (G.σ u) := hu.trans (sameVertex_σ u)
  -- the fold dart of the other head lies there as well
  have k₁ : Ord h u e (G.σ u) := by
    by_cases hze : z = e
    · exact hze ▸ k
    refine (hO.total ((hO.mem k).1.trans (F.merged_over (Or.inl hz.symm))) (hO.mem k).2
      (hne₁ (SameVertex.refl G e) hu).symm (hne₁ (SameVertex.refl G e) hσu)
      (hO.ne₁₃ k)).resolve_right fun k' => ?_
    refine h.noncrossing (h.first u) (h.first z) (h.first (G.σ u)) (h.first e)
      (Or.inl ⟨rfl, rfl, sameVertex_σ u⟩) (Or.inl ⟨rfl, rfl, hz.symm⟩) (fun c => ?_) k
      k'
    exact hne ((hz.trans (c.elim (fun c => c.2.2.symm) fun c => absurd rfl c.1)).trans hu.symm)
  by_cases h₁ : e' = u
  · -- the folded dart would lie just after `u`
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu' h₁.symm
    · subst h₁
      exact F.not_ord_heads _ (hO.rotate k₁)
  by_cases h₂ : e' = G.σ u
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← h₂] at k₁
      exact F.not_ord_heads _ (hO.rotate (hO.rotate k₁))
    · exact hσ h₂.symm
  exact not_ord_next hu.symm h₁ h₂
    (hO.rotate (hO.rotate (F.ord_congr hee h₂ h₁ (hO.rotate k₁))))

include F in
/-- Neighbours at a head which are not the fold darts stay neighbours among the merged darts. -/
theorem not_ord_next_of_head (hu : IsHead G a u) (hz : IsHead G a z) (h₁ : z ≠ u)
    (h₂ : z ≠ G.σ u) (hu' : u ≠ G.τ (G.σ a)) (hσ : G.σ u ≠ G.τ a) :
    ¬ Ord h u z (G.σ u) := by
  rcases hu with hu | hu <;> rcases hz with hz | hz
  · exact not_ord_next (hu.symm.trans hz) h₁ h₂
  · exact F.not_ord_next_of_other (e := G.τ (G.σ a)) (e' := G.τ a)
      (by rw [merge_τ, merge_τ]; simp [merge, F.ne_next, F.ne_τ]) hz hu
      (fun c => F.heads c.symm) (Or.inr ⟨rfl, rfl⟩) hu' hσ
  · exact F.not_ord_next_of_other (e := G.τ a) (e' := G.τ (G.σ a))
      (by rw [merge_τ, merge_τ]; simp [merge, F.ne_next, F.ne_τ]) hz hu
      F.heads (Or.inl ⟨rfl, rfl⟩) hu' hσ
  · exact not_ord_next (hu.symm.trans hz) h₁ h₂

include F in
/-- The strand of the first fold dart, that of the dart after the second and that of the dart
before the first are in this order, as the two heads do not cross. -/
theorem not_ord_cross (hσ : G.σ u = G.τ a) (hu : u ≠ G.τ a) :
    ¬ Ord h (G.τ a) (G.σ (G.τ (G.σ a))) u := by
  intro k
  have hO := isCyclicOrder_ord h
  have hxu : G.SameVertex (G.τ a) u := hσ ▸ (sameVertex_σ u).symm
  have hne : ∀ {p q : G.Dart}, G.SameVertex (G.τ a) p → G.SameVertex (G.τ (G.σ a)) q → q ≠ p :=
    fun hp hq c => F.heads (hp.trans (c ▸ hq.symm))
  have hm := F.merged_over (Or.inr ⟨isHead_right G a, isHead_left G a⟩)
  have hor : Ord h (G.τ (G.σ a)) (G.τ a) u := (hO.total hm (hm.trans (F.merged_over (Or.inl hxu)))
    (hne (SameVertex.refl G _) (SameVertex.refl G _)) hu.symm
    (hne hxu (SameVertex.refl G _))).resolve_right fun k' =>
      F.not_ord_heads u (hO.rotate (hO.rotate k'))
  exact h.noncrossing (h.first u) (h.first (G.τ (G.σ a))) (h.first (G.τ a))
    (h.first (G.σ (G.τ (G.σ a)))) (Or.inl ⟨rfl, rfl, hxu.symm⟩)
    (Or.inl ⟨rfl, rfl, sameVertex_σ _⟩)
    (fun c => F.heads (hxu.trans (c.elim (fun c => c.2.2) fun c => absurd rfl c.1)))
    (hO.rotate (hO.rotate hor)) k

include F in
/-- From the dart before the first fold dart the rotation passes to the one after the second. -/
theorem not_ord_last (hσ : G.σ u = G.τ a) (hz : IsHead G a z) (h₁ : merge G a z ≠ merge G a u)
    (h₂ : merge G a z ≠ merge G a (G.σ (G.τ (G.σ a)))) :
    ¬ Ord h u z (G.σ (G.τ (G.σ a))) := by
  intro k
  have hO := isCyclicOrder_ord h
  have hee : merge G a (G.τ (G.σ a)) = merge G a (G.τ a) := by
    rw [merge_τ, merge_τ]; simp [merge, F.ne_next, F.ne_τ]
  have hne : ∀ {p q : G.Dart}, G.SameVertex (G.τ a) p → G.SameVertex (G.τ (G.σ a)) q → q ≠ p :=
    fun hp hq c => F.heads (hp.trans (c ▸ hq.symm))
  have hxu : G.SameVertex (G.τ a) u := hσ ▸ (sameVertex_σ u).symm
  have hyv := sameVertex_σ (G.τ (G.σ a))
  have alone : ∀ {p q : G.Dart}, G.σ p = p → G.SameVertex p q → q = p := fun hp hq => by
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hq
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hp] at hn
    exact hn.symm
  have hz₁ : z ≠ u := fun c => h₁ (by rw [c])
  have hz₂ : z ≠ G.σ (G.τ (G.σ a)) := fun c => h₂ (by rw [← c])
  by_cases hux : u = G.τ a
  · -- the first head has only one dart
    subst hux
    rcases hz with hz | hz
    · exact hz₁ (alone hσ hz)
    have hzy : z ≠ G.τ (G.σ a) := fun c => h₁ (by rw [c, hee])
    by_cases hvy : G.σ (G.τ (G.σ a)) = G.τ (G.σ a)
    · exact hzy (alone hvy hz)
    exact not_ord_next hz hzy hz₂ (F.ord_congr hee.symm hzy.symm (Ne.symm hvy) k)
  by_cases hvy : G.σ (G.τ (G.σ a)) = G.τ (G.σ a)
  · -- the second head has only one dart
    rw [hvy] at k h₂ hz₂
    rcases hz with hz | hz
    · have hzx : z ≠ G.τ a := fun c => h₂ (by rw [c, hee])
      refine not_ord_next (h := h) (hxu.symm.trans hz) hz₁ (hσ.symm ▸ hzx) ?_
      rw [hσ]
      exact hO.rotate (F.ord_congr hee (Ne.symm hux) hzx.symm (hO.rotate (hO.rotate k)))
    · exact hz₂ (alone hvy hz)
  rcases hz with hz | hz
  · refine F.not_ord_cross hσ hux (hO.rotate ?_)
    by_cases hzx : z = G.τ a
    · exact hzx ▸ k
    exact hO.trans (hσ ▸ h.ordered (h.first u) (h.first (G.σ u)) (h.first z) rfl rfl rfl
      (btw_σ (hxu.symm.trans hz) hz₁.symm (hσ.symm ▸ Ne.symm hzx))) k
  · refine F.not_ord_cross hσ hux (F.ord_congr hee ?_ (Ne.symm hux) ?_)
    · exact (hne (SameVertex.refl G _) hyv).symm
    by_cases hzy : z = G.τ (G.σ a)
    · exact hO.rotate (hzy ▸ k)
    have k₁ : Ord h (G.τ (G.σ a)) (G.σ (G.τ (G.σ a))) z :=
      h.ordered (h.first _) (h.first _) (h.first _) rfl rfl rfl
        (btw_σ hz (Ne.symm hzy) hz₂.symm)
    exact hO.rotate (hO.rotate (hO.trans (hO.rotate (hO.rotate k)) (hO.rotate k₁)))

/-- The dart after a dart in the folded graph, in the darts of the given one. -/
def foldStep (G : FatGraph) (a u : G.Dart) : G.Dart :=
  if G.σ u = G.τ a then G.σ (G.τ (G.σ a)) else G.σ u

/-- **The rotation of the folded graph**, at all darts but the first fold dart and the second
head. -/
theorem σ_proj_step (hu : u ≠ a) (hu' : u ≠ G.τ (G.σ a)) :
    F.graph.σ (F.proj u) = F.proj (foldStep G a u) := by
  by_cases hh : IsHead G a u
  swap
  · rw [foldStep, if_neg (fun e : G.σ u = G.τ a =>
      hh (Or.inl (e ▸ (sameVertex_σ u).symm))), F.σ_proj hu hh]
  have hv : IsHead G a (foldStep G a u) := by
    unfold foldStep
    split_ifs
    · exact (isHead_right G a).congr (sameVertex_σ _)
    · exact hh.congr (sameVertex_σ u)
  by_cases hone : merge G a u = merge G a (foldStep G a u)
  · -- only possible when both heads have one dart
    rw [← F.proj_eq_iff.2 hone]
    have hpair : u = G.τ a ∧ foldStep G a u = G.τ (G.σ a) ∨ u = foldStep G a u := by
      rcases merge_eq_merge hone with e | ⟨e, -⟩ | ⟨-, e⟩ | e | ⟨e, -⟩
      · exact Or.inr e
      · exact absurd e hu
      · rw [e] at hv
        exact absurd hv fun k => k.elim (fun k => F.not_loop k.symm) fun k =>
          F.not_loop_next ((sameVertex_σ a).symm.trans k.symm)
      · exact Or.inl e
      · exact absurd e hu'
    have hboth : G.σ (G.τ a) = G.τ a ∧ G.σ (G.τ (G.σ a)) = G.τ (G.σ a) ∧ u = G.τ a := by
      unfold foldStep at hpair
      by_cases hc : G.σ u = G.τ a
      · rw [if_pos hc] at hpair
        rcases hpair with ⟨rfl, e'⟩ | e
        · exact ⟨hc, e', rfl⟩
        · exact absurd ((hc ▸ sameVertex_σ u : G.SameVertex u (G.τ a)).symm.trans
            (e ▸ (sameVertex_σ (G.τ (G.σ a))).symm :)) F.heads
      · rw [if_neg hc] at hpair
        rcases hpair with ⟨rfl, e'⟩ | e
        · exact absurd (e' ▸ sameVertex_σ (G.τ a) : G.SameVertex (G.τ a) (G.τ (G.σ a))) F.heads
        · have hfix : ∀ {w}, G.SameVertex u w → w = u := fun hw => by
            obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hw
            rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self e.symm] at hn
            exact hn.symm
          rcases hh with k | k
          · exact absurd (e.symm.trans (hfix k.symm).symm) hc
          · exact absurd (hfix k.symm).symm hu'
    obtain ⟨hx, hy, rfl⟩ := hboth
    refine σ_eq_of_alone fun w hw => ?_
    rw [← F.proj_val w] at hw ⊢
    rcases (F.proj_merged_iff.1 hw) with k | ⟨-, k⟩
    · obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq k
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx] at hn
      rw [← hn]
    rcases k with k | k
    · obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq k
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx] at hn
      rw [← hn]
    · obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq k
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hy] at hn
      exact F.proj_eq_iff.2 (by rw [← hn, merge_τ, merge_τ]; simp [merge, F.ne_next, F.ne_τ])
  refine σ_eq_of_no_btw (F.proj_merged_iff.2 (Or.inr ⟨hh, hv⟩))
    (fun c => hone (F.proj_eq_iff.1 c)) fun w hw => ?_
  obtain ⟨k, hm, -⟩ := (F.btw_iff _ _ _).1 hw
  have hne := hw.ne
  rw [← F.proj_val w] at k hne hm
  have hhead : IsHead G a w.1 := by
    rw [F.proj_val] at hm
    rcases (equivalence_merged G a).trans (merged_merge G a u) hm with c | c
    · exact hh.congr c
    · exact c.2
  have k' := (F.ord_merge_iff (fun c => hne.1 (Subtype.ext c)) (fun c => hne.2.1 (Subtype.ext c))
    fun c => hne.2.2 (Subtype.ext c)).1 k
  unfold foldStep at k' hne
  split_ifs at k' hne with hc
  · exact F.not_ord_last hc hhead (fun c => hne.1 (Subtype.ext c.symm))
      (fun c => hne.2.1 (Subtype.ext c)) k'
  · exact F.not_ord_next_of_head hh hhead (fun c => hne.1 (by rw [c]))
      (fun c => hne.2.1 (by rw [c])) hu' hc k'

end FatMap.IsFoldable

end FatGraph

end Surface

end
