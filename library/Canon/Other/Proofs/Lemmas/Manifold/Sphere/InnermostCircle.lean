import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Mathlib.Data.Set.Card

/-!
# Innermost circles on a sphere

Of finitely many disjoint circles on a topological sphere one bounds a disc on it whose inside
misses all of them.

## Main results

* `Canon.exists_disc_avoiding_circles`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- Of finitely many disjoint circles on a sphere one bounds a disc there whose inside misses
all of them. -/
theorem exists_disc_avoiding_circles {X : Type*} [TopologicalSpace X] [T2Space X] {Z : Set X}
    (e : Z ≃ₜ Sphere2) {F : Set (Set X)} (hfin : F.Finite) (hne : F.Nonempty)
    (hcirc : ∀ C ∈ F, ∃ γ : Circle → X, Continuous γ ∧ Injective γ ∧ range γ = C)
    (hsub : ∀ C ∈ F, C ⊆ Z) (hd : F.PairwiseDisjoint id) :
    ∃ f : planeDisc → X, IsEmbedding f ∧ range f ⊆ Z ∧ f '' {p | ‖p.1‖ = 1} ∈ F ∧
      ∀ C ∈ F, Disjoint C (f '' {p | ‖p.1‖ < 1}) := by
  classical
  let met : (planeDisc → X) → Set (Set X) := fun f =>
    {C ∈ F | (C ∩ f '' {p | ‖p.1‖ < 1}).Nonempty}
  let P : ℕ → Prop := fun n => ∃ f g : planeDisc → X, ∃ C ∈ F, IsEmbedding f ∧ IsEmbedding g ∧
    f '' {p | ‖p.1‖ = 1} = C ∧ g '' {p | ‖p.1‖ = 1} = C ∧
    range f ∩ range g ⊆ C ∧ range f ∪ range g = Z ∧ (met f).ncard = n
  have hex : ∃ n, P n := by
    obtain ⟨C, hC⟩ := hne
    obtain ⟨γ, hγ, hγi, rfl⟩ := hcirc C hC
    obtain ⟨f, g, h⟩ := exists_discs_of_homeomorph_sphere e hγ hγi (hsub _ hC)
    exact ⟨_, f, g, _, hC, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  obtain ⟨f, g, C, hC, hf, hg, hfr, hgr, hfg, hZ, hn⟩ := Nat.find_spec hex
  refine ⟨f, hf, hZ ▸ subset_union_left, hfr ▸ hC, ?_⟩
  by_contra! hmeet
  obtain ⟨C', hC', hmeet⟩ := hmeet
  obtain ⟨y, hyC', p, hp, rfl⟩ := not_disjoint_iff.1 hmeet
  have hout : ∀ q : planeDisc, ‖q.1‖ < 1 → f q ∉ C := fun q hq h => by
    rw [← hfr] at h
    obtain ⟨q', hq', he⟩ := h
    rw [hf.injective he] at hq'
    exact hq.ne hq'
  have hne' : C' ≠ C := fun h => hout p hp (h ▸ hyC')
  have hdisj : Disjoint C' C := hd hC' hC hne'
  have hclosed : ∀ {k : planeDisc → X}, IsEmbedding k → IsClosed (range k) := fun hk =>
    (isCompact_range hk.continuous).isClosed
  have hpre : ∀ {k : planeDisc → X}, IsEmbedding k → IsPreconnected (range k) := fun hk => by
    have : ConnectedSpace planeDisc := Subtype.connectedSpace
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, by simp⟩)
    exact isPreconnected_range hk.continuous
  obtain ⟨γ, hγ, hγi, rfl⟩ := hcirc C' hC'
  have hC'f : range γ ⊆ range f := by
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hγ)) _ _
      (hclosed hf) (hclosed hg) (hZ.symm ▸ hsub _ hC') ?_).resolve_right fun h => hout p hp
        (hfg ⟨mem_range_self p, h hyC'⟩)
    exact eq_empty_iff_forall_notMem.2 fun x hx =>
      disjoint_left.1 hdisj hx.1 (hfg hx.2)
  have hC'g : Disjoint (range γ) (range g) := disjoint_left.2 fun x hx hxg =>
    disjoint_left.1 hdisj hx (hfg ⟨hC'f hx, hxg⟩)
  obtain ⟨f₁, g₁, hf₁, hg₁, hfr₁, hgr₁, hfg₁, hZ₁⟩ :=
    exists_discs_of_homeomorph_sphere e hγ hγi (hsub _ hC')
  have hcases := (isPreconnected_iff_subset_of_disjoint_closed.1 (hpre hg)) _ _ (hclosed hf₁)
    (hclosed hg₁) (by rw [hZ₁, ← hZ]; exact subset_union_right)
    (eq_empty_iff_forall_notMem.2 fun x hx => disjoint_left.1 hC'g (hfg₁ hx.2) hx.1)
  -- the disc on the other side has fewer circles inside
  have key : ∀ a b : planeDisc → X, IsEmbedding a → IsEmbedding b →
      a '' {p | ‖p.1‖ = 1} = range γ → b '' {p | ‖p.1‖ = 1} = range γ →
      range a ∩ range b ⊆ range γ → range a ∪ range b = Z → range g ⊆ range b → False := by
    intro a b ha hb har hbr hab hab' hgb
    have hin : range a ⊆ f '' {p | ‖p.1‖ < 1} := fun x hx => by
      have hxg : x ∉ range g := fun hxg => disjoint_left.1 hC'g (hab ⟨hx, hgb hxg⟩) hxg
      obtain ⟨q, rfl⟩ : x ∈ range f :=
        ((hZ.symm ▸ hab' ▸ Or.inl hx : x ∈ range f ∪ range g)).resolve_right hxg
      refine ⟨q, (mem_closedBall_zero_iff.1 q.2).lt_of_ne fun hq => hxg ?_, rfl⟩
      obtain ⟨q', -, hq'⟩ : f q ∈ g '' {p | ‖p.1‖ = 1} := hgr ▸ hfr ▸ mem_image_of_mem f hq
      exact ⟨q', hq'⟩
    have hlt : met a ⊂ met f := by
      refine ssubset_iff_exists.2 ⟨fun D hD => ?_, range γ, ⟨hC', _, hyC', p, hp, rfl⟩, ?_⟩
      · obtain ⟨hDF, x, hxD, hxa⟩ := hD
        exact ⟨hDF, x, hxD, hin (image_subset_range _ _ hxa)⟩
      · rintro ⟨-, x, hxγ, q, hq, rfl⟩
        rw [← har] at hxγ
        obtain ⟨q', hq', he⟩ := hxγ
        rw [ha.injective he] at hq'
        exact hq.ne hq'
    exact Nat.find_min hex ((ncard_lt_ncard hlt (hfin.subset fun D hD => hD.1)).trans_eq hn)
      ⟨a, b, _, hC', ha, hb, har, hbr, hab, hab', rfl⟩
  rcases hcases with h | h
  · exact key g₁ f₁ hg₁ hf₁ hgr₁ hfr₁ (inter_comm _ _ ▸ hfg₁) (union_comm _ _ ▸ hZ₁) h
  · exact key f₁ g₁ hf₁ hg₁ hfr₁ hgr₁ hfg₁ hZ₁ h

end Canon

end
