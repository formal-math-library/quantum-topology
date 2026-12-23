import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Leading
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PrunedChildFrame
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PushPattern

/-!
# Children of a frame with a small body

Let a screen of a frame bound a body without negative pieces, and let pushes at mouths on its side
remove more sutures than the index of the body exceeds a collar index with the same labels. Then
the pruned frames of the children, pushed at these mouths, are lower in the leading entries.

## Main results

* `Canon.Sutured.Frame.leadingLT_of_not_surjective`
* `Canon.Sutured.Frame.IsTransversal.eventually_exists_lower_of_bodyIndex_lt`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- A frame whose labels are those of some of the cores only is lower. -/
theorem Frame.leadingLT_of_not_surjective {P' : Piece N} {G : Frame O P'} {F F₀ : Frame O P}
    {σ : Fin G.card → Fin F.card} (hσ : Injective σ) (hlab : ∀ j, G.label j = F.label (σ j))
    {k₀ : Fin F.card} (hk₀ : ∀ j, σ j ≠ k₀)
    (h₀ : Finset.univ.val.map F.label = Finset.univ.val.map F₀.label) :
    Frame.LeadingLT O G.leading F₀.leading := by
  classical
  refine Prod.Lex.left _ _ ⟨Finset.univ.val.map G.label,
    0, (Finset.univ \ Finset.univ.map ⟨σ, hσ⟩).val.map F.label, ?_, (add_zero _).symm, ?_,
    fun y hy => absurd hy (Multiset.notMem_zero y)⟩
  · intro h0
    rw [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 (h0 (Finset.mem_univ k₀))
    exact hk₀ j hj
  · rw [← h₀]
    conv_lhs => rw [show (Finset.univ : Finset (Fin F.card)).val =
        (Finset.univ.map ⟨σ, hσ⟩).val + (Finset.univ \ Finset.univ.map ⟨σ, hσ⟩).val by
      rw [← Finset.disjUnion_val _ _ Finset.disjoint_sdiff, Finset.disjUnion_eq_union,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]]
    rw [Multiset.map_add, Finset.map_val, Multiset.map_map]
    exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun j _ => (hlab j).symm) rfl

/-- Frames whose cores correspond one to one have the same labels. -/
theorem Frame.map_label_eq {P' : Piece N} {G : Frame O P'} {F : Frame O P}
    {σ : Fin G.card → Fin F.card} (hσ : Bijective σ) (hlab : ∀ j, G.label j = F.label (σ j)) :
    Finset.univ.val.map G.label = Finset.univ.val.map F.label := by
  rw [← Finset.map_univ_equiv (Equiv.ofBijective σ hσ), Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => hlab k

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- A slid frame with a strictly smaller body: at small widths each child has a frame lower in the
leading entries. -/
theorem Frame.IsTransversal.eventually_exists_lower_of_bodyIndex_lt [SimplyConnectedSpace N]
    {F F₁ : Frame O P} {φ : N → ℂ} (hF : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hlab : Finset.univ.val.map F.label = Finset.univ.val.map F₁.label)
    {T : Set N} (hT : T ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1}) (hTc : IsClosed T)
    (harcs : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ T)
    (hvis : ∀ x ∈ T, x ∈ closure (F.body T))
    (hbody : ∀ z ∈ F.body T, ∀ (s τ : ℝ) (R : Set N), ¬ F.IsPocket φ z s τ R)
    {ι : Type} [Fintype ι] {i : ι → Fin F.card} {n : ι → ℕ} {c : ∀ a, Fin (n a) → ℝ}
    {e : ι → OpenPartialHomeomorph (ℂ × ℝ) N} (hpat : ∀ a, F.HasPushPattern φ (i a) (c a) (e a))
    (hdisj : Pairwise fun a b => Disjoint (e a '' pushBox) (e b '' pushBox))
    (hlt : F.bodyIndex φ T < F₁.collarIndex + ∑ a, n a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∃ F' : Frame O P',
      Frame.LeadingLT O F'.leading F₁.leading := by
  filter_upwards [hF.eventually_exists_prunedFrame hφ hN hm hE hchild hinc,
    hF.eventually_collarIndex_le_bodyIndex hφ hT hTc harcs hN hm hE hchild hvis hbody,
    Filter.eventually_all.2 fun a => (hpat a).eventually_hasPushBox hφ hF]
    with ε hexists hcollar hbox P' hP'
  obtain ⟨G, hG⟩ := hexists P' hP'
  obtain ⟨⟨σ, hσinj, hσ, -⟩, -⟩ := id hG
  by_cases hall : Surjective σ
  swap
  · obtain ⟨k₀, hk₀⟩ := not_forall.1 hall
    exact ⟨G, Frame.leadingLT_of_not_surjective hσinj (fun j => (hσ j).2) (not_exists.1 hk₀) hlab⟩
  choose j hj using fun a => hall (i a)
  choose c' e' hbox' hsub using fun a =>
    hbox a P' hP' G hG (j a) (by rw [(hσ (j a)).1, hj a])
  obtain ⟨G', hlab', hcol', -, -, -⟩ := Frame.exists_pushAcross hbox'
    fun a b hab => (hdisj hab).mono (hsub a) (hsub b)
  have hub := hcollar P' hP' G hG
  refine ⟨G', ?_⟩
  simp only [Frame.LeadingLT, Frame.leading, Prod.lex_def, hlab',
    Frame.map_label_eq ⟨hσinj, hall⟩ fun j => (hσ j).2, hlab]
  exact .inr ⟨trivial, .inl (by omega)⟩

end Canon.Sutured

end
