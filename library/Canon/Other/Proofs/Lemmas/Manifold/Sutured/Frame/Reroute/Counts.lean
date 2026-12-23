import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PushAcross
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Frame
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The counts after a rerouting

The new discs are the other discs and the components of what stays with the patches, and these
components share the crossings of the disc. If they are two or more, the crossings of the squares
drop or they are equal and the total index drops; a single one counts as the disc did.

## Main results

* `Canon.Sutured.Frame.Smoothed.lt_or_single`
* `Canon.Sutured.Frame.Smoothed.finsum_eq_of_single`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The components of what stays with the patches that reach a core are at most one, and there is
one just when the disc reaches a core. -/
theorem IsReroute.bottom_unique (h : F.IsReroute b s D B G X) :
    ((∃ C ∈ connectedComponentIn (B ∪ G) '' (B ∪ G), ∃ i, (C ∩ {y | F.core i y = 0}).Nonempty) ↔
      ∃ i, (D ∩ {y | F.core i y = 0}).Nonempty) ∧
    {C ∈ connectedComponentIn (B ∪ G) '' (B ∪ G) |
      ∃ i, (C ∩ {y | F.core i y = 0}).Nonempty}.Subsingleton := by
  have hB : ∀ i, ∀ y ∈ B ∪ G, F.core i y = 0 → y ∈ B := fun i y hy hi =>
    hy.resolve_right fun hG => (h.core_neg y (.inr hG) i).ne hi
  have hB' : ∀ i, ∀ y ∈ D, F.core i y = 0 → y ∈ B := fun i y hy hi =>
    by_contra fun hn => (h.core_neg y (.inl ⟨hy, hn⟩) i).ne hi
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, ⟨x, -, rfl⟩, i, z, hz, hi⟩
    exact ⟨i, z, h.subset_disc (hB i z (connectedComponentIn_subset _ _ hz) hi), hi⟩
  · rintro ⟨i, z, hz, hi⟩
    exact ⟨_, mem_image_of_mem _ (Or.inl (hB' i z hz hi) : z ∈ B ∪ G), i, z,
      mem_connectedComponentIn (Or.inl (hB' i z hz hi) : z ∈ B ∪ G), hi⟩
  · rintro _ ⟨⟨x, -, rfl⟩, i, z, hz, hi⟩ _ ⟨⟨x', -, rfl⟩, i', z', hz', hi'⟩
    have hzD := h.subset_disc (hB i z (connectedComponentIn_subset _ _ hz) hi)
    have hb := F.isPreconnected_bottom z (F.subset_discSet h.mem_discs hzD)
    rw [F.eq_of_mem_discs h.mem_discs hzD] at hb
    have := hb.subset_connectedComponentIn (F := B ∪ G) ⟨hzD, i, hi⟩
      (fun y ⟨hy, j, hj⟩ => .inl (hB' j y hy hj))
      ⟨h.subset_disc (hB i' z' (connectedComponentIn_subset _ _ hz') hi'), i', hi'⟩
    rw [connectedComponentIn_eq hz, connectedComponentIn_eq this, ← connectedComponentIn_eq hz']

namespace Smoothed

variable (σ : F.Smoothed b s D B G X) (h : F.IsReroute b s D B G X)
include h

/-- The new discs with a property are carried onto the other discs and the components of what
stays with the patches that have it. -/
theorem image_discs (p : Set N → Prop) :
    (fun E => σ.shift '' E) '' {E ∈ (σ.frame h).discs | p (σ.shift '' E)} =
      {C ∈ F.discs \ {D} | p C} ∪ {C ∈ connectedComponentIn (B ∪ G) '' (B ∪ G) | p C} := by
  ext C
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hp⟩, rfl⟩
    change x ∈ discSet P F.core σ.disc at hx
    change p (σ.shift '' connectedComponentIn (discSet P F.core σ.disc) x) at hp
    rcases σ.shift_mem hx with hT | hT
    · refine .inl ⟨⟨?_, fun e => hT.2 ?_⟩, hp⟩
      · show σ.shift '' connectedComponentIn (discSet P F.core σ.disc) x ∈ F.discs
        rw [σ.image_component_of_other h hx hT]
        exact mem_image_of_mem _ hT.1
      · change σ.shift '' connectedComponentIn (discSet P F.core σ.disc) x = D at e
        exact e.subset (mem_image_of_mem _ (mem_connectedComponentIn hx))
    · refine .inr ⟨?_, hp⟩
      show σ.shift '' connectedComponentIn (discSet P F.core σ.disc) x ∈ _
      rw [σ.image_component_of_moved h hx hT]
      exact mem_image_of_mem _ hT
  · rintro (⟨⟨⟨z, hz, rfl⟩, hne⟩, hp⟩ | ⟨⟨z, hz, rfl⟩, hp⟩)
    · have hzD : z ∉ D := fun hd => hne (F.eq_of_mem_discs h.mem_discs hd)
      have hx : σ.shift.symm z ∈ discSet P F.core σ.disc := σ.mem_iff.2 (by
        rw [σ.shift.apply_symm_apply]; exact .inl (.inl ⟨hz, hzD⟩))
      have e := σ.image_component_of_other h hx (by
        rw [σ.shift.apply_symm_apply]; exact ⟨hz, hzD⟩)
      rw [σ.shift.apply_symm_apply] at e
      exact ⟨_, ⟨mem_image_of_mem _ hx, (congrArg p e).mpr hp⟩, e⟩
    · have hx : σ.shift.symm z ∈ discSet P F.core σ.disc := σ.mem_iff.2 (by
        rw [σ.shift.apply_symm_apply]
        exact hz.elim (fun hB => .inl (.inr hB)) .inr)
      have e := σ.image_component_of_moved h hx (by rwa [σ.shift.apply_symm_apply])
      rw [σ.shift.apply_symm_apply] at e
      exact ⟨_, ⟨mem_image_of_mem _ hx, (congrArg p e).mpr hp⟩, e⟩

/-- The components of what stays with the patches are finitely many. -/
theorem _root_.Canon.Sutured.Frame.IsReroute.finite_moved :
    (connectedComponentIn (B ∪ G) '' (B ∪ G)).Finite := by
  obtain ⟨σ, -⟩ := h.exists_smoothed isOpen_univ (subset_univ G)
  refine ((σ.frame h).finite_discs.image (fun E => σ.shift '' E)).subset ?_
  refine ((σ.image_discs h fun _ => True).symm.subset.trans
    (image_mono (sep_subset _ _))).trans' ?_
  exact fun C hC => .inr ⟨hC, trivial⟩

/-- A weight that the shift keeps adds up over the new discs with a property it keeps as over the
other discs and the components of what stays with the patches. -/
theorem finsum_discs (p : Set N → Prop) (hp : ∀ E, p (σ.shift '' E) ↔ p E) (w : Set N → ℕ)
    (hw : ∀ E, w (σ.shift '' E) = w E) :
    ∑ᶠ E ∈ {E ∈ (σ.frame h).discs | p E}, w E = (∑ᶠ C ∈ {C ∈ F.discs \ {D} | p C}, w C) +
      ∑ᶠ C ∈ {C ∈ connectedComponentIn (B ∪ G) '' (B ∪ G) | p C}, w C := by
  have hd : Disjoint {C ∈ F.discs \ {D} | p C}
      {C ∈ connectedComponentIn (B ∪ G) '' (B ∪ G) | p C} := by
    refine disjoint_left.2 ?_
    rintro C hC ⟨⟨x, hx, rfl⟩, -⟩
    obtain ⟨y, hyC, hyB⟩ := h.component_inter_kept_nonempty hx
    exact hC.1.2 ((F.eq_of_mem_discs hC.1.1 hyC).symm.trans
      (F.eq_of_mem_discs h.mem_discs (h.subset_disc hyB)))
  rw [← finsum_mem_union hd (F.finite_discs.subset fun C hC => hC.1.1)
      ((h.finite_moved).subset (sep_subset _ _)), ← σ.image_discs h p,
    finsum_mem_image (image_injective.2 σ.shift.injective).injOn]
  refine finsum_mem_congr (Set.ext fun E => and_congr_right fun _ => (hp E).symm) fun E _ => ?_
  exact (hw E).symm

omit [T2Space N] [SigmaCompactSpace N] in
/-- The disc weighs as before among all discs. -/
theorem _root_.Canon.Sutured.Frame.IsReroute.finsum_old (p : Set N → Prop) [Decidable (p D)]
    (w : Set N → ℕ) :
    ∑ᶠ E ∈ {E ∈ F.discs | p E}, w E =
      (∑ᶠ C ∈ {C ∈ F.discs \ {D} | p C}, w C) + if p D then w D else 0 := by
  have hfin : {C ∈ F.discs \ {D} | p C}.Finite := F.finite_discs.subset fun C hC => hC.1.1
  by_cases hp : p D
  · rw [if_pos hp, add_comm, ← finsum_mem_insert w (fun hm => hm.1.2 rfl) hfin]
    refine finsum_mem_congr (Set.ext fun E => ?_) fun _ _ => rfl
    by_cases hE : E = D
    · subst hE; exact iff_of_true ⟨h.mem_discs, hp⟩ (.inl rfl)
    · simp [hE]
  · rw [if_neg hp, add_zero]
    refine finsum_mem_congr (Set.ext fun E => ?_) fun _ _ => rfl
    by_cases hE : E = D
    · subst hE; exact iff_of_false (fun hm => hp hm.2) fun hm => hm.1.2 rfl
    · simp [hE]

/-- The components share the crossings of the disc. -/
theorem _root_.Canon.Sutured.Frame.IsReroute.ncard_crossings :
    (D ∩ P.sutures).ncard =
      ∑ᶠ C ∈ connectedComponentIn (B ∪ G) '' (B ∪ G), (C ∩ P.sutures).ncard := by
  have hin : ∀ z, z ∈ B ∪ G → z ∈ P.sutures → z ∈ D ∧ z ∈ B := fun z hz hs =>
    have hzB := hz.resolve_right fun hG => disjoint_left.1 h.disjoint_moved_sutures (.inr hG) hs
    ⟨h.subset_disc hzB, hzB⟩
  rw [← (h.finite_moved).ncard_biUnion (fun C hC => ?_) ?_]
  · congr 1
    ext z
    simp only [mem_iUnion₂, exists_prop]
    constructor
    · intro hz
      have : z ∈ B ∪ G := .inl (h.inter_sutures_subset hz)
      exact ⟨_, mem_image_of_mem _ this, mem_connectedComponentIn this, hz.2⟩
    · rintro ⟨_, ⟨x, -, rfl⟩, hz, hs⟩
      exact ⟨(hin z (connectedComponentIn_subset _ _ hz) hs).1, hs⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ hne
    exact disjoint_left.2 fun z hz hz' => hne
      ((connectedComponentIn_eq hz.1).trans (connectedComponentIn_eq hz'.1).symm)
  · obtain ⟨x, -, rfl⟩ := hC
    refine F.finite_discSet_inter_sutures.subset fun z hz => ⟨?_, hz.2⟩
    exact F.subset_discSet h.mem_discs (hin z (connectedComponentIn_subset _ _ hz.1) hz.2).1

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] h in
/-- A disc reaches a core where its image does. -/
theorem meets_iff (E : Set N) : (∃ i, (σ.shift '' E ∩ {y | F.core i y = 0}).Nonempty) ↔
    ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty :=
  exists_congr fun i => by rw [← σ.inter_core]

/-- With two components or more the crossings of the squares or else the total index fall. -/
theorem lt_or_single :
    ((σ.frame h).collarIndex < F.collarIndex) ∨
      ((σ.frame h).collarIndex = F.collarIndex ∧ (σ.frame h).total < F.total) ∨
      connectedComponentIn (B ∪ G) '' (B ∪ G) = {B ∪ G} := by
  classical
  set M := connectedComponentIn (B ∪ G) '' (B ∪ G)
  set meets : Set N → Prop := fun C => ∃ i, (C ∩ {y | F.core i y = 0}).Nonempty
  by_cases hone : M.Subsingleton
  · obtain ⟨z, hz⟩ := h.kept_nonempty
    refine .inr (.inr (eq_singleton_iff_unique_mem.2 ⟨?_, fun C hC => ?_⟩))
    · have e : B ∪ G = connectedComponentIn (B ∪ G) z := Subset.antisymm (fun y hy => by
        rw [hone (mem_image_of_mem _ (.inl hz : z ∈ B ∪ G)) (mem_image_of_mem _ hy)]
        exact mem_connectedComponentIn hy) (connectedComponentIn_subset _ _)
      exact ⟨z, .inl hz, e.symm⟩
    · obtain ⟨x, hx, rfl⟩ := hC
      refine Subset.antisymm (connectedComponentIn_subset _ _) fun y hy => ?_
      rw [hone (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)]
      exact mem_connectedComponentIn hy
  have hM := h.finite_moved
  set c : Set N → ℕ := fun C => (C ∩ P.sutures).ncard
  have hc : ∀ E, c (σ.shift '' E) = c E := fun E => by simp only [c, ← σ.inter_sutures]
  have hfree : ∀ C ∈ M, ¬ meets C → 2 ≤ c C := by
    rintro _ ⟨x, hx, rfl⟩ hn
    refine h.two_le_crossings x hx fun i => ?_
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hne => hn ⟨i, hne⟩
  have hsum : c D = ∑ C ∈ hM.toFinset, c C :=
    (h.ncard_crossings).trans (finsum_mem_eq_finite_toFinset_sum _ hM)
  have hcol : (σ.frame h).collarIndex = (∑ᶠ C ∈ {C ∈ F.discs \ {D} | meets C}, c C) +
      ∑ᶠ C ∈ {C ∈ M | meets C}, c C :=
    σ.finsum_discs h meets σ.meets_iff c hc
  have hcol0 : F.collarIndex = (∑ᶠ C ∈ {C ∈ F.discs \ {D} | meets C}, c C) +
      if meets D then c D else 0 := h.finsum_old meets c
  by_cases hD : meets D
  · left
    rw [hcol, hcol0, if_pos hD]
    refine Nat.add_lt_add_left ?_ _
    obtain ⟨C₀, hC₀, hm₀⟩ := h.bottom_unique.1.2 hD
    obtain ⟨C₁, hC₁, hne⟩ : ∃ C₁ ∈ M, C₁ ≠ C₀ := by
      by_contra! hall
      exact hone fun a ha a' ha' => (hall a ha).trans (hall a' ha').symm
    have hm₁ : ¬ meets C₁ := fun hm => hne (h.bottom_unique.2 ⟨hC₁, hm⟩ ⟨hC₀, hm₀⟩)
    rw [show {C ∈ M | meets C} = {C₀} from eq_singleton_iff_unique_mem.2 ⟨⟨hC₀, hm₀⟩,
      fun C hC => h.bottom_unique.2 hC ⟨hC₀, hm₀⟩⟩, finsum_mem_singleton, hsum,
      ← Finset.add_sum_erase _ _ (hM.mem_toFinset.2 hC₀)]
    refine Nat.lt_add_of_pos_right (lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hne, hM.mem_toFinset.2 hC₁⟩)))
    exact two_pos.trans_le (hfree C₁ hC₁ hm₁)
  · refine .inr (.inl ?_)
    have hno : ∀ C ∈ M, ¬ meets C := fun C hC hm => hD (h.bottom_unique.1.1 ⟨C, hC, hm⟩)
    refine ⟨?_, ?_⟩
    · rw [hcol, hcol0, if_neg hD, show {C ∈ M | meets C} = ∅ from
        eq_empty_of_forall_notMem fun C hC => hno C hC.1 hC.2, finsum_mem_empty]
    · have hfd : ∀ (F₁ : Frame O P), F₁.freeDiscs =
          {E ∈ F₁.discs | ¬ ∃ i, (E ∩ {y | F₁.core i y = 0}).Nonempty} := fun F₁ =>
        Set.ext fun E => ⟨fun he => ⟨he.1, fun hm => he.2 ⟨he.1, hm⟩⟩,
          fun he => ⟨he.1, fun hq => he.2 hq.2⟩⟩
      have ht : (σ.frame h).total =
          (∑ᶠ C ∈ {C ∈ F.discs \ {D} | ¬ meets C}, (c C - 2)) +
            ∑ᶠ C ∈ {C ∈ M | ¬ meets C}, (c C - 2) := by
        rw [total, hfd]
        exact σ.finsum_discs h (fun C => ¬ meets C) (fun E => not_congr (σ.meets_iff E))
          (fun C => c C - 2) fun E => by rw [hc]
      have ht0 : F.total = (∑ᶠ C ∈ {C ∈ F.discs \ {D} | ¬ meets C}, (c C - 2)) +
          if ¬ meets D then c D - 2 else 0 := by
        rw [total, hfd]
        exact h.finsum_old (fun C => ¬ meets C) fun C => c C - 2
      rw [ht, ht0, if_pos hD, show {C ∈ M | ¬ meets C} = M from sep_eq_self_iff_mem_true.2 hno,
        finsum_mem_eq_finite_toFinset_sum _ hM]
      refine Nat.add_lt_add_left ?_ _
      have hcard : 1 < hM.toFinset.card := by
        rw [Finset.one_lt_card_iff_nontrivial]
        obtain ⟨a, ha, a', ha', hne⟩ := not_subsingleton_iff.1 hone
        exact ⟨a, hM.mem_toFinset.2 ha, a', hM.mem_toFinset.2 ha', hne⟩
      have hsplit : ∑ C ∈ hM.toFinset, (c C - 2) + hM.toFinset.card * 2 = c D := by
        rw [hsum, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun C hC =>
          Nat.sub_add_cancel (hfree C (hM.mem_toFinset.1 hC) (hno C (hM.mem_toFinset.1 hC)))
      omega

/-- A single component counts as the disc did. -/
theorem finsum_eq_of_single (h1 : connectedComponentIn (B ∪ G) '' (B ∪ G) = {B ∪ G})
    (p : Set N → Prop) (hp : ∀ E, p (σ.shift '' E) ↔ p E) (w : Set N → ℕ)
    (hw : ∀ E, w (σ.shift '' E) = w E) (hpD : p (B ∪ G) ↔ p D) (hwD : w (B ∪ G) = w D) :
    ∑ᶠ E ∈ {E ∈ (σ.frame h).discs | p E}, w E = ∑ᶠ E ∈ {E ∈ F.discs | p E}, w E := by
  classical
  rw [σ.finsum_discs h p hp w hw, h.finsum_old p w, h1]
  congr 1
  by_cases hpd : p D
  · rw [if_pos hpd, ← hwD, show {C ∈ ({B ∪ G} : Set (Set N)) | p C} = {B ∪ G} from
      sep_eq_self_iff_mem_true.2 fun C hC => (mem_singleton_iff.1 hC) ▸ hpD.2 hpd,
      finsum_mem_singleton]
  · rw [if_neg hpd, show {C ∈ ({B ∪ G} : Set (Set N)) | p C} = ∅ from
      eq_empty_of_forall_notMem fun C hC => hpd (hpD.1 (mem_singleton_iff.1 hC.1 ▸ hC.2)),
      finsum_mem_empty]

end Smoothed

end Canon.Sutured.Frame

end
