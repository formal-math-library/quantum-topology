/-
Curves in a universal cover that cross lifted surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Marking

/-!
# Curves crossing lifted surfaces without shortcuts

In a universal cover each lifted piece of a collared set has two sides. So a curve that crosses
the lifted pieces at isolated points changes side at each crossing, and between two crossings
with one piece it meets every other piece an even number of times. If moreover no stretch of the
curve free of crossings joins two points of one piece, then no piece is crossed twice, and a
closed curve crosses none.

## Main results

* `Canon.TwoSidedCut.exists_lifted_sides`: the two sides of a lifted piece.
* `Manifold3.Hyperbolisation.injOn_crossings`: a piece is crossed once at most.
* `Manifold3.Hyperbolisation.notMem_of_periodic`: a closed curve crosses no piece.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter

namespace Canon.TwoSidedCut

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]
  [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- **A lifted piece has two sides**: a property that does not change off the piece, and near it
holds exactly at positive heights. -/
theorem exists_lifted_sides (e₁ : Piece (p w₀) C.surface) :
    ∃ σ : W → Prop, (∀ w ∉ hp.pieceSet w₀ e₁, ∀ᶠ z in 𝓝 w, σ z ↔ σ w) ∧
      ∀ w ∈ hp.pieceSet w₀ e₁, ∀ᶠ z in 𝓝 w,
        ∀ hz : p z ∈ range C.collar, p z ∉ C.surface → (σ z ↔ 0 < C.height z hz) := by
  classical
  obtain ⟨f, hm, hpl, hf⟩ := C.exists_sideFunction hloc e₁
  let vert : W → Piece (p w₀) C.surfaceᶜ := fun w =>
    if h : p w ∈ C.surface then C.plus (hp.pieceAt w₀ C.surface w h)
    else hp.pieceAt w₀ C.surfaceᶜ w h
  have hside : ∀ {z : W} (hz : p z ∈ range C.collar) (hzS : p z ∉ C.surface)
      {e : Piece (p w₀) C.surface}, C.edgeOver hp w₀ z hz = e →
      (0 < C.height z hz → vert z = C.plus e) ∧ (¬ 0 < C.height z hz → vert z = C.minus e) := by
    intro z hz hzS e he
    have hne : C.height z hz ≠ 0 := fun h => hzS ((C.height_eq_zero_iff hz).1 h)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [vert, dif_neg hzS]
      exact he ▸ C.pieceAt_eq_side hp w₀ one_ne_zero hz hzS (by linarith)
    · have := lt_of_le_of_ne (not_lt.1 h) hne
      simp only [vert, dif_neg hzS]
      exact he ▸ C.pieceAt_eq_side hp w₀ (neg_ne_zero.2 one_ne_zero) hz hzS (by linarith)
  refine ⟨fun w => f (vert w), fun w hw => ?_, fun w hw => ?_⟩
  · by_cases hS : p w ∈ C.surface
    · filter_upwards [(C.isOpen_slab hp w₀ _).mem_nhds
        ⟨C.surface_subset_range hS, C.edgeOver_of_mem hp w₀ hS⟩] with z ⟨hz, hze⟩
      have hne : hp.pieceAt w₀ C.surface w hS ≠ e₁ := fun h => hw ⟨hS, h⟩
      rw [show vert w = C.plus (hp.pieceAt w₀ C.surface w hS) from dif_pos hS]
      by_cases hzS : p z ∈ C.surface
      · rw [show vert z = C.plus (hp.pieceAt w₀ C.surface z hzS) from dif_pos hzS,
          ← C.edgeOver_of_mem hp w₀ hzS, hze]
      by_cases h : 0 < C.height z hz
      · rw [(hside hz hzS hze).1 h]
      · rw [(hside hz hzS hze).2 h]
        exact hf _ hne
    · filter_upwards [hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl hS]
        with z ⟨hz, hze⟩
      simp only [vert, dif_neg hS, dif_neg (show p z ∉ C.surface from hz), hze]
  · obtain ⟨hS, he⟩ := hw
    filter_upwards [(C.isOpen_slab hp w₀ _).mem_nhds
      ⟨C.surface_subset_range hS, C.edgeOver_of_mem hp w₀ hS⟩] with z ⟨hz, hze⟩ hz' hzS
    by_cases h : 0 < C.height z hz'
    · rw [(hside hz hzS (hze.trans he)).1 h]
      exact iff_of_true hpl h
    · rw [(hside hz hzS (hze.trans he)).2 h]
      exact iff_of_false hm h

end Canon.TwoSidedCut

namespace Manifold3.Hyperbolisation

variable {W : Type*} [TopologicalSpace W] {X : Set W} {Γ : ℝ → W}

/-- Without a crossing of a piece its side does not change. -/
theorem side_eq_of_forall_notMem {T : Set W} {σ : W → Prop}
    (hσ : ∀ w ∉ T, ∀ᶠ z in 𝓝 w, σ z ↔ σ w) (hΓ : Continuous Γ) {s : Set ℝ}
    (hs : IsPreconnected s) (h : ∀ t ∈ s, Γ t ∉ T) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    σ (Γ a) ↔ σ (Γ b) := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  have hlc : IsLocallyConstant fun t : s => σ (Γ t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      ((hΓ.comp continuous_subtype_val).continuousAt.eventually (hσ _ (h _ t.2))).mono
        fun _ hz => propext hz
  exact iff_of_eq (hlc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩)

/-- A piece that is crossed exactly once between two times has them on different sides. -/
theorem side_ne_of_crossing {T : Set W} {σ : W → Prop}
    (hσ : ∀ w ∉ T, ∀ᶠ z in 𝓝 w, σ z ↔ σ w) (hΓ : Continuous Γ) {a b u : ℝ}
    (hu : u ∈ Ioo a b) (hc : ∀ᶠ s in 𝓝[<] u, ∀ᶠ t in 𝓝[>] u, ¬ (σ (Γ s) ↔ σ (Γ t)))
    (ha : ∀ t ∈ Ico a u, Γ t ∉ T) (hb : ∀ t ∈ Ioc u b, Γ t ∉ T) :
    ¬ (σ (Γ a) ↔ σ (Γ b)) := by
  obtain ⟨s, hs, hst⟩ := Filter.nonempty_of_mem (inter_mem (Ico_mem_nhdsLT hu.1) hc)
  obtain ⟨t, ht, hne⟩ := Filter.nonempty_of_mem (inter_mem (Ioc_mem_nhdsGT hu.2) hst)
  rw [side_eq_of_forall_notMem hσ hΓ isPreconnected_Ico ha ⟨le_rfl, hu.1⟩ hs,
    side_eq_of_forall_notMem hσ hΓ isPreconnected_Ioc hb ⟨hu.2, le_rfl⟩ ht]
  exact hne

variable (hfin : ∀ a b, (Icc a b ∩ Γ ⁻¹' X).Finite) (hΓ : Continuous Γ)
  (hsides : ∀ z ∈ X, ∃ σ : W → Prop,
    (∀ w ∉ connectedComponentIn X z, ∀ᶠ y in 𝓝 w, σ y ↔ σ w) ∧
    ∀ u, Γ u ∈ connectedComponentIn X z →
      ∀ᶠ s in 𝓝[<] u, ∀ᶠ t in 𝓝[>] u, ¬ (σ (Γ s) ↔ σ (Γ t)))
  (hshort : ∀ t t', t < t' → InjOn Γ (Icc t t') → (∀ u ∈ Ioo t t', Γ u ∉ X) → Γ t ∈ X →
    Γ t' ∉ connectedComponentIn X (Γ t))

include hfin hΓ hsides hshort

/-- **No piece is crossed twice** on a stretch where the curve is injective. -/
theorem injOn_crossings {t t' : ℝ} (htt' : t < t') (hinj : InjOn Γ (Icc t t')) (ht : Γ t ∈ X) :
    Γ t' ∉ connectedComponentIn X (Γ t) := by
  induction hn : (Ioo t t' ∩ Γ ⁻¹' X).ncard using Nat.strong_induction_on generalizing t t' with
  | _ n ih =>
  subst hn
  intro ht'
  have hfin' : (Ioo t t' ∩ Γ ⁻¹' X).Finite :=
    (hfin t t').subset (inter_subset_inter_left _ Ioo_subset_Icc_self)
  -- a shorter pair with one piece
  have hless : ∀ {a b}, t ≤ a → a < b → b ≤ t' → Γ a ∈ X → (t < a ∨ b < t') →
      Γ b ∉ connectedComponentIn X (Γ a) := fun {a b} hta hab hbt ha hlt hb => by
    refine ih _ ?_ hab (hinj.mono (Icc_subset_Icc hta hbt)) ha rfl hb
    refine ncard_lt_ncard ((ssubset_iff_exists).2 ⟨inter_subset_inter_left _
      (Ioo_subset_Ioo hta hbt), ?_⟩) hfin'
    rcases hlt with h | h
    · exact ⟨a, ⟨⟨h, hab.trans_le hbt⟩, ha⟩, fun h' => lt_irrefl _ h'.1.1⟩
    · exact ⟨b, ⟨⟨hta.trans_lt hab, h⟩, connectedComponentIn_subset X _ hb⟩,
        fun h' => lt_irrefl _ h'.1.2⟩
  by_cases hne : ∀ u ∈ Ioo t t', Γ u ∉ X
  · exact hshort t t' htt' hinj hne ht ht'
  push Not at hne
  obtain ⟨u, hu, huX⟩ := hne
  have hone : ∀ s ∈ Icc t t', s ≠ u → Γ s ∉ connectedComponentIn X (Γ u) := fun s hs hsu h => by
    rcases lt_or_gt_of_ne hsu with hlt | hlt
    · exact hless hs.1 hlt hu.2.le (connectedComponentIn_subset _ _ h) (.inr hu.2)
        (connectedComponentIn_eq h ▸ mem_connectedComponentIn huX)
    · exact hless hu.1.le hlt hs.2 huX (.inl hu.1) h
  obtain ⟨σ, hσ, hcross⟩ := hsides _ huX
  refine side_ne_of_crossing hσ hΓ hu (hcross u (mem_connectedComponentIn huX))
    (fun s hs => hone s ⟨hs.1, (hs.2.trans hu.2).le⟩ hs.2.ne)
    (fun s hs => hone s ⟨(hu.1.trans hs.1).le, hs.2⟩ hs.1.ne') ?_
  -- the piece of the ends avoids the piece of `u`
  have hdisj : ∀ z ∈ connectedComponentIn X (Γ t), z ∉ connectedComponentIn X (Γ u) :=
    fun z hz hzu => hone t (left_mem_Icc.2 htt'.le) hu.1.ne
      ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzu).symm ▸
        mem_connectedComponentIn ht)
  have := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_connectedComponentIn (F := X) (x := Γ t))
  have hlc : IsLocallyConstant fun z : connectedComponentIn X (Γ t) => σ z :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      (continuous_subtype_val.continuousAt.eventually (hσ _ (hdisj _ z.2))).mono
        fun _ hz => propext hz
  exact iff_of_eq (hlc.apply_eq_of_preconnectedSpace ⟨Γ t, mem_connectedComponentIn ht⟩
    ⟨Γ t', ht'⟩)

/-- **A closed curve crosses no piece.** -/
theorem notMem_of_periodic {L : ℝ} (hL : 0 < L) (hper : Function.Periodic Γ L)
    (hinj : ∀ a, InjOn Γ (Ico a (a + L))) (t : ℝ) : Γ t ∉ X := by
  intro ht
  obtain ⟨σ, hσ, hcross⟩ := hsides _ ht
  have hfree : ∀ s ∈ Ioo t (t + L), Γ s ∉ connectedComponentIn X (Γ t) := fun s hs =>
    injOn_crossings hfin hΓ hsides hshort hs.1
      ((hinj t).mono fun x (hx : x ∈ Icc t s) => show x ∈ Ico t (t + L) from
        ⟨hx.1, hx.2.trans_lt hs.2⟩) ht
  obtain ⟨a, ha, hac⟩ :=
    Filter.nonempty_of_mem
      (inter_mem (Ioo_mem_nhdsLT (sub_lt_self t hL)) (hcross t (mem_connectedComponentIn ht)))
  obtain ⟨b, hb, hne⟩ := Filter.nonempty_of_mem
      (inter_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right t hL)) hac)
  refine hne ?_
  rw [← hper a]
  exact side_eq_of_forall_notMem hσ hΓ isPreconnected_Ioo hfree
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ hb

end Manifold3.Hyperbolisation

end
