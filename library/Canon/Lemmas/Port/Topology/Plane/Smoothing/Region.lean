import Canon.Lemmas.Port.Topology.Plane.Smoothing.Disc
/-!
# Smoothing a plane embedding on a compact set

An embedding of an open set of the plane, regular near a relatively closed set `K`, can be changed
on a compact set, keeping its image, so as to be regular near `K` and near any given compact set:
the compact set is covered by finitely many discs, which are treated one after the other.

## Main results

* `Port.exists_regular_near_union`: the smoothing.
-/

noncomputable section

open Complex Set Metric
open scoped Topology

namespace Port

/-- An embedding `g'` of `V` with the image of `g` that differs from it on a compact subset only
and is regular near `K`. -/
def IsSmoothingOf (V K : Set ℂ) (g g' : ℂ → ℂ) : Prop :=
  (∃ S, IsCompact S ∧ S ⊆ V ∧ ∀ z, z ∉ S → g' z = g z) ∧ ContinuousOn g' V ∧ InjOn g' V ∧
    g' '' V = g '' V ∧ ∃ O, IsOpen O ∧ O ⊆ V ∧ K ⊆ O ∧ ∀ z ∈ O, IsRegularAt g' z

namespace IsSmoothingOf

variable {V K K' : Set ℂ} {g g' g'' : ℂ → ℂ}

/-- Smoothing on a set is smoothing on a smaller one. -/
lemma mono (h : IsSmoothingOf V K g g') (hK : K' ⊆ K) : IsSmoothingOf V K' g g' :=
  let ⟨hS, hc, hi, him, O, hO, hOV, hKO, hr⟩ := h
  ⟨hS, hc, hi, him, O, hO, hOV, hK.trans hKO, hr⟩

/-- Successive smoothings compose. -/
lemma trans (h : IsSmoothingOf V K g g') (h' : IsSmoothingOf V K' g' g'') :
    IsSmoothingOf V K' g g'' := by
  obtain ⟨⟨S, hS, hSV, hSe⟩, -, -, him, -⟩ := h
  obtain ⟨⟨S', hS', hS'V, hS'e⟩, hc, hi, him', hO⟩ := h'
  refine ⟨⟨S ∪ S', hS.union hS', union_subset hSV hS'V, fun z hz => ?_⟩, hc, hi, him'.trans him,
    hO⟩
  rw [mem_union, not_or] at hz
  rw [hS'e z hz.2, hSe z hz.1]

end IsSmoothingOf

variable {V O K : Set ℂ} {g : ℂ → ℂ}

/-- Smoothing on a disc. -/
lemma exists_isSmoothingOf_ball (hV : IsOpen V) (hg : ContinuousOn g V) (hi : InjOn g V)
    (hO : IsOpen O) (hOV : O ⊆ V) (hreg : ∀ z ∈ O, IsRegularAt g z) (hK : closure K ∩ V ⊆ K)
    (hKO : K ⊆ O) {a : ℂ} {R : ℝ} (hR : 0 < R) (hB : closedBall a R ⊆ V) :
    ∃ g', IsSmoothingOf V (K ∪ ball a R) g g' := by
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (R : ℂ) hR0).trans (Homeomorph.addLeft a)
  have hA : ∀ z, A z = a + R * z := fun z => rfl
  have hAreg : ∀ z, IsRegularAt A z := fun z => by
    have hd : HasDerivAt (fun z : ℂ => a + R * z) R z := by
      simpa using ((hasDerivAt_id z).const_mul (R : ℂ)).const_add a
    exact IsRegularAt.of_complex ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt)
      (by rw [show deriv A z = _ from hd.deriv]; exact hR0)
  have hAreg' : ∀ z, IsRegularAt A.symm z := fun z => by
    obtain ⟨ψ, hψ, -, -, hr⟩ := (hAreg (A.symm z)).exists_inverse
    rw [A.apply_symm_apply] at hψ hr
    exact hψ.congr_of_eventuallyEq (hr.mono fun y hy => A.injective (by
      rw [A.apply_symm_apply]; exact hy.symm))
  have hball : ∀ z, A z ∈ closedBall a R ↔ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall, mem_closedBall_zero_iff, hA, dist_eq, add_sub_cancel_left, norm_mul,
      norm_real, Real.norm_of_nonneg hR.le, mul_le_iff_le_one_right hR]
  have hball' : ∀ z, A z ∈ ball a R ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball, mem_ball_zero_iff, hA, dist_eq, add_sub_cancel_left, norm_mul,
      norm_real, Real.norm_of_nonneg hR.le, mul_lt_iff_lt_one_right hR]
  obtain ⟨g₁, S, O', hS, hSV, hSe, hg₁, hi₁, him, hO', hO'V, hKO', hreg'⟩ :=
    exists_regular_on_ball (hV.preimage A.continuous) (fun z hz => hB ((hball z).2 hz))
      (hg.comp A.continuous.continuousOn (mapsTo_preimage A V))
      (hi.comp A.injective.injOn (mapsTo_preimage A V)) (hO.preimage A.continuous)
      (preimage_mono hOV) (fun z hz => (hreg _ hz).comp (hAreg z))
      (K := A ⁻¹' K) (by rw [← A.preimage_closure, ← preimage_inter]; exact preimage_mono hK)
      (preimage_mono hKO)
  have hm : MapsTo A.symm V (A ⁻¹' V) := fun z hz => by simpa using hz
  refine ⟨g₁ ∘ A.symm, ⟨A '' S, hS.image A.continuous, image_subset_iff.2 hSV, fun z hz => ?_⟩,
    hg₁.comp A.symm.continuous.continuousOn hm, hi₁.comp A.symm.injective.injOn hm, ?_,
    A.symm ⁻¹' O', hO'.preimage A.symm.continuous, fun z hz => by simpa using hO'V hz,
    fun z hz => hKO' ?_, fun z hz => (hreg' _ hz).comp (hAreg' z)⟩
  · rw [Function.comp_apply, hSe _ fun h => hz ⟨_, h, A.apply_symm_apply z⟩, Function.comp_apply,
      A.apply_symm_apply]
  · rw [image_comp, show A.symm '' V = A ⁻¹' V from A.image_symm ▸ rfl, him, image_comp,
      image_preimage_eq _ A.surjective]
  · rcases hz with h | h
    · exact .inl (by simpa using h)
    · exact .inr ((hball' _).1 (by simpa using h))

/-- **Smoothing on a compact set.** An embedding of an open set `V`, regular near a relatively
closed `K`, has a smoothing regular near `K ∪ C`, for compact `C` in `V`. -/
theorem exists_regular_near_union (hV : IsOpen V) (hg : ContinuousOn g V) (hi : InjOn g V)
    (hO : IsOpen O) (hOV : O ⊆ V) (hreg : ∀ z ∈ O, IsRegularAt g z) (hK : closure K ∩ V ⊆ K)
    (hKO : K ⊆ O) {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ V) :
    ∃ g', IsSmoothingOf V (K ∪ C) g g' := by
  have hr : ∀ x ∈ C, ∃ r > 0, closedBall x r ⊆ V := fun x hx =>
    nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds (hCV hx))
  choose r hr0 hrV using hr
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => ball (x : ℂ) (r x x.2 / 2))
    (fun x => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr0 x hx))⟩
  suffices h : ∀ t : Finset C, ∃ g',
      IsSmoothingOf V (K ∪ ⋃ x ∈ t, closedBall (x : ℂ) (r x x.2 / 2)) g g' by
    obtain ⟨g', hg'⟩ := h t
    exact ⟨g', hg'.mono (union_subset_union_right _ (ht.trans
      (iUnion₂_mono fun x _ => ball_subset_closedBall)))⟩
  intro t
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨g, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, hg, hi, rfl, O, hO, hOV,
      by simpa using hKO, hreg⟩
  | insert x t _ ih =>
    obtain ⟨g₁, hg₁⟩ := ih
    obtain ⟨hS, hc₁, hi₁, him₁, O₁, hO₁, hO₁V, hK₁, hreg₁⟩ := hg₁
    have hKc : closure (K ∪ ⋃ x ∈ t, closedBall (x : ℂ) (r x x.2 / 2)) ∩ V ⊆
        K ∪ ⋃ x ∈ t, closedBall (x : ℂ) (r x x.2 / 2) := by
      rw [closure_union, (isClosed_biUnion_finset fun x _ => isClosed_closedBall).closure_eq,
        union_inter_distrib_right]
      exact union_subset_union hK inter_subset_left
    obtain ⟨g₂, hg₂⟩ := exists_isSmoothingOf_ball hV hc₁ hi₁ hO₁ hO₁V hreg₁ hKc hK₁
      (hr0 x x.2) (hrV x x.2)
    refine ⟨g₂, (IsSmoothingOf.trans ⟨hS, hc₁, hi₁, him₁, O₁, hO₁, hO₁V, hK₁, hreg₁⟩ hg₂).mono ?_⟩
    rw [Finset.set_biUnion_insert]
    refine union_subset (subset_union_left.trans subset_union_left) (union_subset ?_
      (subset_union_right.trans subset_union_left))
    exact (closedBall_subset_ball (half_lt_self (hr0 x x.2))).trans subset_union_right

end Port
