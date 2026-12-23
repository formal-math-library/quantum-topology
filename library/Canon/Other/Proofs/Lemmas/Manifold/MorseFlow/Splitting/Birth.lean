import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthMove
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthScaling
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthStabilisation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Joined

/-!
# A birth is one step, and any two middle surfaces are joined

An inserted birth can be centred at a point crossed by a splitting, where the cut is the function
less its value. With different signs the cut then goes with the birth and gains a handle; with
equal signs the birth is put to one side of the cut, which stays. So a family crosses each birth by
one step, and any two middle surfaces of a connected manifold are joined.

## Main results

* `IsBirth.isSplittingStep`: an inserted birth is one step;
* `exists_isSplittingStep_of_isBirthPoint`: a family crosses a birth by one step;
* `SplittingNode.eqvGen_isEdge`: any two nodes of a connected manifold are joined.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

open BirthModel

variable {M : ClosedOrientedManifold 3}

/-- Functions whose splitting sets are moved to those of two functions differing by one step, the
genus kept, differ by one step. -/
theorem IsSplittingStep.of_isFlowMovable {f g f' g' : M.carrier → ℝ}
    (hf' : IsMorseFunction (𝓡 3) f') (hg' : IsMorseFunction (𝓡 3) g')
    (hf : ∀ U V, IsSplittingSet f' U → IsSplittingSet f V → IsFlowMovable 3 U V)
    (hfg : splittingGenus f' = splittingGenus f)
    (hg : ∀ U V, IsSplittingSet g' U → IsSplittingSet g V → IsFlowMovable 3 U V)
    (hgg : splittingGenus g' = splittingGenus g) (h : IsSplittingStep f g) :
    IsSplittingStep f' g' := by
  obtain ⟨U, V, hU, hV, h⟩ := h
  obtain ⟨U₀, hU₀⟩ := hf'.exists_isSplittingSet
  obtain ⟨V₀, hV₀⟩ := hg'.exists_isSplittingSet
  refine ⟨U₀, V₀, hU₀, hV₀, ?_⟩
  rcases h with ⟨hm, hgen⟩ | ⟨U', V', hU', hV', hst, hgen⟩
  · exact .inl ⟨((hf _ _ hU₀ hU).trans hm).trans (IsFlowMovable.symm (hg _ _ hV₀ hV)), by omega⟩
  · exact .inr ⟨U', V', (hf _ _ hU₀ hU).trans hU', (hg _ _ hV₀ hV).trans hV', hst, by omega⟩

/-- An inserted birth is one step. -/
theorem IsBirth.isSplittingStep {G G' : M.carrier → ℝ} {s s' a c : ℝ}
    {ψ : OpenPartialHomeomorph M.carrier Space} (hb : IsBirth G G' s s' a c ψ)
    (hG : IsMorseFunction (𝓡 3) G) (hG' : IsMorseFunction (𝓡 3) G') : IsSplittingStep G G' := by
  obtain ⟨O, hOo, -, hO0, hshrink⟩ := hb.exists_shrink hG
  obtain ⟨-, X₀, h, hs₀, -⟩ := hG.exists_isSplittingSet
  obtain ⟨Z, φ, hs, hφ, hdense⟩ := hs₀.exists_dense_crossed hG
  obtain ⟨p, hp, hpO⟩ := hdense.exists_mem_open hOo ⟨_, hO0⟩
  obtain ⟨h', hs', hmove, heq⟩ := hs.exists_eq_sub_nhds hG hφ hp
  obtain ⟨W, hW⟩ := hG'.exists_isSplittingSet
  refine ⟨{x | h x < 0}, W, ⟨_, _, hs, rfl⟩, hW, ?_⟩
  by_cases hss : s = s'
  · -- equal signs: the birth goes to one side of the cut
    have hpc : ¬IsCriticalPoint (𝓡 3) G p := fun hc =>
      hs.cut.field_ne_zero hs.pseudoGradient.contMDiff_field hφ hp
        (hs.pseudoGradient.eq_zero p hc)
    have hmono := hs.pseudoGradient.strictMono_height hφ hG.1 hpc
    have hcont : Tendsto (fun t => φ t p) (𝓝 0) (𝓝 p) :=
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 p (hφ.map_zero p)
    have hnear := hcont.eventually ((heq.and (hOo.eventually_mem hpO)))
    obtain ⟨t, ⟨ht, htO⟩, hts⟩ : ∃ t, (h' (φ t p) = G (φ t p) - G p ∧ φ t p ∈ O) ∧ s * t < 0 := by
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · obtain ⟨t, ht, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
        exact ⟨t, ht, by linarith [show t < 0 from ht0]⟩
      · obtain ⟨t, ht, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        exact ⟨t, ht, by linarith [show (0 : ℝ) < t from ht0]⟩
    have hside : s * h' (φ t p) < 0 := by
      rw [ht]
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · have : G (φ t p) < G (φ 0 p) := hmono (by linarith)
        rw [hφ.map_zero] at this
        linarith
      · have : G (φ 0 p) < G (φ t p) := hmono (by linarith)
        rw [hφ.map_zero] at this
        linarith
    obtain ⟨ψ', a', c', G'', hb', hN, -, -, hG'', hWm, hgen⟩ := hshrink _ htO {x | s * h' x < 0}
      ((isOpen_lt (continuous_const.mul hs'.cut.contMDiff.continuous) continuous_const).mem_nhds
        hside)
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_eq hG.1 hG''.1 hs' hss fun x hx => hN hx
    have hgenus := hb'.splittingGenus_eq hG.1 hG''.1 hG
    rw [if_pos hss, add_zero] at hgenus
    exact .inl ⟨hmove.trans (IsFlowMovable.symm (hWm _ _ hW ⟨Y, h', hY, rfl⟩)),
      hgen.trans hgenus⟩
  · -- different signs: the cut goes with the birth
    obtain ⟨ψ', a', c', G'', hb', hN, hctr, h0, hG'', hWm, hgen⟩ :=
      hshrink p hpO {x | h' x = G x - G p} heq
    have hc' : G p = c' := by
      have hpψ : p ∈ ψ'.source := hctr ▸ ψ'.map_target h0
      have h00 : ψ' p = 0 := hctr ▸ ψ'.right_inv h0
      rw [hb'.eq_flat p hpψ, h00]
      simp [flat]
    have hlevel : ∀ x ∈ ψ'.source, h' x = G x - c' := fun x hx => hc' ▸ hN hx
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_ne hG.1 hG''.1 hs' hss hlevel
    have hgenus := hb'.splittingGenus_eq hG.1 hG''.1 hG
    rw [if_neg hss] at hgenus
    refine .inr ⟨{x | h' x < 0}, {x | h' x + (G'' x - G x) < 0}, hmove,
      hWm _ _ hW ⟨Y, _, hY, rfl⟩, hb'.isStabilisationSet hss hlevel hY.cut.contMDiff
        (fun _ => rfl) fun x hx hc => ?_, hgen.trans hgenus⟩
    exact (hY.cut.pos x hx).ne' (DFunLike.congr_fun hc.2 (Y x))

/-- A family crosses a birth by one step. -/
theorem exists_isSplittingStep_of_isBirthPoint {F : ℝ → M.carrier → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {c : ℝ} {z : M.carrier}
    (hb : IsBirthPoint 3 F c z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F c) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F c) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε),
      IsSplittingStep (F s) (F t) ∨ IsSplittingStep (F t) (F s) := by
  obtain ⟨s, s', a, d, ψ, G, G', t₁, t₂, h₁, h₂, hopp, hbirth, hG, hG', hF₁, hF₂, hm₁, hg₁, hm₂,
    hg₂⟩ := exists_isBirth_of_isBirthPoint hF hb hnd hε
  have hstep : IsSplittingStep (F t₁) (F t₂) :=
    (hbirth.isSplittingStep hG hG').of_isFlowMovable hF₁ hF₂ hm₁ hg₁ hm₂ hg₂
  rw [abs_lt] at h₁ h₂
  rcases lt_or_gt_of_ne (show t₁ ≠ c from fun h => by simp [h] at hopp) with hlt | hgt
  · have : c < t₂ := by
      by_contra hle
      exact hopp.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    exact ⟨t₁, ⟨by linarith, hlt⟩, t₂, ⟨this, by linarith⟩, .inl hstep⟩
  · have : t₂ < c := by
      by_contra hle
      exact hopp.not_ge (mul_nonneg (by linarith) (by linarith))
    exact ⟨t₂, ⟨by linarith, this⟩, t₁, ⟨hgt, by linarith⟩, .inr hstep⟩

/-- Any two nodes of a connected manifold are joined by moves and stabilisations
(Reidemeister–Singer). -/
theorem SplittingNode.eqvGen_isEdge [ConnectedSpace M.carrier] (N N' : SplittingNode M) :
    Relation.EqvGen SplittingNode.IsEdge N N' :=
  eqvGen_isEdge_of_forall_isBirthPoint
    (fun _ hF _ _ hb hnd _ hε => exists_isSplittingStep_of_isBirthPoint hF hb hnd hε) N N'

end Canon

end
