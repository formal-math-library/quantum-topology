/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.FillStar

/-!
# Homotopies over star-shaped sets

A star-shaped set in a chart is removed from a space.  If the homotopy groups of a second space in
the dimension of the chart vanish, then two maps from the whole space to this space are homotopic as
soon as they are homotopic off the star-shaped set.

## Main results

* `ContinuousMap.homotopicRel_of_comp_starConvex`
-/

open Set Topology unitInterval

noncomputable section

namespace ContinuousMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] {D K S : Set E} {c : E} {e : E → Y} {i : Y → E} {O : Set Y}

/-- **Homotopies over star-shaped sets.**  In a space with trivial `k`-th homotopy groups, `k ≥ 1`,
two maps are homotopic if they are homotopic off a star-shaped set in a chart of dimension `k`. -/
theorem homotopicRel_of_comp_starConvex [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    (hE : Module.finrank ℝ E = k) {X : Type*} [TopologicalSpace X]
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)) (he : ContinuousOn e D)
    (hO : IsOpen (e '' D)) (hi : ContinuousOn i (e '' D)) (hie : ∀ p ∈ D, i (e p) = p)
    (hKD : K ⊆ D) (hK : Convex ℝ K) (hK' : IsCompact K) (hcS : c ∈ S) (hS : StarConvex ℝ c S)
    (hS' : IsClosed (e '' S)) (hSK : S ⊆ interior K) (hKO : e '' K ⊆ O) {f₀ f₁ : C(O, X)}
    {A : Set O} (hA : ∀ w ∈ A, (w : Y) ∉ e '' K)
    (h : (f₀.comp ⟨inclusion sdiff_subset, continuous_inclusion (sdiff_subset (t := e '' S))⟩
      ).HomotopicRel (f₁.comp ⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩)
        {w | (⟨w, w.2.1⟩ : O) ∈ A}) :
    f₀.HomotopicRel f₁ A := by
  classical
  obtain ⟨H⟩ := h
  -- the chart and the sets times a line
  have him : ∀ (T : Set E) (J : Set ℝ), Prod.map e id '' (T ×ˢ J) = (e '' T) ×ˢ J := fun T J => by
    have := prodMap_image_prod e (id : ℝ → ℝ) T J
    rwa [image_id] at this
  let Z : Set (Y × ℝ) := Prod.map e id '' (S ×ˢ Icc (1 / 4 : ℝ) (3 / 4))
  have hmem : ∀ w : ↥((O ×ˢ univ) \ Z), w.1.1 ∈ e '' S → w.1.2 ∉ Icc (1 / 4 : ℝ) (3 / 4) :=
    fun w hw ht => w.2.2 ((him S _).ge ⟨hw, ht⟩)
  let G : ↥((O ×ˢ univ) \ Z) → X := fun w =>
    if hw : w.1.1 ∈ e '' S then
      if w.1.2 < 1 / 2 then f₀ ⟨_, w.2.1.1⟩ else f₁ ⟨_, w.2.1.1⟩
    else H (projIcc 0 1 zero_le_one (2 * w.1.2 - 1 / 2), ⟨_, w.2.1.1, hw⟩)
  have hG₂ : ∀ (w : ↥((O ×ˢ univ) \ Z)) (hw : w.1.1 ∉ e '' S),
      G w = H (projIcc 0 1 zero_le_one (2 * w.1.2 - 1 / 2), ⟨_, w.2.1.1, hw⟩) :=
    fun w hw => dif_neg hw
  have hG₀ : ∀ w : ↥((O ×ˢ univ) \ Z), w.1.2 < 1 / 4 → G w = f₀ ⟨_, w.2.1.1⟩ := fun w hw => by
    by_cases h : w.1.1 ∈ e '' S
    · exact (dif_pos h).trans (if_pos (by linarith))
    · rw [hG₂ w h, projIcc_of_le_left zero_le_one (by linarith)]
      exact H.apply_zero _
  have hG₁ : ∀ w : ↥((O ×ˢ univ) \ Z), 3 / 4 < w.1.2 → G w = f₁ ⟨_, w.2.1.1⟩ := fun w hw => by
    by_cases h : w.1.1 ∈ e '' S
    · exact (dif_pos h).trans (if_neg (by linarith))
    · rw [hG₂ w h, projIcc_of_right_le zero_le_one (by linarith)]
      exact H.apply_one _
  have hG : Continuous G := by
    have h₁ : Continuous fun w : ↥((O ×ˢ univ) \ Z) => (⟨w.1.1, w.2.1.1⟩ : O) := by fun_prop
    have h₂ : Continuous fun w : ↥((O ×ˢ univ) \ Z) => w.1.2 := by fun_prop
    refine continuous_iff_continuousAt.2 fun w => ?_
    rcases lt_or_ge w.1.2 (1 / 4) with hw | hw
    · refine (f₀.continuous.comp h₁).continuousAt.congr ?_
      filter_upwards [(isOpen_Iio.preimage h₂).mem_nhds hw] with v hv
      exact (hG₀ v hv).symm
    rcases lt_or_ge (3 / 4) w.1.2 with hw' | hw'
    · refine (f₁.continuous.comp h₁).continuousAt.congr ?_
      filter_upwards [(isOpen_Ioi.preimage h₂).mem_nhds hw'] with v hv
      exact (hG₁ v hv).symm
    · have hwS : w.1.1 ∉ e '' S := fun h => hmem w h ⟨hw, hw'⟩
      have h : ContinuousOn G {w | w.1.1 ∉ e '' S} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (H.continuous.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
          (f := fun w : {w : ↥((O ×ˢ univ) \ Z) | w.1.1 ∉ e '' S} => 2 * w.1.1.2 - 1 / 2)
            (by fun_prop)).prodMk (Continuous.subtype_mk
          (f := fun w : {w : ↥((O ×ˢ univ) \ Z) | w.1.1 ∉ e '' S} => w.1.1.1) (by fun_prop)
            fun w => ⟨w.1.2.1.1, w.2⟩))).congr fun w => ?_
        exact (hG₂ w.1 w.2).symm
      exact h.continuousAt ((hS'.isOpen_compl.preimage (by fun_prop)).mem_nhds hwS)
  obtain ⟨G', ⟨F⟩⟩ := exists_homotopicRel_comp_of_starConvex (E := E × ℝ) (k := k)
    (e := Prod.map e id) (i := Prod.map i id) (D := D ×ˢ univ) (K := K ×ˢ Icc (1 / 8 : ℝ) (7 / 8))
    (S := S ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) (c := (c, 1 / 2)) (O := O ×ˢ univ) hk
    (by rw [Module.finrank_prod, hE, Module.finrank_self]) hπ (he.prodMap continuousOn_id)
    (by rw [him]; exact hO.prod isOpen_univ) (by rw [him]; exact hi.prodMap continuousOn_id)
    (fun p hp => Prod.ext (hie _ hp.1) rfl) (prod_mono hKD (subset_univ _))
    (hK.prod (convex_Icc _ _)) (hK'.prod isCompact_Icc) ⟨hcS, by norm_num⟩
    (hS.prod ((convex_Icc _ _).starConvex (by norm_num)))
    (by
      rw [interior_prod_eq, interior_Icc]
      exact prod_mono hSK fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (by rw [him]; exact prod_mono hKO (subset_univ _)) ⟨G, hG⟩
  have key : ∀ (w : O) (t : ℝ) (hw : (w.1, t) ∉ Z),
      (w.1, t) ∉ (e '' K) ×ˢ Icc (1 / 8 : ℝ) (7 / 8) →
        G' ⟨(w.1, t), w.2, trivial⟩ = G ⟨(w.1, t), ⟨w.2, trivial⟩, hw⟩ := fun w t hw h => by
    have := F.eq_fst (x := ⟨(w.1, t), ⟨w.2, trivial⟩, hw⟩) 1 fun h' =>
      h (him K _ ▸ image_mono interior_subset h')
    exact (F.apply_one _).symm.trans this
  have hZ : ∀ (w : O) (t : ℝ), t ∉ Icc (1 / 4 : ℝ) (3 / 4) → (w.1, t) ∉ Z := fun w t ht h =>
    ht ((him S _).le h).2
  refine ⟨⟨⟨⟨fun q => G' ⟨(q.2.1, q.1.1), q.2.2, trivial⟩, by fun_prop⟩, fun w => ?_, fun w => ?_⟩,
    fun t w hw => ?_⟩⟩
  · exact (key w 0 (hZ w 0 (by norm_num)) fun h => by norm_num at h).trans
      (hG₀ ⟨(w.1, 0), _⟩ (by norm_num))
  · exact (key w 1 (hZ w 1 (by norm_num)) fun h => by norm_num at h).trans
      (hG₁ ⟨(w.1, 1), _⟩ (by norm_num))
  · have hwS : w.1 ∉ e '' S := fun h => hA w hw (image_mono (hSK.trans interior_subset) h)
    refine (key w t (fun h => hwS ((him S _).le h).1) fun h => hA w hw h.1).trans ?_
    exact (hG₂ ⟨(w.1, t), _⟩ hwS).trans (H.eq_fst (x := ⟨w.1, w.2, hwS⟩) _ hw)

end ContinuousMap

end
