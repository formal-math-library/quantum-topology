/-
Straightening a homeomorphism of the cylinder above a level.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Topology.CylinderPlane
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Bands of the cylinder

A homeomorphism `K` of `Circle × ℝ` which keeps the ends can be changed above the level `1` so
that far up it is a translation in the second coordinate: the region between the preimage of the
level `1` and a circle `Circle × {c}` above it is an annulus by the Schoenflies theorem.

## Main statement

* `Homeomorph.exists_band_straightening`
-/

open Filter Set Metric Topology

noncomputable section

namespace Homeomorph

/-- A homeomorphism of the cylinder keeping the ends agrees below the level `1` with one that is,
above some level, a translation in the second coordinate. -/
theorem exists_band_straightening (K : Circle × ℝ ≃ₜ Circle × ℝ)
    (hK : Tendsto (Prod.snd ∘ K) (comap Prod.snd atTop) atTop) :
    ∃ (m : Circle × ℝ ≃ₜ Circle × ℝ) (C : ℝ), (∀ z, (K z).2 ≤ 1 → m z = K z) ∧
      (∀ z, C + 2 ≤ z.2 → (m z).2 = z.2 - C) ∧ (∀ z, (K z).2 ≤ 1 → z.2 < C + 2) ∧
        1 < C + 2 := by
  set G := planeExtend K hK
  have hG : ∀ p, G (toPlane p) = toPlane (K p) := planeExtend_toPlane K hK
  obtain ⟨V, hV, hV'⟩ := mem_comap.1 (hK (Ioi_mem_atTop 1))
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hV
  have hN' : ∀ p : Circle × ℝ, N ≤ p.2 → 1 < (K p).2 := fun p hp => hV' (hN p.2 hp)
  obtain ⟨U, hU, hU'⟩ := mem_comap.1 (tendsto_snd_comap_atBot K hK (Iio_mem_atBot 1))
  obtain ⟨M, hM⟩ := mem_atBot_sets.1 hU
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max N 1 + 1 := ⟨_, rfl⟩
  have hlow : ∀ p : Circle × ℝ, (K p).2 ≤ 1 → p.2 < c := fun p hp => by
    by_contra h
    linarith [hN' p (by linarith [le_max_left N 1, not_lt.1 h]), le_max_left N 1]
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  let γ : Circle → ℂ := fun θ => toPlane (K.symm (θ, 1))
  have hγ : Continuous γ :=
    continuous_toPlane.comp (K.symm.continuous.comp (Continuous.prodMk_left 1))
  have hinj : Function.Injective γ := fun a b h => (Prod.ext_iff.1 (K.symm.injective
    ((toCylinder_toPlane _).symm.trans ((congrArg toCylinder h).trans (toCylinder_toPlane _))))).1
  have hGγ : ∀ θ, G (γ θ) = (Real.exp 1 : ℂ) * θ := fun θ => by
    rw [hG, K.apply_symm_apply]
    rfl
  have hrange : range γ = G ⁻¹' sphere 0 (Real.exp 1) := by
    rw [← Jordan.range_ofReal_mul_circle he]
    ext z
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨θ, (hGγ θ).symm⟩
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, G.injective ((hGγ θ).trans hθ)⟩
  have hins : Jordan.inside (range γ) = G ⁻¹' ball 0 (Real.exp 1) := by
    refine Jordan.IsJordanCurve.inside_eq_of_frontier_subset ⟨γ, hγ, hinj, rfl⟩
      (isOpen_ball.preimage G.continuous) ?_ ?_ ?_ ?_
    · rw [← G.image_symm]
      exact ((convex_ball (0 : ℂ) (Real.exp 1)).isConnected (nonempty_ball.2 he)).image _
        G.symm.continuous.continuousOn
    · exact (G.isCompact_preimage.2 (isCompact_closedBall (0 : ℂ) _)).isBounded.subset
        (preimage_mono ball_subset_closedBall)
    · rw [← G.preimage_frontier, frontier_ball _ he.ne', hrange]
    · rw [hrange]
      exact sphere_disjoint_ball.symm.preimage G
  obtain ⟨a, ha, hball⟩ : ∃ a, 0 < a ∧ closedBall (0 : ℂ) a ⊆ Jordan.inside (range γ) := by
    rw [hins]
    exact nhds_basis_closedBall.mem_iff.1 ((isOpen_ball.preimage G.continuous).mem_nhds
      (by simpa [G, planeExtend_zero] using he))
  have hb : range γ ⊆ ball (0 : ℂ) (Real.exp c) := by
    rintro _ ⟨θ, rfl⟩
    rw [mem_ball_zero_iff, norm_toPlane]
    exact Real.exp_lt_exp.2 (hlow _ (by rw [K.apply_symm_apply]))
  obtain ⟨A, hAc, hAi, hAim, hAγ, hAb⟩ := Jordan.exists_annulus_map_outer hγ hinj ha hball hb
  set D := closedBall (0 : ℂ) (Real.exp c) \ Jordan.inside (range γ)
  have hD : ∀ p, toPlane p ∈ D ↔ p.2 ≤ c ∧ 1 ≤ (K p).2 := fun p => by
    simp only [D, hins, Set.mem_sdiff, mem_closedBall_zero_iff, mem_preimage, mem_ball_zero_iff, hG,
      norm_toPlane, not_lt, Real.exp_le_exp]
  -- the middle piece
  let mid : Circle × ℝ → Circle × ℝ := fun p => ((A (toPlane p)).1, (A (toPlane p)).2 + 1)
  have hmid_mem : ∀ p, p.2 ≤ c → 1 ≤ (K p).2 → (mid p).2 ∈ Icc (1 : ℝ) 2 := fun p h h' => by
    have h1 := (hAim ▸ mem_image_of_mem A ((hD p).2 ⟨h, h'⟩) :
      A (toPlane p) ∈ univ ×ˢ Icc (0 : ℝ) 1).2
    constructor <;> simp only [mid] <;> linarith [h1.1, h1.2]
  have hmid_low : ∀ p, (K p).2 = 1 → mid p = K p := fun p h => by
    have hp : toPlane p = γ (K p).1 := by
      show toPlane p = toPlane (K.symm ((K p).1, 1))
      rw [show ((K p).1, (1 : ℝ)) = K p from Prod.ext rfl h.symm, K.symm_apply_apply]
    simp only [mid, hp, hAγ, zero_add]
    exact Prod.ext rfl h.symm
  have hsph : ∀ θ : Circle, toPlane (θ, c) ∈ sphere (0 : ℂ) (Real.exp c) := fun θ => by
    rw [mem_sphere_zero_iff_norm, norm_toPlane]
  have hhigh : ∀ θ : Circle, (A (toPlane (θ, c))).2 = 1 := fun θ =>
    (hAb ▸ mem_image_of_mem A (hsph θ) : A (toPlane (θ, c)) ∈ univ ×ˢ ({1} : Set ℝ)).2
  have hDhigh : ∀ θ : Circle, toPlane (θ, c) ∈ D := fun θ =>
    (hD _).2 ⟨le_rfl, le_of_not_gt fun h => lt_irrefl c (hlow (θ, c) h.le)⟩
  let σ : Circle → Circle := fun θ => (A (toPlane (θ, c))).1
  have hσ : Continuous σ := continuous_fst.comp
    (hAc.comp_continuous (continuous_toPlane.comp (Continuous.prodMk_left c)) hDhigh)
  classical
  let f : Circle × ℝ → Circle × ℝ := fun p =>
    if (K p).2 ≤ 1 then K p else if p.2 ≤ c then mid p else (σ p.1, p.2 - c + 2)
  have hf₁ : ∀ p, (K p).2 ≤ 1 → f p = K p := fun p h => if_pos h
  have hf₂ : ∀ p, 1 ≤ (K p).2 → p.2 ≤ c → f p = mid p := fun p h h' => by
    rcases h.eq_or_lt with h | h
    · rw [hf₁ p h.ge, hmid_low p h.symm]
    · simp only [f, if_neg (not_le.2 h), if_pos h']
  have hf₃ : ∀ p : Circle × ℝ, c ≤ p.2 → f p = (σ p.1, p.2 - c + 2) := fun p h => by
    have h1 : 1 < (K p).2 := lt_of_not_ge fun h' => absurd (hlow p h') (not_lt.2 h)
    rcases h.eq_or_lt with rfl | h
    · rw [hf₂ p h1.le le_rfl]
      exact Prod.ext rfl (show (A (toPlane p)).2 + 1 = p.2 - p.2 + 2 by linarith [hhigh p.1])
    · simp only [f, if_neg (not_le.2 h1), if_neg (not_le.2 h)]
  have hfc : Continuous f := by
    refine continuous_if_le (continuous_snd.comp K.continuous) continuous_const
      K.continuous.continuousOn ?_ fun p hp => ?_
    · have hS : IsClosed {p : Circle × ℝ | 1 ≤ (K p).2} :=
        isClosed_le continuous_const (continuous_snd.comp K.continuous)
      have hS₁ := hS.inter (isClosed_le (f := fun p : Circle × ℝ => p.2) continuous_snd
        (continuous_const (y := c)))
      have hS₂ := hS.inter (isClosed_le (continuous_const (y := c))
        (continuous_snd : Continuous fun p : Circle × ℝ => p.2))
      have hm : ContinuousOn mid ({p | 1 ≤ (K p).2} ∩ {p | p.2 ≤ c}) :=
        have h := hAc.comp continuous_toPlane.continuousOn fun p hp => (hD p).2 ⟨hp.2, hp.1⟩
        (continuous_fst.comp_continuousOn h).prodMk
          ((continuous_snd.comp_continuousOn h).add continuousOn_const)
      refine ((hm.congr fun p hp => ?_).union_of_isClosed
        (((hσ.comp continuous_fst).prodMk (by fun_prop :
          Continuous fun p : Circle × ℝ => p.2 - c + 2)).continuousOn.congr fun p hp => ?_)
        hS₁ hS₂).mono fun p hp => (le_total p.2 c).imp (⟨hp, ·⟩) (⟨hp, ·⟩)
      · simp only [if_pos (show p.2 ≤ c from hp.2)]
      · rcases (show c ≤ p.2 from hp.2).eq_or_lt with rfl | h
        · simp only [if_pos le_rfl]
          exact Prod.ext rfl (by simp only [mid]; linarith [hhigh p.1])
        · simp only [if_neg (not_le.2 h), Function.comp_apply]
    · simp only [if_pos (hlow p hp.le).le, hmid_low p hp]
  have hlev : ∀ p, ((f p).2 ≤ 1 ↔ (K p).2 ≤ 1) ∧ ((f p).2 ≤ 2 ↔ p.2 ≤ c) := fun p => by
    rcases le_or_gt (K p).2 1 with h | h
    · rw [hf₁ p h]
      exact ⟨Iff.rfl, iff_of_true (by linarith) (hlow p h).le⟩
    rcases le_or_gt p.2 c with h' | h'
    · rw [hf₂ p h.le h']
      have h1 := hmid_mem p h' h.le
      refine ⟨iff_of_false (fun h2 => ?_) (not_le.2 h), iff_of_true h1.2 h'⟩
      have h01 : (A (toPlane p)).2 + 1 = 1 := le_antisymm h2 h1.1
      have h0 : (A (toPlane p)).2 = 0 := by linarith
      have hA : A (toPlane p) = A (γ (A (toPlane p)).1) := by
        rw [hAγ]
        exact Prod.ext rfl h0
      have := congrArg G (hAi ((hD p).2 ⟨h', h.le⟩) ((hD _).2 ⟨(hlow _ (by simp)).le, by simp⟩) hA)
      rw [hG, hGγ] at this
      have := congrArg norm this
      rw [norm_toPlane, Jordan.norm_ofReal_mul_circle he.le, Real.exp_eq_exp] at this
      linarith
    · rw [hf₃ p h'.le]
      exact ⟨iff_of_false (by simp only; linarith) (not_le.2 h),
        iff_of_false (by simp only; linarith) (not_le.2 h')⟩
  have hσb : Function.Bijective σ := by
    refine ⟨fun x y hxy => (Prod.ext_iff.1 (show (x, c) = (y, c) from ?_)).1, fun θ => ?_⟩
    · exact (toCylinder_toPlane (x, c)).symm.trans ((congrArg toCylinder (hAi (hDhigh x)
        (hDhigh y) (Prod.ext hxy ((hhigh x).trans (hhigh y).symm)))).trans
          (toCylinder_toPlane (y, c)))
    · obtain ⟨z, hz, hzA⟩ := (hAb.symm ▸ ⟨mem_univ θ, rfl⟩ :
        ((θ, 1) : Circle × ℝ) ∈ A '' sphere 0 (Real.exp c))
      have hz0 : z ≠ 0 := ne_zero_of_mem_sphere (Real.exp_pos c).ne' ⟨z, hz⟩
      refine ⟨(toCylinder z).1, ?_⟩
      have : ((toCylinder z).1, c) = toCylinder z := Prod.ext rfl (by
        simp [toCylinder, mem_sphere_zero_iff_norm.1 hz])
      simp [σ, this, toPlane_toCylinder hz0, hzA]
  have hfb : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · have h₁ : (K p).2 ≤ 1 ↔ (K q).2 ≤ 1 := by rw [← (hlev p).1, ← (hlev q).1, hpq]
      have h₂ : p.2 ≤ c ↔ q.2 ≤ c := by rw [← (hlev p).2, ← (hlev q).2, hpq]
      by_cases hp : (K p).2 ≤ 1
      · rw [hf₁ p hp, hf₁ q (h₁.1 hp)] at hpq
        exact K.injective hpq
      have hp' := not_le.1 hp
      have hq' := not_le.1 (h₁.not.1 hp)
      by_cases hc' : p.2 ≤ c
      · rw [hf₂ p hp'.le hc', hf₂ q hq'.le (h₂.1 hc')] at hpq
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hpq
        have := congrArg toCylinder (hAi ((hD p).2 ⟨hc', hp'.le⟩)
          ((hD q).2 ⟨h₂.1 hc', hq'.le⟩) (Prod.ext e₁ (add_right_cancel e₂)))
        rwa [toCylinder_toPlane, toCylinder_toPlane] at this
      · rw [hf₃ p (not_le.1 hc').le, hf₃ q (not_le.1 (h₂.not.1 hc')).le] at hpq
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hpq
        exact Prod.ext (hσb.1 e₁) (sub_left_inj.1 (add_right_cancel e₂))
    · rcases le_or_gt q.2 1 with h | h
      · exact ⟨K.symm q, by rw [hf₁ _ (by rw [K.apply_symm_apply]; exact h), K.apply_symm_apply]⟩
      rcases le_or_gt q.2 2 with h' | h'
      · obtain ⟨z, hz, hzA⟩ := (hAim.symm ▸ ⟨mem_univ q.1, by linarith, by linarith⟩ :
          ((q.1, q.2 - 1) : Circle × ℝ) ∈ A '' D)
        have hz0 : z ≠ 0 := fun h0 => hz.2 (h0 ▸ hball (mem_closedBall_self ha.le))
        rw [← toPlane_toCylinder hz0] at hz hzA
        obtain ⟨h1, h2⟩ := (hD _).1 hz
        refine ⟨toCylinder z, ?_⟩
        rw [hf₂ _ h2 h1]
        simp only [mid, hzA, sub_add_cancel, Prod.mk.eta]
      · obtain ⟨θ, hθ⟩ := hσb.2 q.1
        exact ⟨(θ, q.2 - 2 + c), by
          rw [hf₃ _ (by show c ≤ q.2 - 2 + c; linarith), hθ]
          exact Prod.ext rfl (by show q.2 - 2 + c - c + 2 = q.2; ring)⟩
  have hproper : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun Q hQ => ?_⟩
    obtain ⟨R, hR⟩ := (hQ.image continuous_snd).bddAbove
    refine ((K.isCompact_preimage.2 hQ).union
      ((isCompact_univ (X := Circle)).prod (isCompact_Icc (a := M) (b := max c (R + c))))
      ).of_isClosed_subset (hQ.isClosed.preimage hfc) fun p hp => ?_
    by_cases h : (K p).2 ≤ 1
    · exact Or.inl (by rw [mem_preimage, ← hf₁ p h]; exact hp)
    refine Or.inr ⟨mem_univ _, ?_, ?_⟩
    · by_contra hp'
      exact h (show (K p).2 < 1 from hU' (hM p.2 (not_le.1 hp').le)).le
    · rcases le_or_gt p.2 c with h' | h'
      · exact h'.trans (le_max_left _ _)
      · have h2 : (f p).2 ≤ R := hR ⟨f p, hp, rfl⟩
        rw [hf₃ p h'.le] at h2
        exact le_trans (by simp only at h2; linarith) (le_max_right _ _)
  refine ⟨(isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hfc, hproper.isClosedMap, hfb⟩).homeomorph f, c - 2, hf₁, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · show (f z).2 = _
    rw [hf₃ z (by linarith)]
    ring
  · linarith [hlow z hz]
  · linarith [le_max_right N 1]

end Homeomorph

end
