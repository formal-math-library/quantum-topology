/-
A plane braid carried by a family of diffeomorphisms which translate near the moving points.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Motions of plane braids

Finitely many points moving smoothly in an open set of the plane without meeting are carried by a
family supported in the set which near the starting points consists of translations, at their
true times.

## Main results

* `Manifold.exists_isSupportedFamily_braid`: the family.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold

/-- **The motion of a plane braid.**  For smooth paths `γ a` which over `[0, 1]` stay in the open
set `U` and never meet there is a family supported in `U` whose stage `t ∈ [0, 1]` translates a
neighbourhood of every starting point by the displacement at time `t`. -/
theorem exists_isSupportedFamily_braid {ι : Type*} [Finite ι] {U : Set ℂ} (hU : IsOpen U)
    {γ : ι → ℝ → ℂ} (hγ : ∀ a, ContDiff ℝ ∞ (γ a)) (hmem : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, γ a t ∈ U)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective fun a => γ a t) :
    ∃ (Φ : ℝ → ℂ → ℂ) (δ : ℝ), 0 < δ ∧ IsSupportedFamily U Φ ∧
      ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z - γ a 0‖ < δ → Φ t z = z + (γ a t - γ a 0) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  -- the germ: translations near the starting points, over a line of times
  obtain ⟨δ₀, hδ₀, hsep⟩ : ∃ δ₀ > (0 : ℝ), ∀ a b, a ≠ b → 2 * δ₀ ≤ ‖γ a 0 - γ b 0‖ := by
    have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b → 2 * δ ≤ ‖γ a 0 - γ b 0‖ :=
      eventually_all.2 fun a => eventually_all.2 fun b => by
        by_cases hab : a = b
        · exact Eventually.of_forall fun δ hne => absurd hab hne
        · have h : 0 < ‖γ a 0 - γ b 0‖ / 2 := half_pos (norm_pos_iff.2
            (sub_ne_zero.2 fun e => hab (hinj 0 ⟨le_rfl, zero_le_one⟩ e)))
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with δ hδ _
          rw [mem_Iio] at hδ
          linarith
    exact (h0.and h1).exists
  set W : Set (ℝ × ℂ) := ⋃ a, univ ×ˢ ball (γ a 0) δ₀
  let disp : ℝ → ℂ → ℂ := fun u z =>
    ∑ a, if z ∈ ball (γ a 0) δ₀ then γ a u - γ a 0 else 0
  have hdisp : ∀ a, ∀ z ∈ ball (γ a 0) δ₀, ∀ u, disp u z = γ a u - γ a 0 := fun a z hz u => by
    simp only [disp]
    rw [Finset.sum_eq_single a, if_pos hz]
    · intro b _ hb
      rw [if_neg]
      intro hzb
      have := hsep b a hb
      rw [mem_ball, dist_eq_norm] at hz hzb
      have h2 := norm_sub_le_norm_sub_add_norm_sub (γ b 0) z (γ a 0)
      rw [norm_sub_rev (γ b 0) z] at h2
      exact h2.not_gt ((add_lt_add hzb hz).trans_le ((two_mul _).symm.trans_le this))
    · simp
  let f : ℝ → ℝ × ℂ → ℝ × ℂ := fun s p => (p.1, p.2 + disp (s * p.1) p.2)
  have hW : IsOpen W := isOpen_iUnion fun a => isOpen_univ.prod isOpen_ball
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    rintro ⟨s, p⟩ ⟨-, hp⟩
    obtain ⟨a, -, ha⟩ := mem_iUnion.1 hp
    refine ContDiffAt.contDiffWithinAt ?_
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1, q.2.2 + (γ a (q.1 * q.2.1) - γ a 0)) :=
      (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
        (((hγ a).comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).sub contDiff_const))
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ball.preimage (continuous_snd.comp continuous_snd)).mem_nhds ha]
      with q hq
    show (q.2.1, q.2.2 + disp (q.1 * q.2.1) q.2.2) = _
    rw [hdisp a q.2.2 hq]
  let K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ range fun a => γ a 0
  have hKW : K ⊆ W := by
    rintro ⟨t, z⟩ ⟨-, a, rfl⟩
    exact mem_iUnion.2 ⟨a, mem_univ _, mem_ball_self hδ₀⟩
  have hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s * t ∈ Icc (0 : ℝ) 1 :=
    fun s hs t ht => ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
  have hfK : ∀ a s t, f s (t, γ a 0) = (t, γ a (s * t)) := fun a s t => by
    simp [f, hdisp a _ (mem_ball_self hδ₀)]
  obtain ⟨Θ, τ, hΘ, hside, -, -, hτ1, -, hgerm⟩ := exists_supportedFamily_extending
    (isCompact_Icc.prod (finite_range _).isCompact) hW hKW hf
    (fun p hp => by
      obtain ⟨a, -, ha⟩ := mem_iUnion.1 hp
      simp [f, hdisp a _ ha])
    (O := univ ×ˢ U) (isOpen_univ.prod hU) (V := ∅) isOpen_empty (fun _ _ h => h.1.elim)
    (fun s hs => by
      rintro ⟨t, _⟩ ⟨ht, a, rfl⟩ ⟨t', _⟩ ⟨-, b, rfl⟩ e
      simp only [hfK, Prod.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rw [hinj _ (hst s hs t ht) e])
    (fun s hs p hp => by
      obtain ⟨a, -, ha⟩ := mem_iUnion.1 (hKW hp)
      let c' : ℝ → ℂ := fun u => γ a (s * u) - γ a 0
      have hc : HasFDerivAt c' ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv c' p.1)) p.1 :=
        (((hγ a).comp (contDiff_const.mul contDiff_id)).sub
          contDiff_const).differentiable (by simp) _ |>.hasDerivAt.hasFDerivAt
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add (hc.comp p hasFDerivAt_fst))
      rw [(hd.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds ha] with q hq
        show (q.1, q.2 + disp (s * q.1) q.2) = _
        rw [hdisp a _ hq]
        rfl)).fderiv]
      refine bijective_iff_has_inverse.2
        ⟨fun v => (v.1, v.2 - v.1 • deriv c' p.1), fun v => ?_, fun v => ?_⟩ <;>
        simp)
    fun s hs => by
      rintro ⟨t, _⟩ ⟨ht, a, rfl⟩
      exact Or.inl (by rw [hfK]; exact ⟨mem_univ _, hmem a _ (hst s hs t ht)⟩)
  -- the times are kept
  have hfst : ∀ s p, (Θ s p).1 = p.1 := fun s p => by
    have h := hside (ContinuousLinearMap.fst ℝ ℝ ℂ) p.1 ((1 : ℝ), (0 : ℂ)) rfl
      (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) (by simp))
      (fun r _ y _ => Iff.rfl) s p
    simp only [ContinuousLinearMap.coe_fst', sub_self, sign_zero, sign_eq_zero_iff, sub_eq_zero]
      at h
    exact h
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨h1, -, -, C, hC, hCU, hid⟩ := hΘ
  obtain ⟨h1', -, -, -⟩ := hΘ'
  have hfst' : ∀ s p, (Θ' s p).1 = p.1 := fun s p => by
    rw [← hfst s (Θ' s p), (hinv s p).2]
  have hpair : ∀ u z, Θ 1 (u, z) = (u, (Θ 1 (u, z)).2) := fun u z => Prod.ext (hfst _ _) rfl
  have hpair' : ∀ u z, Θ' 1 (u, z) = (u, (Θ' 1 (u, z)).2) := fun u z => Prod.ext (hfst' _ _) rfl
  -- the stage at time `t` after the inverse of the stage at time `0`
  have hKc : IsCompact K := isCompact_Icc.prod (finite_range _).isCompact
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hKc.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hgerm : K ⊆ interior {y | ∀ s, Θ s y = f (τ s) y})
  have key : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z - γ a 0‖ < min δ₀ δ₁ →
      (Θ 1 (t, z)).2 = z + (γ a t - γ a 0) := fun a t ht z hz => by
    have hmem : (t, z) ∈ {y | ∀ s, Θ s y = f (τ s) y} := interior_subset (hδ₁' (by
      rw [mem_thickening_iff]
      exact ⟨(t, γ a 0), ⟨ht, a, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact hz.trans_le (min_le_right _ _)⟩))
    rw [hmem 1, hτ1]
    show z + disp (1 * t) z = _
    rw [one_mul, hdisp a z (by
      rw [mem_ball, dist_eq_norm]; exact hz.trans_le (min_le_left _ _))]
  refine ⟨fun u z => (Θ 1 (u, (Θ' 1 (0, z)).2)).2, min δ₀ δ₁, lt_min hδ₀ hδ₁,
    ⟨?_, fun z => ?_, ⟨fun u z => (Θ 1 (0, (Θ' 1 (u, z)).2)).2, ?_, fun u z => ?_⟩,
      Prod.snd '' C, hC.image continuous_snd, ?_, fun u z hz => ?_⟩, fun a t ht z hz => ?_⟩
  · exact (contDiff_snd.comp (h1.comp (contDiff_const.prodMk (contDiff_fst.prodMk
      (contDiff_snd.comp (h1'.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_snd))))))))
  · show (Θ 1 (0, (Θ' 1 (0, z)).2)).2 = z
    rw [← hpair', (hinv 1 _).2]
  · exact (contDiff_snd.comp (h1.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_snd.comp (h1'.comp (contDiff_const.prodMk
        (contDiff_fst.prodMk contDiff_snd))))))))
  · constructor
    · show (Θ 1 (0, (Θ' 1 (u, (Θ 1 (u, (Θ' 1 (0, z)).2)).2)).2)).2 = z
      rw [← hpair, (hinv 1 _).1]
      show (Θ 1 (0, (Θ' 1 (0, z)).2)).2 = z
      rw [← hpair', (hinv 1 _).2]
    · show (Θ 1 (u, (Θ' 1 (0, (Θ 1 (0, (Θ' 1 (u, z)).2)).2)).2)).2 = z
      rw [← hpair, (hinv 1 _).1]
      show (Θ 1 (u, (Θ' 1 (u, z)).2)).2 = z
      rw [← hpair', (hinv 1 _).2]
  · rintro _ ⟨p, hp, rfl⟩
    exact (hCU hp).2
  · have hzC : ∀ v, (v, z) ∉ C := fun v h => hz ⟨_, h, rfl⟩
    have e' : Θ' 1 (0, z) = (0, z) := by
      have := (hinv 1 (0, z)).1
      rwa [hid 1 _ (hzC 0)] at this
    show (Θ 1 (u, (Θ' 1 (0, z)).2)).2 = z
    rw [e']
    exact congrArg Prod.snd (hid 1 _ (hzC u))
  · have e : Θ 1 (0, z) = (0, z) := by
      rw [hpair, key a 0 ⟨le_rfl, zero_le_one⟩ z hz, sub_self, add_zero]
    have e' : Θ' 1 (0, z) = (0, z) := by
      have := (hinv 1 (0, z)).1
      rwa [e] at this
    show (Θ 1 (t, (Θ' 1 (0, z)).2)).2 = _
    rw [e']
    exact key a t ht z hz

end Manifold

end
