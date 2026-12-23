import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The motion of a time-dependent field of compact support

A smooth time-dependent field on a finite-dimensional space which vanishes outside a compact set
and outside a bounded span of time moves every point along its trajectories by an isotopy to the
identity; where the field always vanishes, nothing moves, and no set is left through a part of
its frontier that does not move.

## Main results

* `Canon.exists_timeField_motion`
* `Canon.image_eq_of_family_fix_frontier`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff NNReal

namespace Canon

/-- A continuous family of bijections that starts at the identity and fixes the frontier of a
closed set keeps the set. -/
theorem image_eq_of_family_fix_frontier {E : Type*} [TopologicalSpace E] {Φ : ℝ → E → E}
    (hΦ : Continuous fun p : ℝ × E ↦ Φ p.1 p.2) (hbij : ∀ t, Bijective (Φ t))
    (h0 : ∀ x, Φ 0 x = x) {D : Set E} (hD : IsClosed D)
    (hfix : ∀ t, ∀ x ∈ frontier D, Φ t x = x) (t : ℝ) : Φ t '' D = D := by
  have hside : ∀ x ∉ frontier D, (x ∈ D ↔ Φ t x ∈ D) := fun x hx ↦ by
    have hpre : IsPreconnected (range fun s ↦ Φ s x) :=
      isPreconnected_range (hΦ.comp (continuous_id.prodMk continuous_const))
    have hout : range (fun s ↦ Φ s x) ⊆ interior D ∪ Dᶜ := by
      rintro _ ⟨s, rfl⟩
      by_cases h : Φ s x ∈ D
      · refine Or.inl (by_contra fun hi ↦ hx ?_)
        have hf : Φ s x ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨h, hi⟩
        exact (hbij s).1 (hfix s _ hf) ▸ hf
      · exact Or.inr h
    have h1 : x ∈ range fun s ↦ Φ s x := ⟨0, h0 x⟩
    have h2 : Φ t x ∈ range fun s ↦ Φ s x := ⟨t, rfl⟩
    rcases hpre.subset_or_subset isOpen_interior hD.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hout with h | h
    · exact iff_of_true (interior_subset (h h1)) (interior_subset (h h2))
    · exact iff_of_false (h h1) (h h2)
  have hiff : ∀ x, x ∈ D ↔ Φ t x ∈ D := fun x ↦ by
    by_cases hx : x ∈ frontier D
    · rw [hfix t x hx]
    · exact hside x hx
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).1 hx
  · obtain ⟨x, rfl⟩ := (hbij t).2 y
    exact ⟨x, (hiff x).2 hy, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth time-dependent field that vanishes outside `[a, b] × K` gives a smooth family of
diffeomorphisms from the identity, fixed outside `K`, along which every trajectory runs. -/
theorem exists_timeField_motion {X : ℝ × E → E} (hX : ContDiff ℝ ∞ X) {K : Set E}
    (hK : IsCompact K) {a b : ℝ} (hsupp : ∀ p, p ∉ Icc a b ×ˢ K → X p = 0) :
    ∃ Φ : ℝ → (E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E),
      ContDiff ℝ ∞ (fun p : ℝ × E ↦ Φ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E ↦ (Φ p.1).symm p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ x, (∀ s, X (s, x) = 0) → ∀ t, Φ t x = x) ∧
      (∀ x t, HasDerivAt (fun s ↦ Φ s x) (X (t, Φ t x)) t) ∧
      ∀ c : ℝ → E, (∀ s, HasDerivAt c (X (s, c s)) s) → ∀ t, Φ t (c 0) = c t := by
  have hcs : HasCompactSupport X :=
    HasCompactSupport.intro (isCompact_Icc.prod hK) fun p hp ↦ hsupp p hp
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hX (by simp)
  obtain ⟨B, hB⟩ := hX.continuous.bounded_above_of_compact_support hcs
  let V : ℝ × E → ℝ × E := fun p ↦ (1, X p)
  have hV : LipschitzWith L V := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Prod.dist_eq]
    exact max_le (by simp [V]; positivity) (hL.dist_le_mul p q)
  have hVb : ∀ p, ‖V p‖ ≤ ((max 1 B).toNNReal : ℝ≥0) := fun p ↦ by
    rw [Real.coe_toNNReal _ (le_max_of_le_left zero_le_one), Prod.norm_def]
    exact max_le (by simp [V]) ((hB p).trans (le_max_right _ _))
  have hVs : ContDiff ℝ ∞ V := contDiff_const.prodMk hX
  obtain ⟨ψ, hψ, hψ0, hadd, hψd⟩ := exists_smoothFlow hV hVb hVs
  have huniq : ∀ γ : ℝ → ℝ × E, (∀ t, HasDerivAt γ (V (γ t)) t) → ∀ t, ψ t (γ 0) = γ t :=
    fun γ hγ t ↦ congrFun (integralCurve_unique hV (fun u ↦ hψd (γ 0) u) hγ
      (by rw [hψ0])) t
  have hfst : ∀ t p, (ψ t p).1 = p.1 + t := by
    intro t p
    have hd : ∀ u, HasDerivAt (fun u ↦ (ψ u p).1 - u) 0 u := fun u ↦ by
      have h := ((hasFDerivAt_fst (p := ψ u p)).comp_hasDerivAt u (hψd p u)).fun_sub
        (hasDerivAt_id u)
      simpa [V] using h
    have h := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
      (fun u ↦ (hd u).deriv) t 0
    simp [hψ0] at h
    linarith
  have hpair : ∀ t p, ψ t p = (p.1 + t, (ψ t p).2) := fun t p ↦
    Prod.ext (hfst t p) rfl
  have hinv : ∀ t s x, (ψ (-t) (s + t, (ψ t (s, x)).2)).2 = x := fun t s x ↦ by
    rw [← hpair t (s, x), ← hadd, neg_add_cancel, hψ0]
  let Φ : ℝ → (E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) := fun t ↦
    { toFun := fun x ↦ (ψ t (0, x)).2
      invFun := fun y ↦ (ψ (-t) (t, y)).2
      left_inv := fun x ↦ by simpa using hinv t 0 x
      right_inv := fun y ↦ by simpa using hinv (-t) t y
      contMDiff_toFun := (contDiff_snd.comp
        (hψ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))).contMDiff
      contMDiff_invFun := (contDiff_snd.comp
        (hψ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))).contMDiff }
  refine ⟨Φ, contDiff_snd.comp (hψ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))),
    contDiff_snd.comp (hψ.comp (contDiff_fst.neg.prodMk (contDiff_fst.prodMk contDiff_snd))),
    fun x ↦ congrArg Prod.snd (hψ0 (0, x)), fun x hx t ↦ ?_, fun x t ↦ ?_, fun c hc t ↦ ?_⟩
  · refine congrArg Prod.snd (huniq (fun s ↦ (s, x)) (fun s ↦ ?_) t)
    simpa [V, hx] using (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  · refine ((hasFDerivAt_snd (p := ψ t (0, x))).comp_hasDerivAt t (hψd (0, x) t)).congr_deriv ?_
    show X (ψ t (0, x)) = X (t, (ψ t (0, x)).2)
    rw [show ((t : ℝ), (ψ t (0, x)).2) = ψ t (0, x) from
      Prod.ext (by simp [hfst t (0, x)]) rfl]
  · exact congrArg Prod.snd (huniq (fun s ↦ (s, c s))
      (fun s ↦ (hasDerivAt_id s).prodMk (hc s)) t)

/-- The last member of such a family is isotopic to the identity inside any set holding `K`. -/
theorem exists_timeField_isotopy {X : ℝ × E → E} (hX : ContDiff ℝ ∞ X) {K : Set E}
    (hK : IsCompact K) {a b : ℝ} (hsupp : ∀ p, p ∉ Icc a b ×ˢ K → X p = 0) {U : Set E}
    (hKU : K ⊆ U) :
    ∃ h : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, IsIsotopicToIdIn 𝓘(ℝ, E) U h ∧
      (∀ x, (∀ s, X (s, x) = 0) → h x = x) ∧
      (∀ c : ℝ → E, (∀ s, HasDerivAt c (X (s, c s)) s) → h (c 0) = c 1) ∧
      ∀ D : Set E, IsClosed D → (∀ s, ∀ x ∈ frontier D, X (s, x) = 0) → h '' D = D := by
  obtain ⟨Φ, hΦ, hΦ', h0, hfix, -, htr⟩ := exists_timeField_motion hX hK hsupp
  refine ⟨Φ 1, ⟨Φ, ?_, ?_, h0, rfl, K, hK, hKU,
    fun t x hx ↦ hfix x (fun s ↦ hsupp _ fun h ↦ hx h.2) t⟩,
    fun x hx ↦ hfix x hx 1, fun c hc ↦ htr c hc 1, fun D hD hX0 ↦ ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΦ.contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΦ'.contMDiff
  · exact image_eq_of_family_fix_frontier hΦ.continuous (fun t ↦ (Φ t).bijective) h0 hD
      (fun t x hx ↦ hfix x (fun s ↦ hX0 s x hx) t) 1

end Canon

end
