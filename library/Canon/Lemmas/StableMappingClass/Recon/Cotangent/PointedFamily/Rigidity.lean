/-
Automorphisms of nearby fibres near the identity are the identity.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Forget
import Canon.Lemmas.StableMappingClass.Recon.Framed.LimitVectors
import Canon.Lemmas.StableMappingClass.Recon.Framed.VectorRigidity
import Mathlib.Analysis.Complex.Liouville

/-!
# Rigidity of automorphisms along a family

The automorphism groups of the fibres near a given one are finite of bounded order.  A holomorphic
map of a disc near the identity with a given power equal to the identity commutes with the sum of
its powers, which is injective near the centre, so it is the identity there.  Hence automorphisms
of fibres tending to the identity of the limiting fibre are identities eventually.

## Main results

* `StableMappingClass.Recon.eq_self_of_iterate_of_near`.
* `StableMappingClass.Recon.BallFamilyData.eventually_eq_id`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- Powers of a map moving the points of a disc by at most `η` move those of the half disc by at
most as many times `η`, inside the disc. -/
theorem norm_iterate_sub_le {T : ℂ → ℂ} {t η : ℝ} {N : ℕ}
    (hT : ∀ z ∈ ball (0 : ℂ) t, ‖T z - z‖ ≤ η) (hη : 0 ≤ η) (hN : 2 * (N * η) ≤ t) :
    ∀ j ≤ N, ∀ z ∈ ball (0 : ℂ) (t / 2), ‖T^[j] z - z‖ ≤ j * η ∧ T^[j] z ∈ ball (0 : ℂ) t := by
  intro j
  induction j with
  | zero =>
    intro _ z hz
    rw [mem_ball_zero_iff] at hz
    simp only [iterate_zero, id, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl, true_and,
      mem_ball_zero_iff]
    linarith [norm_nonneg z]
  | succ j ih =>
    intro hj z hz
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj) z hz
    have h3 : ‖T^[j + 1] z - z‖ ≤ (j + 1 : ℕ) * η := by
      rw [iterate_succ_apply']
      push_cast
      linarith [norm_sub_le_norm_sub_add_norm_sub (T (T^[j] z)) (T^[j] z) z, hT _ h2]
    have h4 : ((j + 1 : ℕ) : ℝ) * η ≤ N * η :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hη
    rw [mem_ball_zero_iff] at hz ⊢
    exact ⟨h3, by linarith [norm_le_norm_add_norm_sub' (T^[j + 1] z) z]⟩

/-- A holomorphic map of a disc near the identity with a given power equal to the identity is the
identity near the centre. -/
theorem eq_self_of_iterate_of_near {T : ℂ → ℂ} {t η : ℝ} {N : ℕ} (hN : N ≠ 0)
    (hd : DifferentiableOn ℂ T (ball 0 t)) (hT : ∀ z ∈ ball (0 : ℂ) t, ‖T z - z‖ ≤ η)
    (hη : 0 < η) (hsmall : 10 * (N * η) ≤ t) (hper : ∀ z ∈ ball (0 : ℂ) (t / 2), T^[N] z = z) :
    ∀ z ∈ ball (0 : ℂ) (t / 8), T z = z := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hηt : 10 * η ≤ t := le_trans (by nlinarith) hsmall
  have hj := norm_iterate_sub_le hT hη.le (by nlinarith : 2 * (N * η) ≤ t)
  have hiter : ∀ j ≤ N, DifferentiableOn ℂ T^[j] (ball 0 (t / 2)) := by
    intro j
    induction j with
    | zero => exact fun _ => differentiableOn_id
    | succ j ih =>
      intro h
      rw [iterate_succ']
      exact hd.comp (ih (Nat.le_of_succ_le h)) fun z hz => (hj j (Nat.le_of_succ_le h) z hz).2
  set φ : ℂ → ℂ := fun z => ∑ j ∈ Finset.range N, (T^[j] z - z)
  have hφd : DifferentiableOn ℂ φ (ball 0 (t / 2)) := DifferentiableOn.fun_sum fun j hjN =>
    (hiter j (Finset.mem_range.1 hjN).le).sub differentiableOn_id
  have hφb : ∀ z ∈ ball (0 : ℂ) (t / 2), ‖φ z‖ ≤ N * (N * η) := fun z hz =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hjN =>
      (hj j (Finset.mem_range.1 hjN).le z hz).1.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (Finset.mem_range.1 hjN).le) hη.le)).trans (by simp))
  -- the derivative of the difference is small on the quarter disc
  have hderiv : ∀ z ∈ ball (0 : ℂ) (t / 4), ‖deriv φ z‖ ≤ N * (8 * (N * η) / t) := fun z hz => by
    have hsub : closedBall z (t / 8) ⊆ ball 0 (t / 2) := fun u hu => by
      rw [mem_closedBall, dist_eq_norm] at hu
      rw [mem_ball_zero_iff] at hz ⊢
      linarith [norm_le_norm_add_norm_sub' u z]
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
      ((hφd.mono hsub).diffContOnCl_ball subset_rfl)
      fun u hu => hφb u (hsub (sphere_subset_closedBall hu))).trans ?_
    field_simp
    rfl
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) (t / 4) := ball_subset_ball (by linarith) hz
  have hz2 : z ∈ ball (0 : ℂ) (t / 2) := ball_subset_ball (by linarith) hz
  have hTz : T z ∈ ball (0 : ℂ) (t / 4) := by
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_le_norm_add_norm_sub' (T z) z,
      hT z (by rw [mem_ball_zero_iff]; linarith)]
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => hφd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hu)))
    hderiv (convex_ball 0 (t / 4)) hz' hTz
  have hkey : φ (T z) - φ z = (N : ℂ) * (z - T z) := by
    have h1 := (Finset.sum_range_succ' (fun j => T^[j] z) N).symm.trans
      (Finset.sum_range_succ (fun j => T^[j] z) N)
    simp only [iterate_zero_apply, hper z hz2, iterate_succ_apply] at h1
    simp only [φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linear_combination h1
  rw [hkey, norm_mul, Complex.norm_natCast, norm_sub_rev z] at hlip
  by_contra hne
  have hpos : 0 < ‖T z - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hlt : 8 * (N * η) / t < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith
  nlinarith [mul_pos (lt_of_lt_of_le one_pos hN1) hpos]

namespace BallFamilyData

variable {g n d : ℕ} (B : BallFamilyData g n d)

/-- Automorphisms of the fibres near a given one have a common order. -/
theorem exists_eventually_iterate_eq_id (hg : 2 < 2 * g + n) (b₀ : BallBase d) :
    ∃ N ≠ 0, ∀ᶠ b in 𝓝 b₀, ∀ e : RiemannSurface.Biholomorph (B.curve b).carrier
      (B.curve b).carrier, IsNodalIso (B.curve b) (B.curve b) e →
        ∀ y, (⇑e.toEquiv)^[N] y = y := by
  obtain ⟨c, hc0, hcard, -⟩ := exists_orbifoldChart hg (B.curve b₀)
  refine ⟨(Nat.card c.G).factorial, Nat.factorial_ne_zero _, ?_⟩
  have hmem := B.continuous_mk_curve.continuousAt.eventually_mem (x := b₀)
    (c.isOpen_target.mem_nhds (hc0 ▸ c.center_mem_target))
  filter_upwards [hmem] with b ⟨v, hv, hvb⟩ e he y
  have := finite_automorphisms hg (B.curve b)
  have hle : Nat.card (automorphisms (B.curve b)) ≤ Nat.card c.G := by
    rw [hcard v hv _ hvb.symm]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hpow := orderOf_dvd_iff_pow_eq_one.1 (((orderOf_dvd_natCard
    (⟨e.toEquiv, e, he, rfl⟩ : automorphisms (B.curve b)))).trans
      (Nat.dvd_factorial Nat.card_pos hle))
  have h := congrArg (fun σ : automorphisms (B.curve b) =>
    (σ : Equiv.Perm (B.curve b).carrier) y) hpow
  simpa [Equiv.Perm.coe_pow] using h

/-- **Rigidity.**  Automorphisms of fibres tending to the identity of the limiting fibre are
identities eventually. -/
theorem eventually_eq_id (hg : 2 < 2 * g + n) {b₀ : BallBase d} {b : ℕ → BallBase d}
    (hb : Tendsto b atTop (𝓝 b₀))
    (e : ∀ k, RiemannSurface.Biholomorph (B.curve (b k)).carrier (B.curve (b k)).carrier)
    (he : ∀ k, IsNodalIso (B.curve (b k)) (B.curve (b k)) (e k))
    (ht : TendsToMap B B atTop (b₀ := b₀) (b₀' := b₀) (fun k => ⇑(e k).toEquiv) id) :
    ∀ᶠ k in atTop, ∀ y, (e k).toEquiv y = y := by
  obtain ⟨N, hN, hord⟩ := B.exists_eventually_iterate_eq_id hg b₀
  obtain ⟨x₀⟩ := nonempty_carrier (B.curve b₀)
  obtain ⟨Φ, ψ, -, -, hmem, hΦ0, hψ⟩ := B.exists_fibreCharts b₀ x₀
  have hzero : ((0 : ℂ), (0 : Fin d → ℂ)) ∈ Φ.target := hΦ0 ▸ Φ.map_source hmem
  obtain ⟨t, ht0, htsub⟩ := Metric.mem_nhds_iff.1
    ((Continuous.prodMk_left (0 : Fin d → ℂ)).continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hzero))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  set η : ℝ := t / (20 * N) with hη
  have hη0 : 0 < η := div_pos ht0 (by linarith)
  have hc : Tendsto (fun k => (b k : Fin d → ℂ) - b₀) atTop (𝓝 0) := by
    simpa using ((continuous_subtype_val.tendsto b₀).comp hb).sub_const (b₀ : Fin d → ℂ)
  set T : ℕ → ℂ → ℂ := fun k z => ψ (b k) ((e k).toEquiv ((ψ (b k)).symm z))
  -- near each point of the smaller closed disc the maps move points little
  have hloc : ∀ z ∈ closedBall (0 : ℂ) (t / 2), ∃ S ∈ 𝓝 z, ∀ᶠ k in atTop, ∀ u ∈ S,
      u ∈ (ψ (b k)).target ∧ (e k).toEquiv ((ψ (b k)).symm u) ∈ (ψ (b k)).source ∧
        ‖T k u - u‖ ≤ η := by
    intro z hz
    have hzt : (z, (0 : Fin d → ℂ)) ∈ Φ.target := htsub
      (closedBall_subset_ball (by linarith) hz)
    have hz₀ : z ∈ (ψ b₀).target := (hψ b₀).2.2.2.2.1.superset (by simpa using hzt)
    have hxz : B.incl b₀ ((ψ b₀).symm z) = Φ.symm (z, 0) := by
      rw [(hψ b₀).2.2.2.2.2 z hz₀, sub_self]
    obtain ⟨V, hVdef⟩ : ∃ V, V = Φ.source ∩ (fun y => (Φ y).1) ⁻¹' ball z (η / 2) := ⟨_, rfl⟩
    have hV : V ∈ 𝓝 (B.incl b₀ (id ((ψ b₀).symm z))) := by
      rw [id, hxz, hVdef]
      refine inter_mem (Φ.open_source.mem_nhds (Φ.map_target hzt)) ?_
      refine (continuous_fst.continuousAt.comp
        (Φ.continuousAt (Φ.map_target hzt))).preimage_mem_nhds ?_
      simpa [Φ.right_inv hzt] using ball_mem_nhds z (half_pos hη0)
    obtain ⟨O, hO, hev⟩ := ht _ V hV
    rw [hxz] at hO
    obtain ⟨S, hS, S', hS', hSS⟩ := mem_nhds_prod_iff.1 (inter_mem (Φ.open_target.mem_nhds hzt)
      ((Φ.continuousAt_symm hzt).preimage_mem_nhds hO))
    refine ⟨S ∩ ball z (η / 2), inter_mem hS (ball_mem_nhds _ (half_pos hη0)), ?_⟩
    filter_upwards [hev, hc.eventually_mem hS'] with k hk hkS u hu
    obtain ⟨h1, h2⟩ := hSS (mk_mem_prod hu.1 hkS)
    have hu' : u ∈ (ψ (b k)).target := (hψ (b k)).2.2.2.2.1.superset h1
    have h3 := hk ((ψ (b k)).symm u) (by rw [(hψ (b k)).2.2.2.2.2 u hu']; exact h2)
    rw [hVdef] at h3
    refine ⟨hu', (hψ (b k)).2.1.superset h3.1, ?_⟩
    have h4 : ‖T k u - z‖ < η / 2 := by
      simpa [T, (hψ (b k)).2.2.1, dist_eq_norm] using h3.2
    have h5 : ‖z - u‖ < η / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hu.2
    linarith [norm_sub_le_norm_sub_add_norm_sub (T k u) z u]
  choose! S hS hev using hloc
  obtain ⟨s, hs, hcover⟩ := (isCompact_closedBall (0 : ℂ) (t / 2)).elim_nhds_subcover S hS
  filter_upwards [(s.finite_toSet.eventually_all).2 fun z hz => hev z (hs z hz),
    hb.eventually hord] with k hk hkN
  have hall : ∀ u ∈ ball (0 : ℂ) (t / 2), u ∈ (ψ (b k)).target ∧
      (e k).toEquiv ((ψ (b k)).symm u) ∈ (ψ (b k)).source ∧ ‖T k u - u‖ ≤ η := fun u hu => by
    obtain ⟨z, hz, huz⟩ := mem_iUnion₂.1 (hcover (ball_subset_closedBall hu))
    exact hk z hz u huz
  have hNη : (N : ℝ) * η = t / 20 := by
    rw [hη]
    field_simp
  have hit := norm_iterate_sub_le (fun u hu => (hall u hu).2.2) hη0.le
    (show 2 * (N * η) ≤ t / 2 by linarith)
  have hconj : ∀ u ∈ ball (0 : ℂ) (t / 2 / 2), ∀ j ≤ N,
      (ψ (b k)).symm ((T k)^[j] u) = (⇑(e k).toEquiv)^[j] ((ψ (b k)).symm u) := by
    intro u hu j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      have h := hall _ (hit j (Nat.le_of_succ_le hj) u hu).2
      rw [iterate_succ_apply', iterate_succ_apply', ← ih (Nat.le_of_succ_le hj)]
      exact (ψ (b k)).left_inv h.2.1
  have hdiff : DifferentiableOn ℂ (T k) (ball 0 (t / 2)) := fun u hu => by
    obtain ⟨hu1, hu2, -⟩ := hall u hu
    refine (mdifferentiableAt_iff_differentiableAt.1 ?_).differentiableWithinAt
    exact (((contMDiffOn_of_mem_maximalAtlas (hψ (b k)).1).mdifferentiableOn (n := ω)
      (by simp)).mdifferentiableAt ((ψ (b k)).open_source.mem_nhds hu2)).comp u
        (((e k).mdifferentiable_toFun _).comp u
          (((contMDiffOn_symm_of_mem_maximalAtlas (hψ (b k)).1).mdifferentiableOn (n := ω)
            (by simp)).mdifferentiableAt ((ψ (b k)).open_target.mem_nhds hu1)))
  have hfix := eq_self_of_iterate_of_near hN hdiff (fun u hu => (hall u hu).2.2) hη0
    (by linarith) fun u hu => by
      have hu' : u ∈ ball (0 : ℂ) (t / 2) := ball_subset_ball (by linarith) hu
      have h := hconj u hu N le_rfl
      rw [hkN (e k) (he k)] at h
      exact (ψ (b k)).symm.injOn (hall _ (hit N le_rfl u hu).2).1 (hall u hu').1 h
  -- the automorphism is the identity near a point
  set c : ℂ := 0
  have hcball : ball (0 : ℂ) (t / 2 / 8) ∈ 𝓝 c := ball_mem_nhds _ (by linarith)
  have hctarget : c ∈ (ψ (b k)).target := (hall 0 (mem_ball_self (by linarith))).1
  set p := (ψ (b k)).symm c with hp
  have hnear : ∀ᶠ y in 𝓝 p, (e k).toEquiv y = id y := by
    have hps : p ∈ (ψ (b k)).source := (ψ (b k)).map_target hctarget
    filter_upwards [(ψ (b k)).open_source.mem_nhds hps, ((ψ (b k)).continuousAt hps
      ).preimage_mem_nhds (by rwa [hp, (ψ (b k)).right_inv hctarget])] with y hy hy'
    have hy2 := hall _ (ball_subset_ball (by linarith) hy')
    have h := congrArg (ψ (b k)).symm (hfix _ hy')
    simp only [T, (ψ (b k)).left_inv hy, id] at h hy2 ⊢
    rwa [(ψ (b k)).left_inv hy2.2.1] at h
  intro y
  have := connectedSpace_carrier_of_nodes_eq_zero (B.curve (b k)) (B.nodes_eq _)
  exact apply_eq_of_eventuallyEq (e k).mdifferentiable_toFun mdifferentiable_id hnear
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ y)

end BallFamilyData

end StableMappingClass.Recon
