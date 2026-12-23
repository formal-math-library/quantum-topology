import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedWindow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A period beside the unit circle

A compact part of a period of space that avoids the moved south ray is carried by one motion of
space beside the unit circle to the points that zero surgery, followed by the isotopy of the
product that moved the ray, sends to the classes of the given ones.

## Main results

* `Canon.CircleSurgery.exists_ambientIsotopy_periodWindow`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An isotopy supported over the middle of the period lifts to a motion of space. -/
private lemma exists_lift {g : CircleTimesSphere → CircleTimesSphere}
    (hg : IsIsotopicToIdIn (𝓡 3) (shellProj '' {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π)}) g) :
    ∃ H : AmbientIsotopy, (∀ v, ¬ (3 < ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π)) → H.toFun 1 v = v) ∧
      ∀ v : E3, 3 < ‖v‖ → ‖v‖ < 2 * exp (2 * π) →
        (3 < ‖H.toFun 1 v‖ ∧ ‖H.toFun 1 v‖ < 2 * exp (2 * π)) ∧
          shellProj (H.toFun 1 v) = g (shellProj v) := by
  set U := {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π)}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hUp : U ⊆ periodShell := fun v hv => ⟨by linarith [hv.1], hv.2⟩
  have hld : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ shellProj v := fun v hv =>
    isLocalDiffeomorphAt_shellProj (periodShell_ne_zero (hUp hv))
  have hinj : InjOn shellProj U := shellProj_injOn.mono hUp
  obtain ⟨hWo, hinv⟩ := isOpen_image_and_contMDiffAt_invFunOn hU hld hinj
  have hleft : ∀ v ∈ U, invFunOn shellProj U (shellProj v) = v :=
    fun v hv => hinj.leftInvOn_invFunOn hv
  have hld' : ∀ x ∈ shellProj '' U,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn shellProj U) x := by
    rintro _ ⟨v, hv, rfl⟩
    refine IsLocalDiffeomorphAt.of_comp_right (hld v hv) ?_
    refine ((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph v).congr_of_eventuallyEq ?_
    exact eventually_of_mem (hU.mem_nhds hv) fun w hw => hleft w hw
  have : Nonempty CircleTimesSphere := ⟨shellProj 0⟩
  obtain ⟨D, hD, hDe⟩ := hg.exists_push (f := invFunOn shellProj U) hWo hld'
    fun a ⟨v, hv, hva⟩ b ⟨w, hw, hwb⟩ hab => by
      rw [← hva, ← hwb, hleft v hv, hleft w hw] at hab
      rw [← hva, ← hwb, hab]
  have himg : invFunOn shellProj U '' (shellProj '' U) = U := hinj.invFunOn_image subset_rfl
  rw [himg] at hD
  have hfix := fun v (hv : v ∉ U) => hD.apply_of_notMem hv
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, -⟩ := hD
  have hsm : ∀ F : ℝ → E3 → E3,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × E3 => F p.1 p.2) →
      ContDiff ℝ ∞ (uncurry F) := fun F hF => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF
    exact hF.contDiff
  refine ⟨⟨fun s => Φ s, fun s => (Φ s).symm, hsm _ hΦ, hsm _ hΦ',
    fun s => (Φ s).symm_apply_apply, fun s => (Φ s).apply_symm_apply, hΦ0⟩, hfix,
    fun v hv hv' => ?_⟩
  have hg' := hg.mapsTo (mem_image_of_mem shellProj (show v ∈ U from ⟨hv, hv'⟩))
  have e := hDe _ (mem_image_of_mem shellProj (show v ∈ U from ⟨hv, hv'⟩))
  rw [hleft v ⟨hv, hv'⟩] at e
  show (3 < ‖Φ 1 v‖ ∧ ‖Φ 1 v‖ < _) ∧ shellProj (Φ 1 v) = _
  rw [e]
  exact ⟨invFunOn_mem hg', invFunOn_eq hg'⟩

/-- The points of the south ray, up to the period, are those of a compact part of it. -/
private lemma shellProj_south_mem {v : E3} (hv : v ≠ 0) (h : ‖v‖ + v 2 = 0) :
    shellProj v ∈ shellProj ''
      (closedBall (0 : E3) (2 * exp (2 * π)) ∩ {w | 2 ≤ ‖w‖ ∧ ‖w‖ + w 2 = 0}) := by
  obtain ⟨w, ⟨hw, hw'⟩, e⟩ := surjective_shellProj (shellProj v)
  obtain ⟨k, rfl⟩ := (shellProj_eq_iff hv (norm_pos_iff.1 (by linarith))).1 e.symm
  refine ⟨_, ⟨mem_closedBall_zero_iff.2 hw'.le, hw, ?_⟩, e⟩
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, PiLp.smul_apply, smul_eq_mul, ← mul_add, h,
    mul_zero]

/-- **The period beside the circle.** Let an isotopy `m` of the product be supported over the
middle of the period, and let a compact set lie strictly between the radii `2c` and `2c exp (2π)`
for some `c` with `2 < 2c < 3`, with classes off the moved south ray and no point of radius
`2 exp (2π)` on the half meridian. Then a motion of space carries the set, and a neighbourhood,
beside the unit circle so that zero surgery followed by `m` gives back the classes. -/
theorem exists_ambientIsotopy_periodWindow {m : CircleTimesSphere → CircleTimesSphere}
    (hm : IsIsotopicToIdIn (𝓡 3)
      (shellProj '' {v : EuclideanSpace ℝ (Fin 3) | 3 < ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π)}) m)
    {c : ℝ} (hc : 1 < c) (hc' : 2 * c < 3) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) (hSr : ∀ v ∈ S, 2 * c < ‖v‖ ∧ ‖v‖ < 2 * c * exp (2 * π))
    (hsouth : ∀ v ∈ S, ∀ t : ℝ, shellProj v ≠ m (stereoProd 1 (t, 0)))
    (hmer : ∀ v ∈ S, ‖v‖ = 2 * exp (2 * π) → v 0 = 0 → v 1 < 0) :
    ∃ M : AmbientIsotopy, ∀ᶠ v in 𝓝ˢ S, (toSphereThree (M.toFun 1 v)).wCoord ≠ 0 ∧
      m (flatExterior (toSphereThree (M.toFun 1 v))) = shellProj v := by
  have hΛ : 7 < exp (2 * π) := by linarith [add_one_le_exp (2 * π), Real.pi_gt_three]
  -- a compact neighbourhood with the same properties
  set R := shellProj ''
    (closedBall (0 : E3) (2 * exp (2 * π)) ∩ {w | 2 ≤ ‖w‖ ∧ ‖w‖ + w 2 = 0})
  have hR : IsCompact R := by
    refine ((isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const continuous_norm)
      |>.inter (isClosed_eq (continuous_norm.add (by fun_prop)) continuous_const))).image_of_continuousOn ?_
    exact fun w hw => (isLocalDiffeomorphAt_shellProj
      (norm_pos_iff.1 (by linarith [show (2 : ℝ) ≤ ‖w‖ from hw.2.1]))).contMDiffAt.continuousAt.continuousWithinAt
  set bad := {w : E3 | ‖w‖ = 2 * exp (2 * π) ∧ w 0 = 0 ∧ 0 ≤ w 1}
  have hbad : IsClosed bad := (isClosed_eq continuous_norm continuous_const).inter
    ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))
  set V := {v : E3 | 2 * c < ‖v‖ ∧ ‖v‖ < 2 * c * exp (2 * π)}
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hVne : ∀ v ∈ V, v ≠ 0 := fun v hv => norm_pos_iff.1 (by linarith [hv.1])
  have hopen : IsOpen (V ∩ shellProj ⁻¹' (m '' R)ᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (fun v hv => (isLocalDiffeomorphAt_shellProj (hVne v hv)).contMDiffAt.continuousAt
        |>.continuousWithinAt) hVo (hR.image hm.contMDiff.continuous).isClosed.isOpen_compl
  obtain ⟨S', hS', hSS', hS'sub⟩ := exists_compact_between hS (hopen.sdiff hbad) fun v hv =>
    ⟨⟨hSr v hv, by
      rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
      obtain ⟨t, ht⟩ := exists_shellProj_south (norm_pos_iff.1 (by linarith [hw.2.1])) hw.2.2
      exact hsouth v hv t (by rw [← ht, e])⟩,
      fun ⟨h0, h1, h2⟩ => (hmer v hv h0 h1).not_ge h2⟩
  -- the lift of the inverse isotopy, then the shifted window
  obtain ⟨g, hg, hgm, hmg⟩ := hm.exists_inverse
  obtain ⟨H, hHfix, hH⟩ := exists_lift hg
  have hH' : ∀ v ∈ S', m (shellProj (H.toFun 1 v)) = shellProj v ∧
      2 * c < ‖H.toFun 1 v‖ ∧ ‖H.toFun 1 v‖ < 2 * c * exp (2 * π) ∧
      0 < ‖H.toFun 1 v‖ + H.toFun 1 v 2 ∧
      (H.toFun 1 v 0 = 0 → 0 ≤ H.toFun 1 v 1 → ‖H.toFun 1 v‖ ≠ 2 * exp (2 * π)) := by
    intro v hv
    obtain ⟨⟨⟨h2, h2'⟩, hnot⟩, hnb⟩ := hS'sub hv
    have key : m (shellProj (H.toFun 1 v)) = shellProj v ∧
        2 * c < ‖H.toFun 1 v‖ ∧ ‖H.toFun 1 v‖ < 2 * c * exp (2 * π) ∧
        (‖H.toFun 1 v‖ = 2 * exp (2 * π) → H.toFun 1 v = v) := by
      by_cases hmid : 3 < ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π)
      · obtain ⟨⟨h3, h3'⟩, e⟩ := hH v hmid.1 hmid.2
        exact ⟨by rw [e, hmg], by linarith, h3'.trans_le (by nlinarith),
          fun h0 => absurd h0 h3'.ne⟩
      · have hfix := hHfix v hmid
        rw [hfix]
        refine ⟨hm.apply_of_notMem ?_, h2, h2', fun _ => rfl⟩
        rcases not_and_or.1 hmid with h | h <;> rw [not_lt] at h
        · exact shellProj_notMem_middle (by linarith) h
        · have he := shellProj_exp_smul ((exp (2 * π))⁻¹ • v)
          rw [smul_smul, mul_inv_cancel₀ (exp_pos _).ne', one_smul] at he
          rw [he]
          refine shellProj_notMem_middle ?_ ?_ <;>
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (exp_pos _).le), inv_mul_eq_div]
          · rw [le_div_iff₀ (exp_pos _)]; linarith
          · rw [div_le_iff₀ (exp_pos _)]
            nlinarith [mul_lt_mul_of_pos_right hc' (exp_pos (2 * π))]
    obtain ⟨hme, hlo, hhi, hend⟩ := key
    refine ⟨hme, hlo, hhi, ?_, fun h0 h1 hn => hnb ?_⟩
    · have hge : 0 ≤ ‖H.toFun 1 v‖ + H.toFun 1 v 2 := by
        linarith [abs_le.1 (PiLp.norm_apply_le (H.toFun 1 v) 2)]
      refine hge.lt_of_ne fun h0 => hnot ?_
      exact ⟨_, shellProj_south_mem (norm_pos_iff.1 (by linarith)) h0.symm, hme⟩
    · rw [hend hn] at h0 h1 hn
      exact ⟨hn, h0, h1⟩
  have hrange : ∀ v ∈ S', ∃ x, c • boxShell x = H.toFun 1 v := fun v hv => by
    obtain ⟨-, hlo, hhi, hz, -⟩ := hH' v hv
    have hc0 : (0 : ℝ) < c := by linarith
    have hn : ‖c⁻¹ • H.toFun 1 v‖ = ‖H.toFun 1 v‖ / c := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le), inv_mul_eq_div]
    obtain ⟨x, hx⟩ := mem_range_boxShell.2 (show 2 < ‖c⁻¹ • H.toFun 1 v‖ ∧
        ‖c⁻¹ • H.toFun 1 v‖ < 2 * exp (2 * π) ∧
          0 < ‖c⁻¹ • H.toFun 1 v‖ + (c⁻¹ • H.toFun 1 v) 2 by
      rw [hn, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div, ← add_div]
      exact ⟨(lt_div_iff₀ hc0).2 hlo, (div_lt_iff₀ hc0).2 (by linarith), div_pos hz hc0⟩)
    exact ⟨x, by rw [hx, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]⟩
  set K := (fun x => c • boxShell x) ⁻¹' (H.toFun 1 '' S')
  have hK : IsCompact K := by
    refine (isPositiveEmbedding_smul_boxShell (by linarith : 0 < c)).1.isInducing.isCompact_preimage'
      (hS'.image (H.smooth_at 1).continuous) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hrange v hv
  obtain ⟨A, -, hA⟩ := exists_ambientIsotopy_shiftedWindow (by linarith : 0 < c) hK
    fun x ⟨v, hv, hx⟩ h0 h1 k hk => by
      obtain ⟨-, hlo, hhi, -, hne⟩ := hH' v hv
      simp only at hx
      rw [← hx] at hk
      have hk1 : k = 1 := by
        have e1 : (0 : ℝ) < k := by
          by_contra h
          have := exp_le_one_iff.2 (show (k : ℝ) * (2 * π) ≤ 0 by nlinarith [two_pi_pos])
          linarith
        have e2 : (k : ℝ) < 2 := by
          by_contra h
          have := exp_le_exp.2 (show 2 * π + 2 * π ≤ (k : ℝ) * (2 * π) by nlinarith [two_pi_pos])
          rw [exp_add] at this
          nlinarith
        norm_cast at e1 e2
        omega
      rw [hk1, Int.cast_one, one_mul] at hk
      have hd : (0 : ℝ) < 1 + Complex.normSq ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := by
        linarith [Complex.normSq_nonneg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)]
      refine hne ?_ ?_ hk
      · rw [hx]
        simp [boxShell, polarVec, sphereVec, windowPoint, h0]
      · rw [hx]
        simp [boxShell, polarVec, sphereVec, windowPoint]
        positivity
  refine ⟨H.trans A, eventually_of_mem
    (mem_nhdsSet_iff_forall.2 fun v hv => mem_interior_iff_mem_nhds.1 (hSS' hv)) fun v hv => ?_⟩
  obtain ⟨x, hx⟩ := hrange v hv
  obtain ⟨hw, he⟩ := hA x ⟨v, hv, hx.symm⟩
  rw [hx] at hw he
  show (toSphereThree (A.toFun 1 (H.toFun 1 v))).wCoord ≠ 0 ∧ _
  exact ⟨hw, (congrArg m he).trans (hH' v hv).1⟩

end Canon.CircleSurgery

end
