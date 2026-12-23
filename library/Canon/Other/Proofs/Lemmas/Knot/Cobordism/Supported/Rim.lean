import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs

/-!
# Agreement at the rim

Links with the same points over a closed disc that run the same way over the open one also do so
at its rim, when the rim is crossed transversally.

## Main results

* `Link.AgreesOn.roundDisc_of_isRimList`;
* `LinkCobordism.AgreesOver.agreesOn`: the links of cobordisms that agree over the disc agree
  over it, the rim included.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- Links with the same points over the closed disc that run the same way over the open one run
the same way at the rim, if one of them is transverse there. -/
theorem Link.AgreesOn.roundDisc_of_isRimList {L M : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ}
    {e : Fin k → PictureEnd} (h : L.AgreesOn M (openRoundDisc c r))
    (hmem : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∈ roundDisc c r →
      (x ∈ M.image ↔ x ∈ L.image))
    (he : L.IsRimList c r e) : L.AgreesOn M (roundDisc c r) := by
  refine ⟨hmem, fun i s hs j t hjt => ?_⟩
  by_cases hso : L.shadow i s ∈ openRoundDisc c r
  · exact h.exists_pos_smul i s hso j t hjt
  -- the curve enters the open disc at parameters arbitrarily near `s`
  let g : ℝ → ℝ := fun u =>
    ((L.shadow i u).1 - c.1) ^ 2 + ((L.shadow i u).2 - c.2) ^ 2
  have hr : g s = r ^ 2 := le_antisymm hs (not_lt.1 hso)
  have hspeed : L.radialSpeed c i s ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := he.2.1 i s hr
    obtain ⟨i', s', heq, hne, -⟩ := he.1 j₀
    rw [hj₀] at heq
    have hd : deriv (L.curve i') s' = deriv (L.curve i) s := by
      rw [← L.velocityAt_curve, ← L.velocityAt_curve, heq]
    have hsh : L.shadow i' s' = L.shadow i s := congrArg (fun x => (x 0, x 1)) heq
    rwa [show L.radialSpeed c i s = L.radialSpeed c i' s' by
      simp only [Link.radialSpeed, L.deriv_shadow, hd, hsh]]
  have hg : HasDerivAt g (2 * L.radialSpeed c i s) s := by
    have hd := ((L.contDiff_shadow i).differentiable (by simp) s).hasDerivAt
    have h₁ : HasDerivAt (fun u => (L.shadow i u).1) (deriv (L.shadow i) s).1 s := hd.fst
    have h₂ : HasDerivAt (fun u => (L.shadow i u).2) (deriv (L.shadow i) s).2 s := hd.snd
    refine (((h₁.sub_const c.1).fun_pow 2).add ((h₂.sub_const c.2).fun_pow 2)).congr_deriv ?_
    simp only [Link.radialSpeed]
    push_cast
    ring
  set I : Set ℝ := L.shadow i ⁻¹' openRoundDisc c r with hIdef
  have hne : (𝓝[I] s).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    by_contra hs'
    rw [mem_closure_iff_frequently, not_frequently] at hs'
    have hmin : IsLocalMin g s := hs'.mono fun u hu => hr.trans_le (not_lt.1 hu)
    exact hspeed (by linarith [hmin.hasDerivAt_eq_zero hg])
  -- so the velocities there, unit length apart, agree in the limit
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := L.curve i
  have hsub : ∀ u ∈ insert s I, γ u ∈ L.image ∧ γ u ∈ M.image := by
    intro u hu
    refine ⟨L.mem_image_curve i u, (hmem (γ u) ?_).2 (L.mem_image_curve i u)⟩
    rcases hu with rfl | hu
    exacts [hs, le_of_lt (α := ℝ) hu]
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    inner ℝ (L.velocityAt x) (M.velocityAt x) - ‖L.velocityAt x‖ * ‖M.velocityAt x‖
  have hF : ContinuousWithinAt (F ∘ γ) (insert s I) s := by
    have hL := (L.continuousOn_velocityAt.comp (L.smooth i).continuous.continuousOn
      fun u hu => (hsub u hu).1) s (mem_insert s I)
    have hM := (M.continuousOn_velocityAt.comp (L.smooth i).continuous.continuousOn
      fun u hu => (hsub u hu).2) s (mem_insert s I)
    exact (hL.inner hM).sub (hL.norm.mul hM.norm)
  have hzero : ∀ u ∈ I, F (γ u) = 0 := fun u hu => by
    obtain ⟨j', t', hju⟩ := M.exists_eq_curve (hsub u (mem_insert_of_mem _ hu)).2
    obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i u hu j' t' hju
    have hv : L.velocityAt (γ u) = a • M.velocityAt (γ u) := by
      rw [L.velocityAt_curve, hd, ← hju, M.velocityAt_curve]
    simp only [F, hv, norm_smul, Real.norm_eq_abs, abs_of_pos ha, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have h0 : F (γ s) = 0 := tendsto_nhds_unique
    (hF.mono (subset_insert s I)).tendsto
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu => (hzero u hu).symm))
  have heq : ‖M.velocityAt (γ s)‖ • L.velocityAt (γ s) =
      ‖L.velocityAt (γ s)‖ • M.velocityAt (γ s) :=
    inner_eq_norm_mul_iff_real.1 (sub_eq_zero.1 h0)
  have hL : L.velocityAt (γ s) = deriv (L.curve i) s := L.velocityAt_curve i s
  have hM : M.velocityAt (γ s) = deriv (M.curve j) t := by
    rw [show γ s = M.curve j t from hjt.symm, M.velocityAt_curve]
  rw [hL, hM] at heq
  refine ⟨‖deriv (L.curve i) s‖ / ‖deriv (M.curve j) t‖,
    div_pos (norm_pos_iff.2 (L.deriv_ne_zero i s)) (norm_pos_iff.2 (M.deriv_ne_zero j t)), ?_⟩
  rw [div_eq_inv_mul, ← smul_smul, ← heq, inv_smul_smul₀ (norm_ne_zero_iff.2 (M.deriv_ne_zero j t))]

namespace LinkCobordism

/-- The links of supported cobordisms that agree over a disc agree over the closed disc, when the
first link of the second crosses the rim transversally. -/
theorem AgreesOver.agreesOn {L₀ L₁ M₀ M₁ : Link} {S : LinkCobordism L₀ L₁}
    {T : LinkCobordism M₀ M₁} {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {e : Fin k → PictureEnd}
    (h : S.AgreesOver T c r) (hT : T.IsSupportedOver c r) (he : M₀.IsRimList c r e) :
    M₀.AgreesOn L₀ (roundDisc c r) ∧ M₁.AgreesOn L₁ (roundDisc c r) := by
  have hslice : ∀ {t : ℝ} {L M : Link}, S.IsSliceAt t L → T.IsSliceAt t M →
      ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∈ roundDisc c r → (x ∈ L.image ↔ x ∈ M.image) :=
    fun hL hM x hx => (Set.ext_iff.1 hL.1 x).symm.trans
      ((h.mem_iff (x, _) hx).trans (Set.ext_iff.1 hM.1 x))
  obtain ⟨a, ⟨ha, har⟩, hM⟩ := hT.agreesOn
  refine ⟨(h.agreesOn_slice S.slice_zero T.slice_zero).symm.roundDisc_of_isRimList
      (hslice S.slice_zero T.slice_zero) he,
    (h.agreesOn_slice S.slice_one T.slice_one).symm.roundDisc_of_isRimList
      (hslice S.slice_one T.slice_one) (hM.isRimList he ?_)⟩
  exact fun x hx hmem => hx.2 (openRoundDisc_mono c ha.le har.le hmem)

end LinkCobordism

end Canon

end
