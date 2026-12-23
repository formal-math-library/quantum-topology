import Canon.Other.Proofs.Lemmas.Knot.Tube.CoreStraightening
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OrientedTubeRestrict
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermTwist

/-!
# Seifert-framed smooth tubes about one knot are unique near the core

In the three-sphere two Seifert-framed tubes about one knot agree near the core after an
orientation-preserving diffeomorphism of the sphere that keeps the knot, up to reversing both
factors: the twist between them vanishes, as it is the degree of the transition on a small torus.

## Main results

* `Canon.IsSeifertFramedTube.exists_diffeomorph_germ`
-/

noncomputable section

open Topology Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Two Seifert-framed tubes about one knot in the sphere agree near the core after a
diffeomorphism of the sphere that keeps the knot, up to reversing both factors. -/
theorem IsSeifertFramedTube.exists_diffeomorph_germ {K : Set SphereThree}
    {τ τ' : Circle × ℂ → SphereThree}
    (hτ : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K τ)
    (hτ' : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K τ') :
    ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
      (R : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)) (δ : ℝ),
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Φ ∧
      Φ '' K = K ∧ (R = Diffeomorph.refl _ _ _ ∨ R = tubeReversal) ∧ 0 < δ ∧
      ∀ q : Circle × ℂ, ‖q.2‖ < δ → Φ (τ q) = τ' (R q) := by
  have hsave := hτ
  have hsave' := hτ'
  obtain ⟨hτo, -⟩ := hτ
  obtain ⟨hτo', -⟩ := hτ'
  obtain ⟨R, b, D, hR, hRτ, ⟨c, hc⟩, δ, hδ, hD⟩ := hτo.exists_germ_twist hτo'
  have hRR : ∀ q, R (R q) = q := by
    rcases hR with rfl | rfl
    · exact fun _ => rfl
    · exact fun q => by simp [tubeReversal_apply]
  have hRn : ∀ q, ‖(R q).2‖ = ‖q.2‖ := by
    rcases hR with rfl | rfl
    · exact fun _ => rfl
    · exact fun q => by simp [tubeReversal_apply]
  have hTn : ∀ (k : ℤ) q, ‖(discTwist k q).2‖ = ‖q.2‖ := fun k q => by
    simp [discTwist_apply, Circle.norm_coe]
  let P : Circle × ℂ → Circle × ℂ := fun q => discTwist (-b) (R q)
  have hPn : ∀ q, ‖(P q).2‖ = ‖q.2‖ := fun q => by simp only [P, hTn, hRn]
  have hP : ∀ q, ‖q.2‖ < δ → τ (D (P q)) = τ' q := fun q hq => by
    rw [hD _ (by rwa [hPn])]
    congr 1
    rw [show discTwist b (P q) = R q from (discTwist b).apply_symm_apply (R q), hRR]
  -- the diffeomorphism keeps the core
  have hcore : ∀ q, (D q).2 = 0 ↔ q.2 = 0 := by
    have h0 : ∀ z, (D (z, 0)).2 = 0 := fun z => by
      have h : τ (D (z, 0)) ∈ K := by
        rw [hD _ (by simpa using hδ), ← hRτ.range_core]
        exact ⟨z, congrArg (τ' ∘ R) (by simp [discTwist_apply])⟩
      rw [← hτo.range_core] at h
      obtain ⟨w, hw⟩ := h
      exact (congrArg Prod.snd (hτo.isOpenEmbedding.injective hw)).symm
    intro q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have h : τ (D q) ∈ range fun z : Circle => τ' (R (z, 0)) := by
        refine hRτ.range_core ▸ hτo.range_core ▸ ⟨(D q).1, ?_⟩
        exact congrArg τ (Prod.ext rfl hq.symm)
      obtain ⟨z, hz⟩ := h
      have e : D ((discTwist b).symm (z, 0)) = D q := hτo.isOpenEmbedding.injective <| by
        refine Eq.trans ?_ hz
        rw [show (discTwist b).symm (z, (0 : ℂ)) = (z, 0) by
          show (z, ((z ^ (-b) : Circle) : ℂ) * 0) = (z, 0)
          rw [mul_zero], hD _ (by simpa using hδ)]
        simp [discTwist_apply]
      rw [← D.injective e]
      show ((z ^ (-b) : Circle) : ℂ) * 0 = 0
      rw [mul_zero]
    · rw [show q = (q.1, 0) from Prod.ext rfl hq]
      exact h0 q.1
  let G : C(Circle × ℂ, Circle × ℂ) := ⟨fun q => D (P q),
    D.continuous.comp ((discTwist (-b)).continuous.comp R.continuous)⟩
  have hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0 := fun z w => by
    show (D (P (z, w))).2 = 0 ↔ _
    rw [hcore, ← norm_eq_zero, hPn, norm_eq_zero]
  obtain ⟨δ₁, hδ₁, hsmall⟩ := SolidTorus.exists_fibre_subset
    (U := {q : Circle × ℂ | ‖(G q).2‖ < 1})
    (isOpen_lt (continuous_snd.comp G.continuous).norm continuous_const)
    fun z => by simp [(hG z 0).2 rfl]
  set ε := min (δ / 2) (min δ₁ 1)
  have hε : 0 < ε := by positivity
  obtain ⟨a, ha, -, hhom⟩ := transition_degrees (τ := fun p : SolidTorus => τ (p.1, p.2))
    (τ' := fun p : SolidTorus => τ' (p.1, p.2)) ⟨τ, hτo.isOpenEmbedding, fun _ => rfl⟩
    ⟨τ', hτo'.isOpenEmbedding, fun _ => rfl⟩ hτo.isOrientationPreservingTube_restrict
    hτo'.isOrientationPreservingTube_restrict hsave.isSeifertFramed_restrict.1
    hsave'.isSeifertFramed_restrict.1
    (hsave'.isSeifertFramed_restrict.2.trans hsave.isSeifertFramed_restrict.2.symm)
    (f := τ) (f' := τ') (fun _ => rfl) (fun _ => rfl) hε (le_trans (min_le_right _ _) (min_le_right _ _))
    (G := G) (fun z w hw => hP _ (by
      exact lt_of_le_of_lt (hw.trans (min_le_left _ _)) (half_lt_self hδ)))
    (fun z w hw => (hsmall z w (hw.trans ((min_le_right _ _).trans (min_le_left _ _)))).le) hG
  -- far out the transition is a twist, so its degree is the twist
  set C := max c 0 + 1
  have hC : 0 < C := by positivity
  let r : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * ε + (s : ℝ) * C
  have hr : ∀ s, r s ≠ 0 := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    rcases h1.eq_or_lt with h | h
    · simp [r, h, hC.ne']
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hε) (mul_nonneg h0 hC.le))
  let H : unitInterval × Torus → Circle := fun x =>
    Manifold.CollaredDisc.direction (G (x.2.1, r x.1 • (x.2.2 : ℂ))).2
  have hH : Continuous H :=
    Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.comp_continuous
      (continuous_snd.comp (G.continuous.comp (by fun_prop)))
      fun x => by simp [hG, hr, Circle.coe_ne_zero]
  have hend : (ContinuousMap.snd.comp (transitionTorusMap G hε.ne' hG)).Homotopic
      (ContinuousMap.snd.comp (transitionTorusMap G hC.ne' hG)) :=
    ⟨⟨⟨H, hH⟩, fun p => by simp [H, r, transitionTorusMap],
      fun p => by simp [H, r, transitionTorusMap]⟩⟩
  obtain ⟨m, k, hmk, hfar⟩ : ∃ m k : ℤ, (m = -b ∨ m = b) ∧
      ContinuousMap.snd.comp (transitionTorusMap G hC.ne' hG) = torusCharacter m k := by
    have hbig : ∀ p : Torus, G (p.1, C • (p.2 : ℂ)) = P (p.1, C • (p.2 : ℂ)) := fun p => by
      refine hc _ ?_
      rw [hPn, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hC.le]
      linarith [le_max_left c 0]
    have hdirC : ∀ u : Circle, Manifold.CollaredDisc.direction (C • (u : ℂ)) = u := fun u => by
      refine Circle.ext ?_
      rw [Manifold.CollaredDisc.coe_direction (smul_ne_zero hC.ne' (Circle.coe_ne_zero u)),
        norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hC.le, inv_smul_smul₀ hC.ne']
    rcases hR with hR | hR
    · refine ⟨-b, 1, Or.inl rfl, ContinuousMap.ext fun p => ?_⟩
      show Manifold.CollaredDisc.direction (G (p.1, C • (p.2 : ℂ))).2 = p.1 ^ (-b) * p.2 ^ (1 : ℤ)
      rw [hbig, zpow_one, show P (p.1, C • (p.2 : ℂ)) = (p.1, C • ((p.1 ^ (-b) * p.2 : Circle) : ℂ))
        by simp [P, hR, discTwist_apply, Circle.coe_mul]; ring, hdirC]
    · refine ⟨b, -1, Or.inr rfl, ContinuousMap.ext fun p => ?_⟩
      show Manifold.CollaredDisc.direction (G (p.1, C • (p.2 : ℂ))).2 = p.1 ^ b * p.2 ^ (-1 : ℤ)
      rw [hbig, zpow_neg_one, show P (p.1, C • (p.2 : ℂ)) =
        (p.1⁻¹, C • ((p.1 ^ b * p.2⁻¹ : Circle) : ℂ)) by
        simp [P, hR, tubeReversal_apply, discTwist_apply, Circle.coe_mul, inv_zpow']
        rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; ring, hdirC]
  have hchar : (torusCharacter m k).Homotopic (torusCharacter 0 a) := by
    rw [← hfar]
    exact hend.symm.trans ((ContinuousMap.Homotopic.refl _).comp hhom)
  have hb : b = 0 := by
    have := (torusCharacter_inj hchar).1
    rcases hmk with rfl | rfl <;> simpa using this
  subst hb
  have hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) fun _ : Unit => τ :=
    ⟨fun _ => by
      have h := hτo
      rwa [← hτo.range_core] at h,
      fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  obtain ⟨Φ, hΦ, hΦτ⟩ := hl.exists_diffeomorph (fun _ => D) fun _ => ⟨c, hc⟩
  refine ⟨Φ, R, δ, hΦ, ?_, hR, hδ, fun q hq => ?_⟩
  · rw [← hτo.range_core, ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨(D (z, 0)).1, ?_⟩
      show τ ((D (z, 0)).1, 0) = Φ (τ (z, 0))
      rw [hΦτ ()]
      exact congrArg τ (Prod.ext rfl ((hcore (z, 0)).2 rfl).symm)
    · rintro _ ⟨z, rfl⟩
      have h : (D.symm (z, 0)).2 = 0 := (hcore _).1 (by rw [D.apply_symm_apply])
      refine ⟨(D.symm (z, 0)).1, ?_⟩
      show Φ (τ ((D.symm (z, 0)).1, 0)) = τ (z, 0)
      rw [hΦτ (), show ((D.symm (z, 0)).1, (0 : ℂ)) = D.symm (z, 0) from Prod.ext rfl h.symm,
        D.apply_symm_apply]
  · rw [hΦτ (), hD q hq]
    simp [discTwist_apply]

end Canon

end
