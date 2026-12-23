/-
Holomorphic automorphisms of surfaces covered by the upper half-plane.
-/
import Canon.Lemmas.Kleinian.FiniteArea.Escape
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.HalfPlaneCovering
import Canon.Lemmas.Teichmuller.Fuchsian

/-!
# Automorphisms of surfaces covered by the half-plane

A holomorphic automorphism of a Riemann surface covered by the upper half-plane lifts to a Möbius
map.  If two loops do not commute, a Möbius map that commutes with all deck transformations is the
identity, so an automorphism that is homotopic to the identity is the identity, and only finitely
many automorphisms do not move a given compact set off itself.

## Main results

* `StatementNotions.OpenModuli.eq_one_or_neg_one_of_commute`: the commuting Möbius maps.
* `StatementNotions.OpenModuli.eq_refl_of_homotopic`: automorphisms homotopic to the identity.
* `StatementNotions.OpenModuli.finite_automorphisms`: finitely many automorphisms.
-/

open Set Metric Topology Function Filter Complex
open scoped Manifold ContDiff UpperHalfPlane MatrixGroups

noncomputable section

namespace StatementNotions.OpenModuli

/-- A Möbius map with two fixed points is the identity. -/
theorem eq_one_or_neg_one_of_fix {g : SL(2, ℝ)} {z w : ℍ} (hz : g • z = z) (hw : g • w = w)
    (h : z ≠ w) : g = 1 ∨ g = -1 := by
  have key : ∀ u : ℍ, g • u = u → (g 0 0 : ℂ) * u + g 0 1 = u * (g 1 0 * u + g 1 1) :=
    fun u hu => by
      have := congrArg UpperHalfPlane.coe hu
      rwa [Teichmuller.sl2_smul_coe, div_eq_iff (Teichmuller.sl2_denom_ne_zero g u)] at this
  have h1 : ((z : ℂ) - w) * (g 1 0 * (z + w) + g 1 1 - g 0 0) = 0 := by
    linear_combination key w hw - key z hz
  have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun e => h (UpperHalfPlane.ext e))
  have hc : g 1 0 = 0 := by
    have h3 := congrArg Complex.im h2
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero,
      zero_im, mul_eq_zero] at h3
    exact h3.resolve_right (add_pos z.im_pos w.im_pos).ne'
  have hd : g 1 1 = g 0 0 := by
    rw [hc, ofReal_zero, zero_mul, zero_add, sub_eq_zero] at h2
    exact ofReal_injective h2
  have hb : g 0 1 = 0 := by
    have h3 := key z hz
    rw [hc, hd, ofReal_zero] at h3
    exact ofReal_injective (by rw [ofReal_zero]; linear_combination h3)
  have h5 : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by
    have := Teichmuller.sl2_det g
    rw [hc, hd] at this
    linear_combination this
  rcases mul_eq_zero.1 h5 with h5 | h5
  · have ha := sub_eq_zero.1 h5
    exact .inl (Kleinian.FiniteArea.sl_ext (by simp [ha]) (by simp [hb]) (by simp [hc])
      (by simp [hd, ha]))
  · have ha := eq_neg_of_add_eq_zero_left h5
    exact .inr (Kleinian.FiniteArea.sl_ext (by simp [ha]) (by simp [hb]) (by simp [hc])
      (by simp [hd, ha]))

/-- A Möbius map that commutes with two others which have no fixed points and do not commute is
the identity. -/
theorem eq_one_or_neg_one_of_commute {A B C : SL(2, ℝ)} (hB : ∀ z : ℍ, B • z ≠ z)
    (hAB : ∀ z : ℍ, A • B • z = B • A • z) (hAC : ∀ z : ℍ, A • C • z = C • A • z) {z₀ : ℍ}
    (hBC : B • C • z₀ ≠ C • B • z₀) : A = 1 ∨ A = -1 := by
  by_cases hA : ∃ z : ℍ, A • z = z
  · obtain ⟨z, hz⟩ := hA
    exact eq_one_or_neg_one_of_fix hz (show A • B • z = B • z by rw [hAB, hz]) (hB z).symm
  · push Not at hA
    have hsq : ∀ D : SL(2, ℝ), (∀ z : ℍ, A • D • z = D • A • z) → Commute (A ^ 2) D :=
      fun D hD => by
        have h1 : (D * A)⁻¹ * (A * D) = 1 ∨ (D * A)⁻¹ * (A * D) = -1 :=
          Teichmuller.sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I
            (.of_forall fun u => by rw [mul_smul, mul_smul, hD, ← mul_smul D, inv_smul_smul])
        rw [inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_one] at h1
        rcases h1 with h1 | h1
        · exact (show Commute A D from h1).pow_left 2
        · have h2 : A * D = -(D * A) := by rw [h1, mul_neg, mul_one]
          show A ^ 2 * D = D * A ^ 2
          rw [pow_two, mul_assoc, h2, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]
    have h2 : ¬ (A ^ 2 = 1 ∨ A ^ 2 = -1) := fun h => by
      rcases Teichmuller.exists_fix_of_pow A 2 two_ne_zero h with h | h | ⟨z, hz⟩
      · exact hA UpperHalfPlane.I (by rw [h, one_smul])
      · exact hA UpperHalfPlane.I (by rw [h, Teichmuller.neg_one_smul_eq])
      · exact hA z hz
    rw [not_or] at h2
    exact absurd (by rw [← mul_smul, ← mul_smul,
      (Kleinian.FiniteArea.commute_of_commute h2.1 h2.2 (hsq B hAB) (hsq C hAC)).eq]) hBC

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {q : ℍ → X}

/-- A lift of a holomorphic homeomorphism is a Möbius map. -/
theorem exists_smul_eq_of_lift (hq : IsCoveringMap q) (hqd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (G : ℍ ≃ₜ ℍ) {f : X → X} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hG : ∀ z, q (G z) = f (q z)) :
    ∃ g : SL(2, ℝ), ∀ z, G z = g • z := by
  have : RiemannSurface ℍ := {}
  have hGd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := mdifferentiable_of_comp hq.isLocalHomeomorph hqd
    G.continuous (by rw [show q ∘ G = f ∘ q from funext hG]; exact hf.comp hqd)
  have hGd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G.symm := mdifferentiable_of_comp G.isLocalHomeomorph hGd
    G.symm.continuous (by rw [G.self_comp_symm]; exact mdifferentiable_id)
  exact Kleinian.Uniformisation.exists_smul_eq_of_differentiableOn G.toEquiv
    (UpperHalfPlane.mdifferentiable_iff.1 (UpperHalfPlane.mdifferentiable_coe.comp hGd))
    (UpperHalfPlane.mdifferentiable_iff.1 (UpperHalfPlane.mdifferentiable_coe.comp hGd'))

/-- A lift of a holomorphic homeomorphism that commutes with two deck transformations which do not
commute is the identity. -/
theorem eq_refl_of_commute (hq : IsCoveringMap q) (hqd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    {G S T : ℍ ≃ₜ ℍ} {f : X → X} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hG : ∀ z, q (G z) = f (q z)) (hS : ∀ z, q (S z) = q z) (hT : ∀ z, q (T z) = q z)
    (hS0 : ∀ z, S z ≠ z) (hGS : ∀ z, G (S z) = S (G z)) (hGT : ∀ z, G (T z) = T (G z))
    {z₀ : ℍ} (hST : S (T z₀) ≠ T (S z₀)) (z : ℍ) : G z = z := by
  obtain ⟨A, hA⟩ := exists_smul_eq_of_lift hq hqd G hf hG
  obtain ⟨B, hB⟩ := exists_smul_eq_of_lift hq hqd S mdifferentiable_id hS
  obtain ⟨C, hC⟩ := exists_smul_eq_of_lift hq hqd T mdifferentiable_id hT
  simp only [hA, hB, hC] at hS0 hGS hGT hST ⊢
  rcases eq_one_or_neg_one_of_commute hS0 hGS hGT hST with rfl | rfl
  · exact one_smul _ z
  · exact Teichmuller.neg_one_smul_eq z

/-- **An automorphism homotopic to the identity is the identity**, on a Riemann surface covered by
the upper half-plane with two loops that do not commute. -/
theorem eq_refl_of_homotopic [PathConnectedSpace X] (hq : IsCoveringMap q)
    (hqd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) {x₀ : X} {α β : FundamentalGroup X x₀}
    (h : α * β ≠ β * α) (f : X ≃ₜ X) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hF : (ContinuousMap.id X).Homotopic (f : C(X, X))) (x : X) : f x = x := by
  obtain ⟨F⟩ := hF
  have hqs : Surjective q := hq.surjective_of_pathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hqs x₀
  obtain ⟨δ, hδi, hδq, hδfree, -⟩ := hq.exists_deckAction (⟨e₀, he₀⟩ : q ⁻¹' {x₀})
  have hqc := hq.continuous
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  -- the lift of the homotopy
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    (⟨fun p : unitInterval × ℍ => F (p.1, q p.2), by fun_prop⟩ : C(unitInterval × ℍ, X)) (0, e₀) e₀
    (F.apply_zero _).symm
  have hΦq : ∀ t z, q (Φ (t, z)) = F (t, q z) := fun t z => congrFun hΦ (t, z)
  have hΦid : ∀ z, Φ (0, z) = z := congrFun (hq.eq_of_comp_eq (by fun_prop) continuous_id
    (funext fun z => (hΦq 0 z).trans (F.apply_zero _)) e₀ hΦ0)
  have hΦδ : ∀ γ p, Φ (p.1, δ γ p.2) = δ γ (Φ p) := fun γ => congrFun
    (hq.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun p => by
      simp only [comp_apply, hδq, hΦq]) (0, e₀) (by rw [hΦid, hΦid]))
  -- its end is a homeomorphism
  obtain ⟨G, hGe, hGq⟩ := hq.exists_lift_over hq f (e := e₀) (e' := Φ (1, e₀))
    ((hΦq _ _).trans (F.apply_one _))
  have hGΦ : ∀ z, G z = Φ (1, z) := congrFun (hq.eq_of_comp_eq G.continuous (by fun_prop)
    (funext fun z => (hGq z).trans ((hΦq _ _).trans (F.apply_one _)).symm) e₀ hGe)
  have hGδ : ∀ γ z, G (δ γ z) = δ γ (G z) := fun γ z => by
    rw [hGΦ, hGΦ, ← hΦδ γ (1, z)]
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, δ α (δ β z₀) ≠ δ β (δ α z₀) := by
    by_contra! h'
    exact h (hδi (by rw [map_mul, map_mul]; exact Homeomorph.ext h'))
  obtain ⟨z, rfl⟩ := hqs x
  rw [← hGq, eq_refl_of_commute hq hqd hf hGq (hδq α) (hδq β) (fun z hz => h (by
    rw [hδfree α z hz, one_mul, mul_one])) (hGδ α) (hGδ β) hz₀]

/-- **Finitely many automorphisms** of a Riemann surface covered by the upper half-plane with two
loops that do not commute do not move a given compact set off itself. -/
theorem finite_automorphisms [PathConnectedSpace X] (hq : IsCoveringMap q)
    (hqd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) {x₀ : X} {α β : FundamentalGroup X x₀}
    (h : α * β ≠ β * α) {K : Set X} (hK : IsCompact K) :
    {f : X ≃ₜ X | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ ∃ x ∈ K, f x ∈ K}.Finite := by
  have hqs : Surjective q := hq.surjective_of_pathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hqs x₀
  obtain ⟨δ, hδi, hδq, hδfree, -⟩ := hq.exists_deckAction (⟨e₀, he₀⟩ : q ⁻¹' {x₀})
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, δ α (δ β z₀) ≠ δ β (δ α z₀) := by
    by_contra! h'
    exact h (hδi (by rw [map_mul, map_mul]; exact Homeomorph.ext h'))
  -- a ball that covers the compact set
  obtain ⟨R, hR⟩ : ∃ R : ℝ, K ⊆ q '' ball e₀ R :=
    hK.elim_directed_cover (fun R => q '' ball e₀ R) (fun R => hq.isOpenMap _ isOpen_ball)
      (fun x _ => by
        obtain ⟨z, rfl⟩ := hqs x
        exact mem_iUnion.2 ⟨dist z e₀ + 1, z, mem_ball.2 (lt_add_one _), rfl⟩)
      (directed_of_isDirected_le fun a b hab => image_mono (ball_subset_ball hab))
  -- lifts that do not move the ball off itself
  have hlift : ∀ f : X ≃ₜ X, (∃ x ∈ K, f x ∈ K) → ∃ G : ℍ ≃ₜ ℍ, (∀ z, q (G z) = f (q z)) ∧
      ∃ z ∈ ball e₀ R, G z ∈ ball e₀ R := fun f ⟨x, hx, hfx⟩ => by
    obtain ⟨z, hz, rfl⟩ := hR hx
    obtain ⟨w, hw, hwf⟩ := hR hfx
    obtain ⟨G, hG, hGq⟩ := hq.exists_lift_over hq f hwf
    exact ⟨G, hGq, z, hz, hG ▸ hw⟩
  choose! G hGq z hz hGz using hlift
  have hiso : ∀ (H : ℍ ≃ₜ ℍ) (f : X → X), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f →
      (∀ z, q (H z) = f (q z)) → ∀ a b, dist (H a) (H b) = dist a b := fun H f hf hH a b => by
    obtain ⟨g, hg⟩ := exists_smul_eq_of_lift hq hqd H hf hH
    rw [hg, hg, dist_smul]
  -- the conjugates of the deck transformations
  let v : FundamentalGroup X x₀ → (X ≃ₜ X) → ℍ := fun γ f => G f (δ γ ((G f).symm e₀))
  have hfin : ∀ C : ℝ, (closedBall e₀ C ∩ q ⁻¹' {x₀}).Finite := fun C =>
    ((isCompact_closedBall e₀ C).inter_right (isClosed_singleton.preimage hq.continuous)).finite
      (IsDiscrete.mono ⟨(hq x₀).discreteTopology_fiber⟩ inter_subset_right)
  have hv : ∀ f ∈ {f : X ≃ₜ X | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ ∃ x ∈ K, f x ∈ K}, ∀ γ,
      v γ f ∈ closedBall e₀ (4 * R + dist (δ γ e₀) e₀) ∩ q ⁻¹' {x₀} := fun f ⟨hf, hfK⟩ γ => by
    set u := (G f).symm e₀
    have hu : G f u = e₀ := (G f).apply_symm_apply e₀
    refine ⟨?_, ?_⟩
    · have h1 : dist u (z f) = dist e₀ (G f (z f)) := by
        rw [← hiso (G f) f hf (hGq f hfK), hu]
      have h2 : dist (v γ f) e₀ = dist (δ γ u) u := by
        rw [← hiso (G f) f hf (hGq f hfK) (δ γ u), hu]
      have h3 := hiso (δ γ) id mdifferentiable_id (hδq γ) u e₀
      have h4 := mem_ball.1 (hz f hfK)
      have h5 := mem_ball'.1 (hGz f hfK)
      rw [mem_closedBall, h2]
      linarith [dist_triangle4 (δ γ u) (δ γ e₀) e₀ u, dist_triangle u (z f) e₀, dist_comm e₀ u]
    · rw [mem_preimage, mem_singleton_iff, hGq f hfK, hδq, ← hGq f hfK, hu, he₀]
  refine Finite.of_injOn (f := fun f => (v α f, v β f)) (t :=
    (closedBall e₀ (4 * R + dist (δ α e₀) e₀) ∩ q ⁻¹' {x₀}) ×ˢ
      (closedBall e₀ (4 * R + dist (δ β e₀) e₀) ∩ q ⁻¹' {x₀}))
    (fun f hf => ⟨hv f hf α, hv f hf β⟩) (fun f ⟨hf, hfK⟩ f' ⟨hf', hfK'⟩ hff' => ?_)
    ((hfin _).prod (hfin _))
  -- two automorphisms with the same conjugates agree
  have hinv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f'.symm := mdifferentiable_of_comp f'.isLocalHomeomorph hf'
    f'.symm.continuous (by rw [f'.self_comp_symm]; exact mdifferentiable_id)
  have hGq' : ∀ a, q ((G f').symm a) = f'.symm (q a) := fun a =>
    f'.injective (by rw [← hGq f' hfK', Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  have hconj : ∀ γ, v γ f = v γ f' → ∀ a, (G f).trans (G f').symm (δ γ a) =
      δ γ ((G f).trans (G f').symm a) := fun γ hγ a => by
    have h1 := congrFun (hq.eq_of_comp_eq (g₁ := fun b => G f (δ γ ((G f).symm b)))
      (g₂ := fun b => G f' (δ γ ((G f').symm b))) (by fun_prop) (by fun_prop)
      (funext fun b => by
        simp only [comp_apply, hGq f hfK, hGq f' hfK', hδq]
        rw [← hGq f hfK, ← hGq f' hfK', Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
      e₀ hγ) (G f a)
    simp only [Homeomorph.symm_apply_apply] at h1
    simp only [Homeomorph.trans_apply, h1, Homeomorph.symm_apply_apply]
  have hGG' := eq_refl_of_commute hq hqd (G := (G f).trans (G f').symm) (f := f'.symm ∘ f)
    (hinv.comp hf) (fun a => by rw [Homeomorph.trans_apply, hGq', hGq f hfK, comp_apply])
    (hδq α) (hδq β) (fun a ha => h (by rw [hδfree α a ha, one_mul, mul_one]))
    (hconj α (congrArg Prod.fst hff')) (hconj β (congrArg Prod.snd hff')) hz₀
  refine Homeomorph.ext fun x => ?_
  obtain ⟨a, rfl⟩ := hqs x
  have h1 := congrArg (G f') (hGG' a)
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] at h1
  rw [← hGq f hfK, h1, hGq f' hfK']

end StatementNotions.OpenModuli

end
