/-
Cone metrics of small angle along a hyperbolic knot.
-/
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeFamily
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeStructure
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.LinearTube

/-!
# Cone metrics of small angle

Let the complement of the core of a tube in a compact space have a complete hyperbolic structure of
finite volume.  Then the space has cone metrics along the core of every small cone angle.  So has
the 3-sphere along a hyperbolic knot.

Route: Thurston's deformations of the complete structure turn the meridian through the cone angle;
the cusp, twisted back along its longitude, is a tube about the core.

## Main results

* `RefinedNotions.exists_isCuspCoordinates_isMeridian`: the first generator of the cusp is a meridian.
* `RefinedNotions.eventually_exists_isConeManifold`: the cone metrics.
* `RefinedNotions.exists_isCuspCoordinates_isMeridian_knot`,
  `RefinedNotions.eventually_exists_isConeManifold_knot`: the case of a knot in the 3-sphere.
-/

noncomputable section

open Set Filter Function Topology Manifold3 Hyperbolic Hyperbolic.CompleteStructure
open scoped Manifold MatrixGroups

namespace RefinedNotions

variable {N : Type*} [t : TopologicalSpace N] [CompactSpace N] [T2Space N] {K : Set N}
  {f : Circle × ℂ → N}

/-- The structure has one cusp, and the turn about the core is one of its two generators. -/
theorem exists_isCuspCoordinates_isMeridian (hf : IsOpenEmbedding f)
    (hK : f '' {q | q.2 = 0} = K) {S : CompleteStructure ↥Kᶜ} (hΓ : S.Γ ≤ orientationPreserving)
    (hS : S.volume < ⊤) : ∃ (M L : S.Γ) (g : SL(2, ℂ)) (a b : ℂ),
      S.IsCuspCoordinates (fun _ : Fin 1 => M) (fun _ => L) (fun _ => g) (fun _ => a) (fun _ => b) ∧
        IsMeridian S M := by
  obtain ⟨e, he, hef, hec⟩ := exists_tubeEnd hf hK
  obtain ⟨M, L, g, a, b, hc, -, -, F, s₀, hF, hFe, -⟩ := exists_cusp_of_end hΓ hS he hec
  exact ⟨M, L, g, a, b, hc, isMeridian_of_lift hf hK hef hF hFe⟩

/-- **Cone metrics of small angle** along the core of a tube with hyperbolic complement. -/
theorem eventually_exists_isConeManifold [ConnectedSpace N] (hf : IsOpenEmbedding f)
    (hK : f '' {q | q.2 = 0} = K) {S : CompleteStructure ↥Kᶜ} (hΓ : S.Γ ≤ orientationPreserving)
    (hS : S.volume < ⊤) : ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ m : MetricSpace N,
      m.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace N m.toUniformSpace ∧
        @IsConeManifold N m K fun _ => α := by
  obtain ⟨e, he, hef, hec⟩ := exists_tubeEnd hf hK
  obtain ⟨M, L, g, a, b, hc, hsep, hge, F, s₀, hF, hFe, hFg⟩ := exists_cusp_of_end hΓ hS he hec
  have hab := hc.linearIndependent 0
  have ha : a ≠ 0 := hab.ne_zero 0
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hτ : (b / a).im ≠ 0 := fun h0 => by
    have hr : ((b / a).re : ℂ) = b / a := Complex.ext rfl h0.symm
    have := LinearIndependent.pair_iff.1 hab (-(b / a).re) 1 (by
      show (-(b / a).re) • a + (1 : ℝ) • b = 0
      rw [one_smul, neg_smul, Complex.real_smul, hr, div_mul_cancel₀ _ ha, neg_add_cancel])
    exact one_ne_zero this.2
  obtain ⟨Φ, t₁, ht₁, hΦ⟩ := exists_homeomorph_linear hab (hc.shift_meridian 0)
    (hc.shift_longitude 0) hsep he hge hF hFe hFg
  obtain ⟨g', hg', hfam⟩ := exists_developingPair_of_isCuspCoordinates hc
  have hKf : ∀ v, f v ∈ K ↔ v.2 = 0 := fun v => by
    rw [← hK, hf.injective.mem_set_image]
    rfl
  have hKo : IsOpen Kᶜ := by
    rw [← hK, show {q : Circle × ℂ | q.2 = 0} = univ ×ˢ {0} by ext; simp]
    exact ((isCompact_univ.prod isCompact_singleton).image hf.continuous).isClosed.isOpen_compl
  filter_upwards [hfam, Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * Real.pi from Real.two_pi_pos)]
    with α ⟨D, T, k, t₂, ht₂, hT, hD⟩ hα
  have : Fact (0 < α) := ⟨hα.1⟩
  set t₀ := max t₂ (t₁ / ‖a‖) with ht₀
  have ht₀0 : 0 < t₀ := ht₂.trans_le (le_max_left _ _)
  have hat : t₁ ≤ ‖a‖ * t₀ := by
    rw [← div_le_iff₀' hna]
    exact le_max_right _ _
  have hs := (continuous_endTwist α T t₀).comp (continuous_id.div_const ‖a‖)
  have hs0 : endTwist α T t₀ (‖a‖ * t₀ / ‖a‖) = 0 := by
    rw [mul_div_cancel_left₀ _ hna.ne', endTwist_self]
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_turn he (t₀ := ‖a‖ * t₀) (ht₁.trans_le hat)
    (s₁ := fun h => endTwist α T t₀ (h / ‖a‖) * T.re) (s₂ := fun h => -endTwist α T t₀ (h / ‖a‖))
    (hs.mul continuous_const) hs.neg (by rw [hs0, zero_mul]) (by rw [hs0, neg_zero])
  -- the covering
  let q : Canon.UpperHalfSpace3 → N := fun p =>
    Ψ (Φ (S.proj (UpperHalfSpace.toOther.symm p)))
  have hq : IsLocalHomeomorph q :=
    hKo.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp (Ψ.isLocalHomeomorph.comp
      (Φ.isLocalHomeomorph.comp (S.proj_isCoveringMap.isLocalHomeomorph.comp
        UpperHalfSpace.toOther.symm.toHomeomorph.isLocalHomeomorph)))
  have hqs : Surjective fun p => Ψ (Φ (S.proj (UpperHalfSpace.toOther.symm p))) :=
    Ψ.surjective.comp (Φ.surjective.comp (S.proj_surj.comp UpperHalfSpace.toOther.symm.surjective))
  have hqK : range q = Kᶜ := (hqs.range_comp Subtype.val).trans Subtype.range_coe
  have hqΓ : ∀ p p', q p = q p' ↔ ∃ γ : otherGroup S.Γ, γ • p = p' := fun p p' => by
    have h1 : q p = q p' ↔ S.proj (UpperHalfSpace.toOther.symm p) =
        S.proj (UpperHalfSpace.toOther.symm p') :=
      (Subtype.val_injective.comp (Ψ.injective.comp Φ.injective)).eq_iff
    rw [h1, S.proj_eq_iff_exists_mem]
    constructor
    · rintro ⟨γ, hγ, hγp⟩
      refine ⟨otherGroupEquiv S.Γ ⟨γ, hγ⟩, ?_⟩
      have := otherGroupEquiv_smul ⟨γ, hγ⟩ (UpperHalfSpace.toOther.symm p)
      rwa [hγp, IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply] at this
    · rintro ⟨δ, rfl⟩
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      refine ⟨γ.1, γ.2, ?_⟩
      have := otherGroupEquiv_smul γ (UpperHalfSpace.toOther.symm p)
      rw [IsometryEquiv.apply_symm_apply] at this
      rw [this, IsometryEquiv.symm_apply_apply]
  have hna' : ((‖a‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hna.ne')
  have hf' : IsOpenEmbedding fun v : Circle × ℂ => f (v.1, v.2 / ‖a‖) := by
    simp only [div_eq_mul_inv]
    exact hf.comp ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulRight₀ _ hna')).isOpenEmbedding
  have hqf : ∀ (x y t : ℝ) (ht : t₀ < t),
      q (g' • ⟨x + y * (b / a) + endTwist α T t₀ t * (b / a - T.re), t, ht₀0.trans ht⟩) =
        f (Circle.exp (2 * Real.pi * y),
          Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) / t / ‖a‖) := fun x y t ht => by
    have ht0 := ht₀0.trans ht
    have hat' : ‖a‖ * t₀ ≤ ‖a‖ * t := by gcongr
    set s := endTwist α T t₀ t with hs
    set p : Canon.UpperHalfSpace3 := ⟨x + y * (b / a) + s * (b / a - T.re), t, ht0⟩
    have h1 : UpperHalfSpace.toOther.symm (g' • p) = g • Hyperbolic.UpperHalfSpace.mk
        (((x - s * T.re : ℝ) : ℂ) * a + ((y + s : ℝ) : ℂ) * b) (‖a‖ * t) (mul_pos hna ht0) := by
      rw [IsometryEquiv.symm_apply_eq, UpperHalfSpace.toOther_smul, ← inv_smul_eq_iff]
      refine Canon.UpperHalfSpace3.ext ((hg' p).1.trans ?_) (hg' p).2
      show a * (x + y * (b / a) + s * (b / a - T.re)) =
        ((x - s * T.re : ℝ) : ℂ) * a + ((y + s : ℝ) : ℂ) * b
      push_cast
      field_simp
      ring
    have h2 : endTwist α T t₀ (‖a‖ * t / ‖a‖) = s := by rw [mul_div_cancel_left₀ _ hna.ne', hs]
    have h3 : 1 < ‖a‖ * t := (ht₁.trans_le hat).trans_le hat'
    show ((Ψ (Φ (S.proj (UpperHalfSpace.toOther.symm (g' • p)))) : ↥Kᶜ) : N) = _
    rw [h1, hΦ _ _ _ _ (hat.trans hat'), hΨ _ _ _ hat', hef, h2, ← Circle.exp_add, ← Circle.exp_add,
      Real.exp_log (Real.log_pos h3), Real.exp_neg, Real.exp_log (one_pos.trans h3)]
    refine congrArg f (Prod.ext (congrArg Circle.exp (by ring)) ?_)
    have h4 : 2 * Real.pi * (x - s * T.re) + 2 * Real.pi * (s * T.re) = 2 * Real.pi * x := by ring
    show ((‖a‖ * t)⁻¹ : ℝ) * (Circle.exp (_ + _) : ℂ) = _
    rw [h4, Circle.coe_exp]
    push_cast
    field_simp
  have hKf' : K ⊆ range fun v : Circle × ℂ => f (v.1, v.2 / ‖a‖) := fun x hx => by
    rw [← hK] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨v, congrArg f (Prod.ext rfl (by rw [show v.2 = 0 from hv, zero_div]))⟩
  obtain ⟨m, hm, hmc⟩ := exists_isConeManifold_of_developingPair hα.2 D hq hqK hqΓ hf'
    (fun v => (hKf _).trans (by simp [hna.ne'])) hKf' hτ hT ht₀0
    (fun p hp => hD p ((le_max_left _ _).trans_lt hp)) hqf
  subst hm
  exact ⟨m, rfl, inferInstance, hmc⟩

section Knot

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  {S : CompleteStructure ↥K.carrierᶜ} (hΓ : S.Γ ≤ orientationPreserving) (hS : S.volume < ⊤)

include hΓ hS

/-- A hyperbolic knot has one cusp, and its meridian is one of the two generators. -/
theorem exists_isCuspCoordinates_isMeridian_knot : ∃ (M L : S.Γ) (g : SL(2, ℂ)) (a b : ℂ),
    S.IsCuspCoordinates (fun _ : Fin 1 => M) (fun _ => L) (fun _ => g) (fun _ => a) (fun _ => b) ∧
      IsMeridian S M := by
  obtain ⟨T, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ
    (subset_univ _)
  exact exists_isCuspCoordinates_isMeridian T.isOpenEmbedding_apply_arg T.image_apply_arg_core hΓ hS

/-- **Cone metrics of small angle** along a hyperbolic knot. -/
theorem eventually_exists_isConeManifold_knot : ∀ᶠ α : ℝ in 𝓝[>] 0,
    ∃ m : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
        @CompleteSpace _ m.toUniformSpace ∧ @IsConeManifold _ m K.carrier fun _ => α := by
  obtain ⟨T, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ
    (subset_univ _)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  exact eventually_exists_isConeManifold T.isOpenEmbedding_apply_arg T.image_apply_arg_core hΓ hS

end Knot

end RefinedNotions
