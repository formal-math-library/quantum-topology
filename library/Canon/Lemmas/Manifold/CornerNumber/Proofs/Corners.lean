/-
The Pontryagin number of a framing standard at infinity, by a four-manifold with corners.
-/
import Canon.Lemmas.Manifold.CornerNumber.FilledConnection
import Canon.Lemmas.Manifold.CornerNumber.Proofs.FramingNumberSum
import Canon.Lemmas.Manifold.CornerNumber.Translations
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists

/-!
# The Pontryagin number by a four-manifold with corners

The Pontryagin number `p₁(τ)` of a framing `τ` of the complement of a point `∞`, standard at
infinity, is defined in the source by a four-manifold `W` with corners, bounded by `B_M`,
`-[0, 1] × S²` and `-B³`: it is the relative Pontryagin number of the tangent bundle of `W` with the
boundary trivialisation given by `τ`, less three times the signature.  The definition in the library
fills the point at infinity instead.  The two agree.

## Main results

* `Manifold.IsCornerFramingNumber.isAsymptoticFramingNumber`.
-/

open Set Module Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

open TranslationFilling

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {e : EuclideanSpace ℝ (Fin 3) → M} {r a : ℝ}
  {τ τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The framing filled by the cap frame is the image of the cap frame on the whole neighbourhood of
the point at infinity. -/
theorem IsStandardAtInfinity.filled_apply (hs : IsStandardAtInfinity o e r τ) (ha : 0 < a)
    (hf : IsFilledFraming e a (capFrame a) τ τ') {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ ball 0 r) (v : EuclideanSpace ℝ (Fin 3)) :
    τ' (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (capFrame a w v) := by
  by_cases hwa : ‖w‖ ≤ a
  · exact hf.2 w (mem_closedBall_zero_iff.2 hwa) v
  have hwa' : a < ‖w‖ := not_le.1 hwa
  have hwr : ‖w‖ < r := mem_ball_zero_iff.1 hw
  have hr1 : r ≤ 1 := hs.2.2.1
  have hnot : e w ∉ e '' closedBall 0 a := by
    rintro ⟨u, hu, huw⟩
    have hu' : ‖u‖ ≤ a := mem_closedBall_zero_iff.1 hu
    have := hs.1.2.1 (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith)) huw
    exact hwa (this ▸ hu')
  rw [hf.1 _ hnot, hs.2.2.2.2.2 w (norm_pos_iff.1 (ha.trans hwa')) hwr,
    capFrame_eq_fderiv_inversion ha (by linarith)]

/-- The cap frame is a smooth frame of three-space. -/
theorem isLocalFrameOn_capFrame (a : ℝ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => (show (p : EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p from capFrame a) q
          (EuclideanSpace.single i 1)) univ :=
  isLocalFrameOn_of_contMDiffOn fun v =>
    (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_capFrame a v)).contMDiffOn

/-- **The framings are filled by the cap frame**: a framing of the complement of `∞` in `M` that is
standard at infinity, and the translations of three-space. -/
theorem TubedCobordism.exists_isFilling [T2Space M] {b : ℝ} (W : TubedCobordism o e b)
    (hs : IsStandardAtInfinity o e r τ) (ha : 0 < a) (hab : a < b) (hbr : b ≤ r) :
    ∃ τ₀ σ τ', (∀ x v, τ₀ (W.space x) v = mfderiv (𝓡 3) (𝓡 3) W.space x v) ∧
      IsFilledFraming e a (capFrame a) τ τ' ∧ IsFilledFraming W.infinity a (capFrame a) τ₀ σ ∧
      IsFraming o τ' ∧ IsFraming (sphereOrientation 3) σ ∧ W.IsFilling a τ τ' σ (capFrame a) := by
  have hb1 : b ≤ 1 := hbr.trans hs.2.2.1
  have hs₀ := isStandardAtInfinity_pushFrame W.isLocalDiffeomorph_space W.injective_space
    W.range_space W.isEndParametrisation W.space_inversion (ha.trans hab) hb1
  have hτ₀ := fun x => pushFrame_apply W.isLocalDiffeomorph_space
    (fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) W.injective_space x
  obtain ⟨τ', hfill, hF, hfr⟩ := hs.exists_isFilledFraming_capFrame ha (hab.trans_le hbr)
  obtain ⟨σ, hfill₀, hF₀, hfr₀⟩ := hs₀.exists_isFilledFraming_capFrame ha hab
  exact ⟨_, σ, τ', hτ₀, hfill, hfill₀, hF, hF₀, hfr₀, hfr, isLocalFrameOn_capFrame a,
    fun w hw => hs₀.filled_apply ha hfill₀ hw,
    fun w hw => hs.filled_apply ha hfill (ball_subset_ball hbr hw),
    fun x hx v => by rw [hfill₀.1 _ (W.space_notMem (hab.trans_le hb1) hx), hτ₀]; rfl, hfill.1,
    fun w hw => capFrame_eq_fderiv_inversion ha (by linarith)⟩

/-- **The Pontryagin number by a four-manifold with corners** is the Pontryagin number. -/
theorem IsCornerFramingNumber.isAsymptoticFramingNumber [T2Space M] [CompactSpace M] {p : ℝ}
    (h : IsCornerFramingNumber o e r τ p) (hs : IsStandardAtInfinity o e r τ) :
    IsAsymptoticFramingNumber o e r τ p := by
  obtain ⟨a, b, W, s, cov, ha, hab, hbr, hsig, hcov, hpar, rfl⟩ := h
  obtain ⟨τ₀, σ, τ', hτ₀, hfill, hfill₀, hF, hF₀, hf⟩ := W.exists_isFilling hs ha hab hbr
  obtain ⟨cov', hcov', hpar', hform⟩ := hf.exists_connection_filled hs.1 (hbr.trans hs.2.2.1) ha hab
    hcov hpar
  obtain ⟨q, hq⟩ := exists_isFramingNumber hF hf.smooth_manifold
  obtain ⟨q₀, hq₀⟩ := exists_isFramingNumber hF₀ hf.smooth_sphere
  refine ⟨hs, a, capFrame a, W.infinity, W.space, τ₀, σ, τ', q, q₀, ha, hab.trans_le hbr,
    W.isEndParametrisation, W.isLocalDiffeomorph_space, W.injective_space, W.range_space,
    W.space_inversion, hτ₀, hfill, hfill₀, hq, hq₀, hq₀.eq_sub_of_sum hq ?_⟩
  exact ⟨hF₀.neg_sum hF, isLocalFrameOn_neg_sum hf.smooth_sphere hf.smooth_manifold, W.cobordism, s,
    cov', hsig, hcov', hpar', by rw [hform]⟩

/-- A cobordism with a tube has a Pontryagin number. -/
theorem TubedCobordism.exists_isCornerFramingNumber [T2Space M] {b : ℝ} (W : TubedCobordism o e b)
    (hb : 0 < b) (hbr : b ≤ r) (hs : IsStandardAtInfinity o e r τ) :
    ∃ p, IsCornerFramingNumber o e r τ p := by
  obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := W.exists_isFilling hs (half_pos hb) (half_lt_self hb) hbr
  obtain ⟨cov, hcov, hpar⟩ := hf.exists_isParallel hs.1 (hbr.trans hs.2.2.1) (half_pos hb)
    (half_lt_self hb)
  obtain ⟨s, hsig⟩ := exists_isSignature_bounding W.cobordism
  exact ⟨_, b / 2, b, W, s, cov, half_pos hb, half_lt_self hb, hbr, hsig, hcov, hpar, rfl⟩

end Manifold

end
