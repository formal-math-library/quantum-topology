/-
Embedded balls of three-space are round up to a homeomorphism with compact support.
-/
import Canon.Lemmas.Links3.Topology.ExtendHomeomorph
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Balls in three-space

The image of the unit ball under an open embedding of three-space in itself is also its image under
a homeomorphism that rests outside a compact set.  The embedding is smooth near the origin after a
change inside the ball, by the uniqueness of smooth structures in dimension three, and the disc
theorem for smooth balls applies there.

## Main results

* `EndProduct.exists_homeomorph_image_ball`: the homeomorphism.
* `EndProduct.exists_homeomorph_image_ball_of_norm_lt`: a ball in the open unit ball is concentric
  with it up to a homeomorphism that rests outside.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace EndProduct

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism that rests off a part of a set maps the set onto itself. -/
theorem image_eq_of_eqOn_compl {X : Type*} [TopologicalSpace X] {h : X ≃ₜ X} {C S : Set X}
    (hC : ∀ x ∉ C, h x = x) (hCS : C ⊆ S) : h '' S = S := by
  have key : ∀ g : X ≃ₜ X, (∀ x ∉ C, g x = x) → g '' S ⊆ S := by
    rintro g hg _ ⟨x, hx, rfl⟩
    by_contra h'
    have e : g x = x := g.injective (hg _ fun h'' => h' (hCS h''))
    exact h' (by rwa [e])
  refine (key h hC).antisymm fun x hx => ⟨h.symm x, ?_, h.apply_symm_apply x⟩
  exact key h.symm (fun y hy => h.symm_apply_eq.2 (hC y hy).symm) ⟨x, hx, rfl⟩

/-- **Every ball of space is round up to a homeomorphism with compact support.** -/
theorem exists_homeomorph_image_ball {f : E3 → E3} (hf : IsOpenEmbedding f) :
    ∃ (g : E3 ≃ₜ E3) (K : Set E3), IsCompact K ∧ (∀ x ∉ K, g x = x) ∧
      g '' closedBall 0 1 = f '' closedBall 0 1 ∧ g '' ball 0 1 = f '' ball 0 1 := by
  let N : TopologicalSpace.Opens E3 := ⟨range f, hf.isOpen_range⟩
  let F : E3 ≃ₜ N := hf.isEmbedding.toHomeomorph
  obtain ⟨T, C, hC, hCb, hTC, -, hreg, -⟩ :=
    Manifold3.SmoothUniqueness.exists_regular_on_compact F isClosed_empty (empty_subset _)
      (isCompact_singleton (x := (0 : E3))) isOpen_ball
      (singleton_subset_iff.2 (mem_ball_self one_pos))
  have hG : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ T) 0 :=
    (hreg (.inr rfl)).comp (K := 𝓡 3) (P := E3) (N.isLocalDiffeomorph_val _)
  obtain ⟨V, hV, hV0, hVd, hVb⟩ : ∃ V : Set E3, IsOpen V ∧ 0 ∈ V ∧ ContDiffOn ℝ ∞ (f ∘ T) V ∧
      ∀ x ∈ V, Bijective (fderiv ℝ (f ∘ T) x) := by
    obtain ⟨Φ, h0, he⟩ := hG
    refine ⟨Φ.source, Φ.open_source, h0,
      (contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_toFun).congr he, fun x hx => ?_⟩
    have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ T) x := ⟨Φ, hx, he⟩
    have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) (f ∘ T) x) :=
      (h.mfderivToContinuousLinearEquiv (by simp)).bijective
    rwa [mfderiv_eq_fderiv] at hb
  have hsmul : ∀ δ : ℝ, ∀ v, fderiv ℝ (fun v => (f ∘ T) (δ • v)) v =
      δ • fderiv ℝ (f ∘ T) (δ • v) := fun δ v => by
    rw [fderiv_comp_smul]
  obtain ⟨δ, hδ, hδV, hdet⟩ : ∃ δ : ℝ, δ ≠ 0 ∧ closedBall (0 : E3) 1 ⊆ (fun v => δ • v) ⁻¹' V ∧
      0 < (fderiv ℝ (fun v => (f ∘ T) (δ • v)) 0).det := by
    obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hV0)
    have hs : ∀ δ : ℝ, |δ| = ε → closedBall (0 : E3) 1 ⊆ (fun v => δ • v) ⁻¹' V :=
      fun δ hδ v hv => hεV (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hδ]
        exact mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.1 hv))
    have hd : ∀ δ : ℝ, (fderiv ℝ (fun v => (f ∘ T) (δ • v)) 0).det =
        δ ^ 3 * (fderiv ℝ (f ∘ T) 0).det := fun δ => by
      rw [hsmul, smul_zero, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul, finrank_euclideanSpace_fin]
    have h0 : (fderiv ℝ (f ∘ T) 0).det ≠ 0 :=
      (LinearEquiv.ofBijective (fderiv ℝ (f ∘ T) 0).toLinearMap (hVb 0 hV0)).isUnit_det'.ne_zero
    rcases h0.lt_or_gt with h | h
    · refine ⟨-ε, by simpa using hε.ne', hs _ (by simp [abs_of_pos hε]), ?_⟩
      rw [hd]
      exact mul_pos_of_neg_of_neg (Odd.pow_neg (by decide) (neg_neg_of_pos hε)) h
    · refine ⟨ε, hε.ne', hs _ (abs_of_pos hε), ?_⟩
      rw [hd]
      exact mul_pos (pow_pos hε 3) h
  have hsb : ∀ δ : ℝ, δ ≠ 0 → Bijective fun v : E3 => δ • v := fun δ hδ =>
    ⟨smul_right_injective _ hδ, fun v => ⟨δ⁻¹ • v, smul_inv_smul₀ hδ v⟩⟩
  obtain ⟨g₀, C₀, hC₀, hg₀, hg₀'⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    (f := fun v => (f ∘ T) (δ • v)) (hV.preimage (continuous_const_smul δ)) hδV
    (hVd.comp (contDiff_const_smul δ).contDiffOn (mapsTo_preimage _ _))
    ((hf.injective.comp T.injective).comp (hsb δ hδ).1).injOn
    (fun v hv => by rw [hsmul]; exact (hsb δ hδ).comp (hVb _ hv)) hdet
  have hfd : ∀ x : E3, fderiv ℝ (fun v : E3 => |δ| • v) x = |δ| • ContinuousLinearMap.id ℝ _ :=
    fun x => ((hasFDerivAt_id x).const_smul |δ|).fderiv
  obtain ⟨ρ, C₁, hC₁, hρ, hρ'⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    (f := fun v : E3 => |δ| • v) isOpen_univ (subset_univ _) (contDiff_const_smul _).contDiffOn
    (hsb _ (abs_pos.2 hδ).ne').1.injOn
    (fun x _ => by rw [hfd]; exact hsb _ (abs_pos.2 hδ).ne') (by
      rw [hfd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos (abs_pos.2 hδ) _)
  obtain ⟨R, hR, hR'⟩ := Published3.Links.exists_homeomorph_extend (hf.comp T.isOpenEmbedding)
    ρ.toHomeomorph.symm hC₁ fun x hx => ρ.toHomeomorph.symm_apply_eq.2 (hρ x hx).symm
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ |δ| * ε = δ := by
    rcases abs_choice δ with h | h
    · exact ⟨1, .inl rfl, by rw [h, mul_one]⟩
    · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
  have hg : ∀ v ∈ closedBall (0 : E3) 1, ε • v ∈ closedBall (0 : E3) 1 →
      R (g₀ v) = f (T (ε • v)) := fun v hv hv' => by
    rw [hg₀' v hv]
    refine (hR _).trans (congrArg (f ∘ T) (ρ.toHomeomorph.symm_apply_eq.2 ?_))
    exact ((hρ' _ hv').trans (by rw [smul_smul, hεδ])).symm
  have himage : ∀ S ⊆ closedBall (0 : E3) 1, (∀ v, -v ∈ S ↔ v ∈ S) → ball 0 1 ⊆ S →
      g₀.toHomeomorph.trans R '' S = f '' S := fun S hS hn hb => by
    have hεS : ∀ v ∈ S, ε • v ∈ S := fun v hv => by
      rcases hε with rfl | rfl
      · rwa [one_smul]
      · rwa [neg_one_smul, hn]
    have hT := image_eq_of_eqOn_compl hTC (hCb.trans hb)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hT.le ⟨_, hεS v hv, rfl⟩, (hg v (hS hv) (hS (hεS v hv))).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hT.ge hx
      have hw' : ε • ε • w = w := by rcases hε with rfl | rfl <;> simp
      refine ⟨_, hεS w hw, (hg _ (hS (hεS w hw)) (hw'.symm ▸ hS hw)).trans ?_⟩
      rw [hw']
  refine ⟨g₀.toHomeomorph.trans R, C₀ ∪ (f ∘ T) '' C₁,
    hC₀.union (hC₁.image (hf.continuous.comp T.continuous)), fun x hx => ?_,
    himage _ subset_rfl (by simp) ball_subset_closedBall,
    himage _ ball_subset_closedBall (by simp) subset_rfl⟩
  rw [mem_union, not_or] at hx
  exact (congrArg R (hg₀ x hx.1)).trans (hR' x hx.2)

/-- The standard homeomorphism of space with the open unit ball makes the unit ball a ball. -/
theorem exists_radius : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x : E3,
    (‖OpenPartialHomeomorph.univUnitBall x‖ < δ ↔ ‖x‖ < 1) ∧
      (‖OpenPartialHomeomorph.univUnitBall x‖ ≤ δ ↔ ‖x‖ ≤ 1) := by
  have hn : ∀ x : E3, ‖OpenPartialHomeomorph.univUnitBall x‖ ^ 2 = 1 - (1 + ‖x‖ ^ 2)⁻¹ :=
    fun x => by
      rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
  refine ⟨√(1 / 2), by positivity, by rw [Real.sqrt_lt' one_pos]; norm_num, fun x => ?_⟩
  have h : 0 < 1 + ‖x‖ ^ 2 := by positivity
  constructor
  · rw [Real.lt_sqrt (norm_nonneg _), hn, sub_lt_comm, show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num,
      inv_lt_inv₀ (by norm_num) h, ← sq_lt_one_iff₀ (norm_nonneg x)]
    constructor <;> intro h <;> linarith
  · rw [Real.le_sqrt (norm_nonneg _) one_half_pos.le, hn, sub_le_comm,
      show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_le_inv₀ (by norm_num) h,
      ← sq_le_one_iff₀ (norm_nonneg x)]
    constructor <;> intro h <;> linarith

/-- **Every ball in the open unit ball is concentric with it** up to a homeomorphism that rests
outside. -/
theorem exists_homeomorph_image_ball_of_norm_lt {f : E3 → E3} (hf : IsOpenEmbedding f)
    (hf1 : ∀ x, ‖f x‖ < 1) : ∃ (g : E3 ≃ₜ E3) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ (∀ x, 1 ≤ ‖x‖ → g x = x) ∧
      g '' closedBall 0 δ = f '' closedBall 0 1 ∧ g '' ball 0 δ = f '' ball 0 1 := by
  obtain ⟨δ, hδ, hδ1, hu⟩ := exists_radius
  let u := OpenPartialHomeomorph.univUnitBall (E := E3)
  have hue : IsOpenEmbedding u := u.isOpenEmbedding rfl
  have huf : ∀ x, u (u.symm (f x)) = f x := fun x => u.right_inv (mem_ball_zero_iff.2 (hf1 x))
  obtain ⟨g₀, K, hK, hg₀, h1, h2⟩ := exists_homeomorph_image_ball (f := u.symm ∘ f)
    (.of_comp _ hue (by rwa [show (u : E3 → E3) ∘ u.symm ∘ f = f from funext huf]))
  obtain ⟨g, hg, hg'⟩ := Published3.Links.exists_homeomorph_extend hue g₀ hK hg₀
  have himage : ∀ S T : Set E3, (∀ x, u x ∈ S ↔ x ∈ T) → S ⊆ ball 0 1 →
      g₀ '' T = (u.symm ∘ f) '' T → g '' S = f '' T := fun S T h hS e => by
    have hST : S = u '' T := by
      refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.2 fun x hx => (h x).2 hx)
      have hy' : u (u.symm y) = y := u.right_inv (hS hy)
      exact ⟨_, (h _).1 (hy'.symm ▸ hy), hy'⟩
    rw [hST, image_image]
    simp only [hg]
    rw [← image_image u g₀, e, image_image]
    exact image_congr fun x _ => huf x
  refine ⟨g, δ, hδ, hδ1, fun x hx => hg' x ?_,
    himage _ _ (fun x => by simpa using (hu x).2) (closedBall_subset_ball hδ1) h1,
    himage _ _ (fun x => by simpa using (hu x).1) (ball_subset_ball hδ1.le) h2⟩
  rintro ⟨y, -, rfl⟩
  exact hx.not_gt (mem_ball_zero_iff.1 (u.map_source (mem_univ y)))

end EndProduct

end
