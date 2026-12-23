import Canon.Other.Proofs.Lemmas.Analysis.StableExpanded
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime

/-!
# Maps with injective differential on the tangent planes of a cobordism

A smooth map whose differential is injective on the tangent plane of a cobordism at one of its
points, also at a point of the ends, expands the cobordism near that point; and conversely.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff NNReal

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁) {p : SpaceTime}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : SpaceTime → G}

/-- An injective differential on the tangent plane gives expansion near the point. -/
theorem isExpandedNear_of_tangentSpan (hp : p ∈ S.carrier) (hg : ContDiff ℝ 1 g)
    (hinj : ∀ v ∈ tangentSpan S.carrier p, fderiv ℝ g p v = 0 → v = 0) :
    IsExpandedNear g S.carrier p := by
  obtain ⟨φ, hpφ, hs, hs', -, hmem⟩ := S.exists_chart p hp
  set q := φ p
  have hqt : q ∈ φ.target := φ.map_source hpφ
  have hφp : φ.symm q = p := φ.left_inv hpφ
  set E' := fderiv ℝ φ.symm q
  set D := fderiv ℝ φ p
  have hDd : HasFDerivAt φ D p :=
    ((hs.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hpφ)).hasFDerivAt
  have hsym : ContDiffAt ℝ 1 φ.symm q :=
    (hs'.contDiffAt (φ.open_target.mem_nhds hqt)).of_le (by simp)
  have hE : HasStrictFDerivAt φ.symm E' q := hsym.hasStrictFDerivAt one_ne_zero
  have hED : ∀ v, E' (D v) = v := fun v => by
    have h := (HasFDerivAt.comp (f := φ) p hE.hasFDerivAt hDd).congr_of_eventuallyEq
      (eventually_of_mem (φ.open_source.mem_nhds hpφ) fun x hx => (φ.left_inv hx).symm)
    exact congrArg (fun L : SpaceTime →L[ℝ] SpaceTime => L v) (h.unique (hasFDerivAt_id p))
  -- the plane of the surface in the chart
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).toLinearMap) ⊓
      LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap
  have hDW : ∀ v ∈ tangentSpan S.carrier p, D v ∈ W := fun v hv => by
    have hker : ∀ i : Fin 4, (i = 2 ∨ i = 3) → D v i = 0 := fun i hi => by
      have hevq : ∀ᶠ x in 𝓝[S.carrier] p, φ x i = φ p i := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hpφ)] with x hx hxs
        obtain ⟨-, h2, h3⟩ := (hmem x hxs).1 hx
        obtain ⟨-, h2', h3'⟩ := (hmem p hpφ).1 hp
        rcases hi with rfl | rfl
        · rw [h2, h2']
        · rw [h3, h3']
      simpa using tangentSpan_le_ker
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hDd) hevq hv
    exact ⟨by simpa using hker 2 (Or.inl rfl), by simpa using hker 3 (Or.inr rfl)⟩
  have hWspan : ∀ z ∈ W, E' z ∈ tangentSpan S.carrier p := fun z hz => by
    obtain ⟨v₀, v₁, hli, heq, -⟩ := S.exists_curves hp
    have hv : ∀ v, v = v₀ ∨ v = v₁ → v ∈ tangentSpan S.carrier p := fun v hv => by
      rw [heq]; exact Submodule.subset_span (by simpa using hv)
    have h2 : ∀ i : Fin 4, (i = 2 ∨ i = 3) → D v₀ i = 0 ∧ D v₁ i = 0 ∧ z i = 0 := fun i hi => by
      obtain ⟨a, b⟩ := hDW v₀ (hv _ (Or.inl rfl))
      obtain ⟨c, d⟩ := hDW v₁ (hv _ (Or.inr rfl))
      obtain ⟨e, f⟩ := hz
      rcases hi with rfl | rfl
      · exact ⟨by simpa using a, by simpa using c, by simpa using e⟩
      · exact ⟨by simpa using b, by simpa using d, by simpa using f⟩
    set δ := D v₀ 0 * D v₁ 1 - D v₀ 1 * D v₁ 0
    have hδ : δ ≠ 0 := fun hd => by
      rw [LinearIndependent.pair_iff] at hli
      have hcomb : ∀ a b : ℝ, a * D v₀ 0 + b * D v₁ 0 = 0 → a * D v₀ 1 + b * D v₁ 1 = 0 →
          a = 0 ∧ b = 0 := fun a b ha hb => hli a b (by
        rw [← hED (a • v₀ + b • v₁), show D (a • v₀ + b • v₁) = 0 by
          ext i
          fin_cases i <;> simp [ha, hb, h2 2 (Or.inl rfl), h2 3 (Or.inr rfl)], map_zero])
      obtain ⟨h₁, h₂⟩ := hcomb (D v₁ 1) (-D v₀ 1) (by simp only [δ] at hd; linarith) (by ring)
      obtain ⟨h₃, h₄⟩ := hcomb (D v₁ 0) (-D v₀ 0) (by ring) (by simp only [δ] at hd; linarith)
      have := hcomb 1 0 (by simp [neg_eq_zero.1 h₄]) (by simp [neg_eq_zero.1 h₂])
      simp at this
    have hzeq : z = ((z 0 * D v₁ 1 - z 1 * D v₁ 0) / δ) • D v₀ +
        ((z 1 * D v₀ 0 - z 0 * D v₀ 1) / δ) • D v₁ := by
      ext i
      fin_cases i <;> simp [h2 2 (Or.inl rfl), h2 3 (Or.inr rfl)] <;> field_simp <;>
        simp only [δ] <;> ring
    rw [hzeq, map_add, map_smul, map_smul, hED, hED]
    exact add_mem (Submodule.smul_mem _ _ (hv _ (Or.inl rfl)))
      (Submodule.smul_mem _ _ (hv _ (Or.inr rfl)))
  set f' : EuclideanSpace ℝ (Fin 4) →L[ℝ] G := (fderiv ℝ g p).comp E'
  have hE0 : ∀ z ∈ W, E' z = 0 → z = 0 := fun z hz h => by
    have hDE : HasFDerivAt (φ ∘ φ.symm) (D.comp E') q :=
      HasFDerivAt.comp q (hφp.symm ▸ hDd) hE.hasFDerivAt
    have h' := (hDE.congr_of_eventuallyEq (eventually_of_mem (φ.open_target.mem_nhds hqt)
      fun x hx => (φ.right_inv hx).symm)).unique (hasFDerivAt_id q)
    have := congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L z) h'
    simpa [h] using this.symm
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith (f'.toLinearMap.comp W.subtype)
    (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero _).2 fun z hz =>
      Subtype.ext (hE0 z z.2 (hinj _ (hWspan z z.2) hz))))
  have hf : HasStrictFDerivAt (g ∘ φ.symm) f' q :=
    HasStrictFDerivAt.comp q
      (hφp.symm ▸ hg.contDiffAt.hasStrictFDerivAt one_ne_zero) hE
  have hc : (0 : ℝ) < (2 * ((K : ℝ) + 1))⁻¹ := by positivity
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ x ∈ ball q r, ∀ y ∈ ball q r,
      ‖(g ∘ φ.symm) x - (g ∘ φ.symm) y - f' (x - y)‖ ≤ (2 * ((K : ℝ) + 1))⁻¹ * ‖x - y‖ ∧
      ‖φ.symm x - φ.symm y - E' (x - y)‖ ≤ ‖x - y‖ := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
      ((hf.isLittleO.def hc).and (hE.isLittleO.def one_pos))
    refine ⟨r, hr, fun x hx y hy => ?_⟩
    simpa using h (x, y) (by rw [← ball_prod_same]; exact ⟨hx, hy⟩)
  refine ⟨φ.source ∩ φ ⁻¹' ball q r,
    (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpφ, mem_ball_self hr⟩,
    (‖E'‖₊ + 1) * (2 * (K + 1)), fun a ha b hb => ?_⟩
  obtain ⟨e₁, e₂⟩ := hball _ ha.2.2 _ hb.2.2
  simp only [comp_apply, φ.left_inv ha.2.1, φ.left_inv hb.2.1] at e₁ e₂
  set z := φ a - φ b
  have hz : z ∈ W := by
    obtain ⟨-, a2, a3⟩ := (hmem a ha.2.1).1 ha.1
    obtain ⟨-, b2, b3⟩ := (hmem b hb.2.1).1 hb.1
    exact ⟨by simp [z, a2, b2], by simp [z, a3, b3]⟩
  have hlow : ‖z‖ ≤ K * ‖f' z‖ := by simpa [dist_eq_norm] using hK.le_mul_dist ⟨z, hz⟩ 0
  have h3 : ‖f' z‖ ≤ ‖g a - g b‖ + (2 * ((K : ℝ) + 1))⁻¹ * ‖z‖ :=
    (norm_le_norm_add_norm_sub' (f' z) (g a - g b)).trans
      (by linarith [norm_sub_rev (f' z) (g a - g b)])
  have hzb : ‖z‖ ≤ 2 * (K + 1) * ‖g a - g b‖ := by
    have h4 : (K : ℝ) * (2 * ((K : ℝ) + 1))⁻¹ ≤ 1 / 2 := by
      field_simp
      linarith [K.coe_nonneg]
    nlinarith [hlow.trans (mul_le_mul_of_nonneg_left h3 K.coe_nonneg), norm_nonneg z,
      norm_nonneg (g a - g b)]
  have h5 : ‖a - b‖ ≤ (‖E'‖ + 1) * ‖z‖ :=
    (norm_le_norm_add_norm_sub' _ (E' z)).trans (by linarith [E'.le_opNorm z])
  push_cast
  calc ‖a - b‖ ≤ (‖E'‖ + 1) * ‖z‖ := h5
    _ ≤ _ := by rw [mul_assoc _ (2 * _)]; exact mul_le_mul_of_nonneg_left hzb (by positivity)

/-- Off the ends every vector of the tangent plane is in the tangent cone. -/
theorem mem_tangentConeAt_of_mem_tangentSpan (hp : p ∈ S.carrier) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    {v : SpaceTime} (hv : v ∈ tangentSpan S.carrier p) : v ∈ tangentConeAt ℝ S.carrier p := by
  obtain ⟨φ, hpφ, hs, hs', hslab, hmem⟩ := S.exists_chart p hp
  set q := φ p
  have hqt : q ∈ φ.target := φ.map_source hpφ
  set D := fderiv ℝ φ p
  set E' := fderiv ℝ φ.symm q
  have hDd : HasFDerivAt φ D p :=
    ((hs.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hpφ)).hasFDerivAt
  have hE : HasFDerivAt φ.symm E' q :=
    ((hs'.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds hqt)).hasFDerivAt
  have hED : E' (D v) = v := congrArg (fun L : SpaceTime →L[ℝ] SpaceTime => L v)
    (((HasFDerivAt.comp (f := φ) p hE hDd).congr_of_eventuallyEq
      (eventually_of_mem (φ.open_source.mem_nhds hpφ) fun x hx => (φ.left_inv hx).symm)).unique
      (hasFDerivAt_id p))
  have hzero : ∀ i : Fin 4, (i = 2 ∨ i = 3) → D v i = 0 ∧ q i = 0 := fun i hi => by
    obtain ⟨-, h2', h3'⟩ := (hmem p hpφ).1 hp
    have hevq : ∀ᶠ x in 𝓝[S.carrier] p, φ x i = φ p i := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hpφ)] with x hx hxs
      obtain ⟨-, h2, h3⟩ := (hmem x hxs).1 hx
      rcases hi with rfl | rfl
      · rw [h2, h2']
      · rw [h3, h3']
    have hker := tangentSpan_le_ker
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hDd) hevq hv
    refine ⟨by simpa using hker, ?_⟩
    rcases hi with rfl | rfl
    exacts [h2', h3']
  have hline : HasDerivAt (fun r : ℝ => φ.symm (q + r • D v)) v 0 := by
    have h1 : HasDerivAt (fun r : ℝ => q + r • D v) (D v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (D v)).const_add q
    have h2 := hE.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    rw [hED] at h2
    exact h2
  have hq0 : φ.symm (q + (0 : ℝ) • D v) = p := by simpa [q] using φ.left_inv hpφ
  have hev : ∀ᶠ r : ℝ in 𝓝 0, φ.symm (q + r • D v) ∈ S.carrier := by
    have ht : ∀ᶠ r : ℝ in 𝓝 0, q + r • D v ∈ φ.target :=
      (Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually (φ.open_target.mem_nhds hqt)
    have hslab' : ∀ᶠ r : ℝ in 𝓝 0, (φ.symm (q + r • D v)).2 ∈ Icc (0 : ℝ) 1 :=
      hline.continuousAt.snd.eventually (show Icc (0 : ℝ) 1 ∈ 𝓝 (φ.symm (q + (0 : ℝ) • D v)).2 by
        rw [hq0]; exact Icc_mem_nhds hint.1 hint.2)
    filter_upwards [ht, hslab'] with r hr hr'
    rw [hmem _ (φ.map_target hr), φ.right_inv hr]
    refine ⟨by simpa [φ.right_inv hr] using (hslab _ (φ.map_target hr)).1 hr', ?_, ?_⟩
    · simp [(hzero 2 (Or.inl rfl)).1, (hzero 2 (Or.inl rfl)).2]
    · simp [(hzero 3 (Or.inr rfl)).1, (hzero 3 (Or.inr rfl)).2]
  have h := (hline.hasFDerivAt.hasFDerivWithinAt
    (s := {r : ℝ | φ.symm (q + r • D v) ∈ S.carrier})).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ {r : ℝ | φ.symm (q + r • D v) ∈ S.carrier} 0 by
      rw [tangentConeAt_of_mem_nhds (show {r : ℝ | φ.symm (q + r • D v) ∈ S.carrier} ∈ 𝓝 0 from
        hev)]
      trivial)
  rw [hq0] at h
  simpa using tangentConeAt_mono (image_subset_iff.2 fun r hr => hr) h

/-- Expansion near an inner point makes the differential injective on the tangent plane there. -/
theorem eq_zero_of_isExpandedNear (hp : p ∈ S.carrier) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    (hg : DifferentiableAt ℝ g p) (h : IsExpandedNear g S.carrier p) {v : SpaceTime}
    (hv : v ∈ tangentSpan S.carrier p) (h0 : fderiv ℝ g p v = 0) : v = 0 := by
  obtain ⟨κ, hκ⟩ := h.exists_norm_le hp hg.hasFDerivAt
  have hcone : v ∈ tangentConeAt ℝ S.carrier p := S.mem_tangentConeAt_of_mem_tangentSpan hp hint hv
  simpa [h0] using hκ v hcone

end Canon.LinkCobordism
