/-
Two discs in a connected open set of a surface differ by an isotopy and perhaps a reflection.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.PlaneMoves
import Canon.Lemmas.Surface.PlanarPoint

/-!
# Discs in a surface

In a connected open set of planar points any point is moved to any other, and any parametrised
disc to any other up to the reflection of the disc, by homeomorphisms moved within the open set.
Such an open set stays connected when a closed disc is removed.

Route: the first disc is shrunk radially into the chart of the second, after its centre has been
moved there, and straightened in that chart by the Schoenflies theorem and the Alexander trick.

## Main results

* `LowDimensionalTopology.exists_isMovedWithin_apply_eq`.
* `LowDimensionalTopology.exists_isMovedWithin_disc`.
* `LowDimensionalTopology.isPreconnected_diff_disc`.
-/

open Set Metric Function Topology Filter
open scoped ComplexConjugate

namespace LowDimensionalTopology

variable {S : Type*} [TopologicalSpace S] {U : Set S}

/-- A planar point is the centre of an open embedded plane inside a given neighbourhood. -/
theorem exists_isOpenEmbedding_complex (hU : IsOpen U) {x : S} (hx : x ∈ U)
    (hp : Surface.IsPlanarAt x) : ∃ e : ℂ → S, IsOpenEmbedding e ∧ e 0 = x ∧ range e ⊆ U := by
  obtain ⟨φ₀, hφ₀⟩ := hp
  let φ : OpenPartialHomeomorph S ℂ :=
    φ₀.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
  have hφ : x ∈ φ.source := by simp [φ, hφ₀]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm hU) (φ x)
    ⟨φ.map_source hφ, by simpa [φ.left_inv hφ] using hx⟩
  have hsrc : (OpenPartialHomeomorph.univBall (φ x) ε).source = univ :=
    OpenPartialHomeomorph.univBall_source _ _
  have hmem : ∀ z, OpenPartialHomeomorph.univBall (φ x) ε z ∈ ball (φ x) ε := fun z =>
    (OpenPartialHomeomorph.univBall_target (φ x) hε) ▸
      (OpenPartialHomeomorph.univBall (φ x) ε).map_source (hsrc ▸ mem_univ z)
  let ψ := (OpenPartialHomeomorph.univBall (φ x) ε).trans φ.symm
  have hψ : ψ.source = univ := eq_univ_of_forall fun z =>
    ⟨hsrc.ge (mem_univ z), (hball (hmem z)).1⟩
  refine ⟨ψ, ψ.isOpenEmbedding hψ, ?_, ?_⟩
  · simp [ψ, φ.left_inv hφ]
  · rintro _ ⟨z, rfl⟩
    exact (hball (hmem z)).2

variable [T2Space S]

/-- **Homogeneity**: a point of a connected open set of planar points is moved to any other. -/
theorem exists_isMovedWithin_apply_eq (hU : IsOpen U) (hc : IsPreconnected U)
    (hp : ∀ x ∈ U, Surface.IsPlanarAt x) {a b : S} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ H, IsMovedWithin U H ∧ H a = b := by
  refine hc.induction₂ (fun a b => ∃ H, IsMovedWithin U H ∧ H a = b) (fun x hx => ?_)
    (fun x y z _ _ _ ⟨H, hH, hxy⟩ ⟨H', hH', hyz⟩ =>
      ⟨H.trans H', hH.trans hH', by simp [hxy, hyz]⟩)
    (fun x y _ _ ⟨H, hH, hxy⟩ => ⟨H.symm, hH.symm, H.symm_apply_eq.2 hxy.symm⟩) ha hb
  obtain ⟨e, he, rfl, heU⟩ := exists_isOpenEmbedding_complex hU hx (hp x hx)
  filter_upwards [nhdsWithin_le_nhds ((he.isOpenMap _ isOpen_ball).mem_nhds
    (mem_image_of_mem e (mem_ball_self one_pos)))] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨G, hG, hG0⟩ := exists_isMovedWithin_centre (mem_ball_zero_iff.1 hw)
  obtain ⟨H, hH, hH'⟩ := hG.exists_of_isOpenEmbedding he (U := U) fun z _ => heU (mem_range_self z)
  exact ⟨H, hH, by rw [hH', hG0]⟩

/-- **Two discs in a connected open set of a surface** correspond by a homeomorphism moved within
the set, up to the reflection of the disc. -/
theorem exists_isMovedWithin_disc (hU : IsOpen U) (hc : IsPreconnected U)
    (hp : ∀ x ∈ U, Surface.IsPlanarAt x) {f g : ℂ → S} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hfU : range f ⊆ U) (hgU : range g ⊆ U) :
    ∃ (H : S ≃ₜ S) (r : ℂ → ℂ), IsMovedWithin U H ∧ (r = id ∨ r = conj) ∧
      ∀ z, ‖z‖ ≤ 1 → H (f z) = g (r z) := by
  obtain ⟨H₀, hH₀, h0⟩ := exists_isMovedWithin_apply_eq hU hc hp (hfU (mem_range_self 0))
    (hgU (mem_range_self 0))
  have hopen : IsOpen ((fun z => H₀ (f z)) ⁻¹' (g '' ball 0 2)) :=
    (hg.isOpenMap _ isOpen_ball).preimage (H₀.continuous.comp hf.continuous)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen 0
    ⟨0, mem_ball_self two_pos, h0.symm⟩
  set ρ : ℝ := min 1 (δ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (half_pos hδ)
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → H₀ (f (ρ • z)) ∈ g '' ball 0 2 := fun z hz => by
    refine hsub (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    exact ((mul_le_of_le_one_right hρ0.le hz).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  obtain ⟨G₁, hG₁, hshrink⟩ := exists_isMovedWithin_shrink hρ0 (min_le_left _ _)
  obtain ⟨H₁, hH₁, hH₁'⟩ := hG₁.exists_of_isOpenEmbedding hf (U := U)
    fun z _ => hfU (mem_range_self z)
  -- the shrunk disc in the second chart
  let γ : ℂ → ℂ := fun z => invFun g (H₀ (f (ρ • z)))
  have hgγ : ∀ z : ℂ, ‖z‖ ≤ 1 → g (γ z) = H₀ (f (ρ • z)) := fun z hz =>
    invFun_eq ((image_subset_range _ _) (hin z hz))
  have hγm : MapsTo γ (closedBall 0 1) (ball 0 2) := fun z hz => by
    obtain ⟨w, hw, he⟩ := hin z (mem_closedBall_zero_iff.1 hz)
    rwa [show γ z = w from hg.injective ((hgγ z (mem_closedBall_zero_iff.1 hz)).trans he.symm)]
  have hγc : ContinuousOn γ (closedBall 0 1) :=
    hg.isEmbedding.continuousOn_iff.2 ((H₀.continuous.comp (hf.continuous.comp
      (continuous_const_smul ρ))).continuousOn.congr
        fun z hz => hgγ z (mem_closedBall_zero_iff.1 hz))
  have hγi : InjOn γ (closedBall 0 1) := fun z hz w hw e =>
    smul_right_injective ℂ hρ0.ne' (hf.injective (H₀.injective (by
      rw [← hgγ z (mem_closedBall_zero_iff.1 hz), e, hgγ w (mem_closedBall_zero_iff.1 hw)])))
  obtain ⟨G₂, r, hG₂, hr, hG₂'⟩ := exists_isMovedWithin_straighten hγc hγi hγm
  obtain ⟨H₂, hH₂, hH₂'⟩ := hG₂.exists_of_isOpenEmbedding hg (U := U)
    fun z _ => hgU (mem_range_self z)
  refine ⟨H₁.trans (H₀.trans H₂), r, hH₁.trans (hH₀.trans hH₂), hr, fun z hz => ?_⟩
  show H₂ (H₀ (H₁ (f z))) = g (r z)
  rw [hH₁', hshrink z hz, ← hgγ z hz, hH₂', hG₂' z hz]

/-- A connected open set stays connected when a closed disc is removed. -/
theorem isPreconnected_diff_disc (hc : IsPreconnected U)
    {f : ℂ → S} (hf : IsOpenEmbedding f) (hfU : range f ⊆ U) :
    IsPreconnected (U \ f '' closedBall 0 1) := by
  set D := f '' closedBall (0 : ℂ) 1 with hD
  set A := f '' (ball (0 : ℂ) 2 \ closedBall 0 1) with hA
  have hann : IsPreconnected (ball (0 : ℂ) 2 \ closedBall 0 1) := by
    have he : ball (0 : ℂ) 2 \ closedBall 0 1 =
        (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' Ioo 1 2 ×ˢ univ := by
      ext z
      simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image,
        mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists]
      constructor
      · rintro ⟨h2, h1⟩
        have hz : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans h1)
        exact ⟨‖z‖, Jordan.dir z, ⟨h1, h2⟩, by
          rw [Jordan.coe_dir hz,
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]⟩
      · rintro ⟨s, u, ⟨h1, h2⟩, rfl⟩
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (zero_le_one.trans h1.le)]
        exact ⟨h2, h1⟩
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have hDo : IsOpen Dᶜ := ((isCompact_closedBall 0 1).image hf.continuous).isClosed.isOpen_compl
  have hAsub : A ⊆ U \ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hfU (mem_range_self z), fun h => hz.2 (hf.injective.mem_set_image.1 h)⟩
  have hApc : IsPreconnected A := hann.image f hf.continuous.continuousOn
  have hball : ∀ x ∈ f '' ball 0 2, x ∉ D → x ∈ A := by
    rintro _ ⟨z, hz, rfl⟩ h
    exact ⟨z, ⟨hz, fun h' => h (mem_image_of_mem f h')⟩, rfl⟩
  intro u v hu hv hsub hUu hUv
  by_contra hne
  have hdis : ∀ x ∈ U \ D, x ∈ u → x ∉ v := fun x hx h h' => hne ⟨x, hx, h, h'⟩
  -- the ring lies in one of the two sets
  have key : ∀ u v : Set S, IsOpen u → IsOpen v → U \ D ⊆ u ∪ v → ((U \ D) ∩ v).Nonempty →
      (∀ x ∈ U \ D, x ∈ u → x ∉ v) → A ⊆ u → False := by
    intro u v hu hv hsub hUv hdis hAu
    obtain ⟨x, ⟨hxU, hxD⟩, hxv⟩ := hUv
    obtain ⟨y, hyU, hy, hy'⟩ := hc (u ∪ f '' ball 0 2) (v ∩ Dᶜ)
      (hu.union (hf.isOpenMap _ isOpen_ball)) (hv.inter hDo) (fun y hy => by
        by_cases h : y ∈ D
        · exact Or.inl (Or.inr (image_mono (closedBall_subset_ball one_lt_two) h))
        · exact (hsub ⟨hy, h⟩).imp Or.inl fun h' => ⟨h', h⟩)
      ⟨f 0, hfU (mem_range_self 0), Or.inr (mem_image_of_mem f (mem_ball_self two_pos))⟩
      ⟨x, hxU, hxv, hxD⟩
    exact hdis y ⟨hyU, hy'.2⟩ (hy.elim id fun h => hAu (hball y h hy'.2)) hy'.1
  rcases isPreconnected_iff_subset_of_disjoint.1 hApc u v hu hv (hAsub.trans hsub)
    (eq_empty_of_forall_notMem fun x hx => hdis x (hAsub hx.1) hx.2.1 hx.2.2) with h | h
  · exact key u v hu hv hsub hUv hdis h
  · exact key v u hv hu (hsub.trans (union_comm u v).subset) hUu
      (fun x hx h h' => hdis x hx h' h) h

end LowDimensionalTopology
