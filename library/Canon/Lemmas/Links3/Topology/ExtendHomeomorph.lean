/-
Homeomorphisms of a chart with compact support extend to the whole space.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Homeomorphisms with compact support

* `Published3.Links.isHomeomorph_of_eqOn_compl`: a continuous bijection of a locally compact
  Hausdorff space which is the identity off a compact set is a homeomorphism.
* `Published3.Links.exists_homeomorph_extend`: a homeomorphism with compact support of an open
  part of a Hausdorff space extends to the space by the identity.
* `Published3.Links.exists_homeomorph_graph`: a homeomorphism with compact support carries the
  zero section of `X × E` to the graph of a function with compact support.
-/

open Set Topology Filter

namespace Published3.Links

section Extend

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- A continuous bijection which is the identity off a compact set is a homeomorphism. -/
theorem isHomeomorph_of_eqOn_compl [T2Space X] [LocallyCompactSpace X] {f : X → X}
    (hf : Continuous f) (hb : Function.Bijective f) {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∉ K, f x = x) : IsHomeomorph f := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hf, ?_, hb⟩
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hf, ?_⟩).isClosedMap
  refine tendsto_id.congr' ?_
  filter_upwards [hK.compl_mem_cocompact] with x hx using (h x hx).symm

/-- A homeomorphism of the domain of an open embedding into a Hausdorff space which is the
identity off a compact set extends to a homeomorphism of the whole space which is the identity off
the image of this set. -/
theorem exists_homeomorph_extend [T2Space M] {e : X → M} (he : IsOpenEmbedding e) (f : X ≃ₜ X)
    {K : Set X} (hK : IsCompact K) (h : ∀ x ∉ K, f x = x) :
    ∃ F : M ≃ₜ M, (∀ x, F (e x) = e (f x)) ∧ ∀ p ∉ e '' K, F p = p := by
  have key : ∀ g : X ≃ₜ X, (∀ x ∉ K, g x = x) →
      Continuous (Function.extend e (e ∘ g) id) ∧
        ∀ p ∉ e '' K, Function.extend e (e ∘ g) id p = p := by
    intro g hg
    have hoff : ∀ p ∉ e '' K, Function.extend e (e ∘ g) id p = p := by
      intro p hp
      by_cases hr : ∃ x, e x = p
      · obtain ⟨x, rfl⟩ := hr
        rw [he.injective.extend_apply]
        exact congrArg e (hg x fun hx => hp ⟨x, hx, rfl⟩)
      · exact Function.extend_apply' _ _ _ hr
    refine ⟨continuous_iff_continuousAt.2 fun p => ?_, hoff⟩
    by_cases hr : p ∈ range e
    · obtain ⟨x, rfl⟩ := hr
      rw [← he.continuousAt_iff, Function.extend_comp he.injective]
      exact (he.continuous.comp g.continuous).continuousAt
    · refine continuousAt_id.congr ?_
      have hp : (e '' K)ᶜ ∈ 𝓝 p := (hK.image he.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩
      filter_upwards [hp] with q hq using (hoff q hq).symm
  have hinv : ∀ x ∉ K, f.symm x = x := fun x hx => f.symm_apply_eq.2 (h x hx).symm
  have inv : ∀ (g g' : X ≃ₜ X), (∀ x, g' (g x) = x) → Function.LeftInverse
      (Function.extend e (e ∘ g') id) (Function.extend e (e ∘ g) id) := by
    intro g g' hg p
    by_cases hr : ∃ x, e x = p
    · obtain ⟨x, rfl⟩ := hr
      simp [he.injective.extend_apply, hg]
    · rw [Function.extend_apply' _ _ _ hr]
      exact Function.extend_apply' _ _ _ hr
  exact ⟨{ toFun := Function.extend e (e ∘ f) id
           invFun := Function.extend e (e ∘ f.symm) id
           left_inv := inv f f.symm f.symm_apply_apply
           right_inv := inv f.symm f f.apply_symm_apply
           continuous_toFun := (key f h).1
           continuous_invFun := (key f.symm hinv).1 },
    fun x => he.injective.extend_apply _ _ x, (key f h).2⟩

end Extend

/-- A homeomorphism with compact support pushes the zero section of `X × E` to the graph of a
continuous function with compact support. -/
theorem exists_homeomorph_graph {X E : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : X → E} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ (f : X × E ≃ₜ X × E) (K : Set (X × E)), IsCompact K ∧ (∀ p ∉ K, f p = p) ∧
      ∀ x, f (x, 0) = (x, φ x) := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.proper_real E
  obtain ⟨b, hb⟩ := hs.exists_bound_of_continuous hφ
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖φ x‖ ≤ c :=
    ⟨max b 0, le_max_right _ _, fun x => (hb x).trans (le_max_left _ _)⟩
  have hc1 : 0 < c + 1 := by linarith
  let χ : E → ℝ := fun w => max 0 (1 - ‖w‖ / (c + 1))
  have hχc : Continuous χ := by fun_prop
  have hχ : ∀ v w, |χ v - χ w| ≤ ‖v - w‖ / (c + 1) := fun v w => by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hc1, norm_sub_rev]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le w v) hc1.le
  let f : X × E → X × E := fun p => (p.1, p.2 + χ p.2 • φ p.1)
  have happ : ∀ x, ApproximatesLinearOn (fun w => w + χ w • φ x)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ ⟨c / (c + 1), by positivity⟩ := by
    intro x v _ w _
    have : v + χ v • φ x - (w + χ w • φ x) - (v - w) = (χ v - χ w) • φ x := by
      rw [sub_smul]; abel
    show ‖v + χ v • φ x - (w + χ w • φ x) - (v - w)‖ ≤ c / (c + 1) * ‖v - w‖
    rw [this, norm_smul]
    refine (mul_le_mul (hχ v w) (hc x) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have hlt : Subsingleton E ∨ (⟨c / (c + 1), by positivity⟩ : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · refine Or.inr (NNReal.coe_lt_coe.1 ?_)
      show c / (c + 1) < ‖ContinuousLinearMap.id ℝ E‖⁻¹
      rw [ContinuousLinearMap.norm_id, inv_one, div_lt_one hc1]
      linarith
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨x, v⟩ ⟨y, w⟩ h
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      exact congrArg _ ((happ x).injOn hlt (mem_univ _) (mem_univ _) h)
    · rintro ⟨x, v⟩
      obtain ⟨w, hw⟩ := (happ x).surjective hlt v
      exact ⟨(x, w), congrArg _ hw⟩
  have hcont : Continuous f := by fun_prop
  have hK : IsCompact (tsupport φ ×ˢ Metric.closedBall (0 : E) (c + 1)) :=
    hs.isCompact.prod (isCompact_closedBall _ _)
  have hoff : ∀ p ∉ tsupport φ ×ˢ Metric.closedBall (0 : E) (c + 1), f p = p := by
    rintro ⟨x, w⟩ hp
    refine Prod.ext rfl ?_
    show w + χ w • φ x = w
    by_cases hx : x ∈ tsupport φ
    · have hw : c + 1 < ‖w‖ := by
        by_contra hw
        exact hp ⟨hx, mem_closedBall_zero_iff.2 (not_lt.1 hw)⟩
      have : χ w = 0 := max_eq_left (by rw [sub_nonpos, one_le_div hc1]; exact hw.le)
      rw [this, zero_smul, add_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero]
  refine ⟨(isHomeomorph_of_eqOn_compl hcont hbij hK hoff).homeomorph f, _, hK, hoff, fun x => ?_⟩
  refine Prod.ext rfl ?_
  show 0 + χ 0 • φ x = φ x
  simp [χ]

end Published3.Links
