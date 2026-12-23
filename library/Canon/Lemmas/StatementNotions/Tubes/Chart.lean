/-
Charts about compact sets and homeomorphisms carried by them.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Charts about compact sets

A map that is smooth near a compact set, injective on it and has bijective differentials there is
a chart of a neighbourhood of the set, and a homeomorphism of compact support in a chart is carried
to one of the whole space.

## Main results

* `StatementNotions.Tubes.exists_chart_nhdsSet`
* `StatementNotions.Tubes.exists_homeomorph_carried_chart`
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace StatementNotions.Tubes

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Having a bijective differential is open. -/
theorem eventually_bijective_fderiv {f : X → Y} {x : X} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hx : Bijective (fderiv ℝ f x)) : ∀ᶠ y in 𝓝 x, Bijective (fderiv ℝ f y) := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L : X ≃L[ℝ] Y :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hx).toContinuousLinearEquiv
  have hc : ContinuousAt (fderiv ℝ f) x :=
    (hf.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
  filter_upwards [hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L, rfl⟩)] with y hy
  obtain ⟨e, he⟩ := hy
  rw [← he]
  exact e.bijective

/-- **A chart about a compact set.** -/
theorem exists_chart_nhdsSet {f : X → Y} {A : Set X} {O : Set X} (hA : IsCompact A)
    (hf : ∀ᶠ x in 𝓝ˢ A, ContDiffAt ℝ ∞ f x) (hb : ∀ x ∈ A, Bijective (fderiv ℝ f x))
    (hi : InjOn f A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ W : Set X, IsOpen W ∧ A ⊆ W ∧ W ⊆ O ∧ InjOn f W ∧ IsOpen (f '' W) ∧ ContDiffOn ℝ ∞ f W ∧
      ContDiffOn ℝ ∞ (invFunOn f W) (f '' W) ∧ ∀ x ∈ W, Bijective (fderiv ℝ f x) := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hev : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := fun x hx =>
    eventually_nhdsSet_iff_forall.1 hf x hx
  obtain ⟨t, ht, hit⟩ := hi.exists_mem_nhdsSet hA
    (fun x hx => (hev x hx).self_of_nhds.continuousAt) fun x hx => by
      let L : X ≃L[ℝ] Y :=
        (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap (hb x hx)).toContinuousLinearEquiv
      have hd : HasFDerivAt f (L : X →L[ℝ] Y) x :=
        ((hev x hx).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      let e := (hev x hx).self_of_nhds.toOpenPartialHomeomorph f hd (by simp)
      exact ⟨e.source, e.open_source.mem_nhds
        ((hev x hx).self_of_nhds.mem_toOpenPartialHomeomorph_source hd (by simp)), e.injOn⟩
  obtain ⟨W, hW, hAW, hWp⟩ := eventually_nhdsSet_iff_exists.1
    ((hf.and (eventually_nhdsSet_iff_forall.2 fun x hx =>
      eventually_bijective_fderiv (hev x hx) (hb x hx))).and
      ((show ∀ᶠ y in 𝓝ˢ A, y ∈ t from ht).and (hO.mem_nhdsSet.2 hAO : ∀ᶠ y in 𝓝ˢ A, y ∈ O)))
  have hs : ContDiffOn ℝ ∞ f W := fun x hx => (hWp x hx).1.1.contDiffWithinAt
  have hinj : InjOn f W := hit.mono fun x hx => (hWp x hx).2.1
  have : Nonempty X := ⟨0⟩
  have hinv : ∀ x ∈ W, map f (𝓝 x) = 𝓝 (f x) ∧ ContDiffAt ℝ ∞ (invFunOn f W) (f x) := fun x hx => by
    obtain ⟨⟨hfx, hbx⟩, -⟩ := hWp x hx
    let L : X ≃L[ℝ] Y :=
      (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbx).toContinuousLinearEquiv
    have hd : HasFDerivAt f (L : X →L[ℝ] Y) x := (hfx.differentiableAt (by simp)).hasFDerivAt
    have hst := hfx.hasStrictFDerivAt' hd (by simp)
    refine ⟨hst.map_nhds_eq_of_equiv, (hfx.to_localInverse hd (by simp)).congr_of_eventuallyEq ?_⟩
    rw [← hst.map_nhds_eq_of_equiv]
    refine eventually_map.2 ?_
    filter_upwards [hst.eventually_left_inverse, hW.mem_nhds hx] with z hz hz'
    exact (hinj.leftInvOn_invFunOn hz').trans hz.symm
  refine ⟨W, hW, hAW, fun x hx => (hWp x hx).2.2, hinj, isOpen_iff_mem_nhds.2 ?_, hs, ?_,
    fun x hx => (hWp x hx).1.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← (hinv x hx).1]
    exact image_mem_map (hW.mem_nhds hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact (hinv x hx).2.contDiffWithinAt

/-- **A homeomorphism of compact support in a chart is carried to the whole space.** -/
theorem exists_homeomorph_carried_chart {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] [Nonempty A] {C : A → B} {W S : Set A} (hC : ContinuousOn C W)
    (hi : InjOn C W) (ho : IsOpen (C '' W)) (hinv : ContinuousOn (invFunOn C W) (C '' W))
    (hS : IsCompact S) (hSW : S ⊆ W) (Λ : A ≃ₜ A) (hΛ : ∀ x ∉ S, Λ x = x) :
    ∃ H : B ≃ₜ B, (∀ x ∈ W, H (C x) = C (Λ x)) ∧ ∀ y ∉ C '' S, H y = y := by
  classical
  let T (Λ : A ≃ₜ A) (y : B) : B := if y ∈ C '' W then C (Λ (invFunOn C W y)) else y
  have hmaps : ∀ Λ : A ≃ₜ A, (∀ x ∉ S, Λ x = x) → MapsTo Λ W W := fun Λ hΛ x hx => by
    by_contra h
    have h' : Λ x = x := Λ.injective (hΛ _ fun hm => h (hSW hm))
    exact h (h'.symm ▸ hx)
  have happly : ∀ (Λ : A ≃ₜ A), ∀ x ∈ W, T Λ (C x) = C (Λ x) := fun Λ x hx => by
    simp only [T, if_pos (mem_image_of_mem C hx), hi.leftInvOn_invFunOn hx]
  have hfix : ∀ Λ : A ≃ₜ A, (∀ x ∉ S, Λ x = x) → ∀ y ∉ C '' S, T Λ y = y := fun Λ hΛ y hy => by
    by_cases h : y ∈ C '' W
    · obtain ⟨x, hx, rfl⟩ := h
      rw [happly Λ x hx, hΛ x fun hm => hy (mem_image_of_mem C hm)]
    · exact if_neg h
  have hcont : ∀ Λ : A ≃ₜ A, (∀ x ∉ S, Λ x = x) → Continuous (T Λ) := fun Λ hΛ =>
    continuous_iff_continuousAt.2 fun y => by
      by_cases h : y ∈ C '' W
      · refine (((hC.comp (Λ.continuous.comp_continuousOn hinv)
          fun z hz => hmaps Λ hΛ (invFunOn_mem hz)).congr fun z hz => ?_).continuousAt
            (ho.mem_nhds h))
        exact if_pos hz
      · refine continuousAt_id.congr (Filter.eventuallyEq_of_mem
          ((hS.image_of_continuousOn (hC.mono hSW)).isClosed.isOpen_compl.mem_nhds
            fun hm => h (image_mono hSW hm)) fun z hz => (hfix Λ hΛ z hz).symm)
  have hΛ' : ∀ x ∉ S, Λ.symm x = x := fun x hx => by
    conv_lhs => rw [← hΛ x hx, Λ.symm_apply_apply]
  have hleft : ∀ (Λ : A ≃ₜ A), (∀ x ∉ S, Λ x = x) → ∀ y, T Λ.symm (T Λ y) = y := fun Λ hΛ y => by
    by_cases h : y ∈ C '' W
    · obtain ⟨x, hx, rfl⟩ := h
      rw [happly Λ x hx, happly Λ.symm _ (hmaps Λ hΛ hx), Λ.symm_apply_apply]
    · simp only [T, if_neg h]
  exact ⟨{ toFun := T Λ
           invFun := T Λ.symm
           left_inv := hleft Λ hΛ
           right_inv := fun y => by simpa using hleft Λ.symm hΛ' y
           continuous_toFun := hcont Λ hΛ
           continuous_invFun := hcont Λ.symm hΛ' }, happly Λ, hfix Λ hΛ⟩

end StatementNotions.Tubes

end
