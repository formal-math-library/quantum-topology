/-
Extensions of isotopic diffeomorphisms are isotopic.
-/
import Canon.Lemmas.StableMappingClass.Gluing.Straighten

/-!
# Extensions of isotopic diffeomorphisms are isotopic

Two diffeomorphisms which are the identity near the boundary and isotopic relative to the boundary
are isotopic through such diffeomorphisms, so their extensions by the identity along an embedding
are isotopic.

## Main results

* `StableMappingClass.mk_extendHom_eq`: the classes of the extensions are equal.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {o' : Manifold.Orientation I' X} {e : S → X}

omit [T2Space S] in
/-- The extension of a smooth family which is the identity near the boundary, uniformly in the
parameter, is a smooth family. -/
theorem contMDiff_extendFamily (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) (K : ℝ → nearFixing o)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun w : ℝ × S => (K w.1 : S ≃ₜ S) w.2)
    (hKb : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ t, ∀ᶠ w in 𝓝 ((t, b) : ℝ × S),
      (K w.1 : S ≃ₜ S) w.2 = w.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞
      fun w : ℝ × X => extendMap e (K w.1 : S ≃ₜ S) w.2 := by
  rintro ⟨t, y⟩
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (hKb x hx t)
      obtain ⟨W', hW', hW'o, hxW'⟩ := mem_nhds_iff.1 hW
      have hCl : IsClosed (e '' W'ᶜ) :=
        (hW'o.isClosed_compl.isCompact.image hes.continuous).isClosed
      have hxC : e x ∉ e '' W'ᶜ := fun ⟨z, hz, h⟩ => hz (he h ▸ hxW')
      filter_upwards [prod_mem_nhds hV (hCl.isOpen_compl.mem_nhds hxC)] with w hw
      by_cases hwr : w.2 ∈ range e
      · obtain ⟨z, hz⟩ := hwr
        have h : (K w.1 : S ≃ₜ S) z = z :=
          hVW (show (w.1, z) ∈ V ×ˢ W from
            ⟨hw.1, hW' (by_contra fun hzW => hw.2 ⟨z, hzW, hz⟩)⟩)
        rw [← hz, extendMap_apply he, h]
      · exact extendMap_of_notMem e _ hwr
    · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hx
      have hloc := isLocalDiffeomorphAt_of_interior hes hed hx
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
          (fun w : ℝ × X => (w.1, hloc.localInverse w.2)) (t, e x) :=
        contMDiffAt_fst.prodMk (hloc.localInverse_contMDiffAt.comp (t, e x) contMDiffAt_snd)
      refine (((hes _).comp _ (hK _)).comp (t, e x) h1).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)] with w hw
      conv_lhs => rw [← hloc.localInverse_right_inv hw]
      rw [extendMap_apply he]
      rfl
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isCompact_range hes.continuous).isClosed.isOpen_compl.mem_nhds hy)] with w hw
    exact extendMap_of_notMem e _ hw

/-- **Extensions of isotopic diffeomorphisms have one class.** -/
theorem mk_extendHom_eq (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) (heo : o.Preserves o' e) {f k : nearFixing o}
    (h : Surface.SmoothIsotopicThrough (𝓡∂ 2) (Surface.diffeoGroup o (∅ : Set S))
      (f : S ≃ₜ S) (k : S ≃ₜ S)) :
    (QuotientGroup.mk (extendHom hes he hed heo f) : Surface.Mod o' (∅ : Set X)) =
      QuotientGroup.mk (extendHom hes he hed heo k) := by
  obtain ⟨K, hK, hKb, h0, h1⟩ := exists_nearFixing_isotopy h
  exact Surface.Mod.mk_eq_mk_iff.2 ⟨fun t => (extendHom hes he hed heo (K t) : X ≃ₜ X),
    fun t => (extendHom hes he hed heo (K t)).2, contMDiff_extendFamily hes he hed K hK hKb,
    by simp only [h0], by simp only [h1]⟩

end StableMappingClass
