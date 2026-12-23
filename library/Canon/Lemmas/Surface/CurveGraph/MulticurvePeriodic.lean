/-
A preserved multicurve gives a periodic vertex of the curve graph.
-/
import Canon.Surface.NielsenThurstonTypes
import Canon.Lemmas.Surface.Curve

/-!
# Preserved multicurves and periodic classes

An isotopy of the union of a multicurve onto the union of another carries each curve onto one
curve, so a homeomorphism preserving a multicurve up to isotopy permutes finitely many classes of
curves, and some power fixes one of them.

* `Surface.IsEssentialMulticurve.exists_pow_fixed`: the periodic class.
-/

open Set Function Topology

namespace Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {𝒞 : Set (Set S)}

/-- A connected set in the union of a multicurve is in one of its curves. -/
theorem IsEssentialMulticurve.exists_subset (h𝒞 : IsEssentialMulticurve 𝒞) {A : Set S}
    (hA : IsPreconnected A) (hAne : A.Nonempty) (hsub : A ⊆ ⋃₀ 𝒞) : ∃ D ∈ 𝒞, A ⊆ D := by
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨D, hD, hxD⟩ := hsub hx
  have hcl : ∀ C ∈ 𝒞, IsClosed C := fun C hC => (h𝒞.2.2.1 C hC).1.isCompact.isClosed
  refine ⟨D, hD, (isPreconnected_iff_subset_of_disjoint_closed.1 hA D (⋃₀ (𝒞 \ {D}))
    (hcl D hD) (sUnion_eq_biUnion ▸ (h𝒞.2.1.sdiff).isClosed_biUnion fun C hC => hcl C hC.1)
    (hsub.trans ?_) ?_).resolve_right fun h => ?_⟩
  · rintro y ⟨C, hC, hy⟩
    rcases eq_or_ne C D with rfl | hne
    exacts [Or.inl hy, Or.inr ⟨C, ⟨hC, hne⟩, hy⟩]
  · rw [← subset_empty_iff]
    rintro y ⟨-, hyD, C, ⟨hC, hne⟩, hyC⟩
    exact Set.disjoint_left.1 (h𝒞.2.2.2 hC hD hne).1 hyC hyD
  · obtain ⟨C, ⟨hC, hne⟩, hxC⟩ := h hx
    exact Set.disjoint_left.1 (h𝒞.2.2.2 hC hD hne).1 hxC hxD

/-- Each curve of the image of a preserved multicurve is isotopic to a curve of the multicurve. -/
theorem IsEssentialMulticurve.exists_isotopicB (h𝒞 : IsEssentialMulticurve 𝒞) (e : S ≃ₜ S)
    (hiso : IsotopicB (e '' ⋃₀ 𝒞) (⋃₀ 𝒞)) {C : Set S} (hC : C ∈ 𝒞) :
    ∃ D ∈ 𝒞, IsotopicB (e '' C) D := by
  obtain ⟨F, hF, hemb, hF0, hF1⟩ := hiso
  set F₁ : e '' ⋃₀ 𝒞 → S := fun x => F (1, x) with hF₁
  have hF₁c : Continuous F₁ := (hemb 1).continuous
  have hsub : ∀ {C : Set S}, C ∈ 𝒞 → e '' C ⊆ e '' ⋃₀ 𝒞 := fun hC =>
    image_mono (subset_sUnion_of_mem hC)
  set P : Set S → Set S := fun C => F₁ '' (Subtype.val ⁻¹' (e '' C)) with hP
  have hPpre : ∀ {C : Set S}, C ∈ 𝒞 → IsPreconnected (Subtype.val ⁻¹' (e '' C) :
      Set (e '' ⋃₀ 𝒞)) := fun {C} hC => by
    rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 (hsub hC)]
    exact (h𝒞.2.2.1 C hC).1.isConnected.isPreconnected.image _ e.continuous.continuousOn
  have hPne : ∀ {C : Set S}, C ∈ 𝒞 → (P C).Nonempty := fun {C} hC =>
    let ⟨x, hx⟩ := (h𝒞.2.2.1 C hC).1.isConnected.nonempty
    ⟨_, ⟨⟨e x, hsub hC (mem_image_of_mem e hx)⟩, mem_image_of_mem e hx, rfl⟩⟩
  obtain ⟨D, hD, hCD⟩ := h𝒞.exists_subset ((hPpre hC).image _ hF₁c.continuousOn) (hPne hC)
    fun y hy => hF1.subset (image_subset_range _ _ hy)
  -- the curve is carried onto `D`
  have honto : D ⊆ P C := by
    intro y hy
    obtain ⟨x, hx⟩ := hF1.symm.subset (mem_sUnion_of_mem hy hD)
    -- the points carried into `D` form a connected set
    have hpre : IsPreconnected (F₁ ⁻¹' D) := by
      rw [← (hemb 1).isInducing.isPreconnected_image, image_preimage_eq_inter_range, hF1,
        inter_eq_left.2 (subset_sUnion_of_mem hD)]
      exact (h𝒞.2.2.1 D hD).1.isConnected.isPreconnected
    obtain ⟨C', hC', hsub'⟩ := h𝒞.exists_subset
      ((hpre.image _ continuous_subtype_val.continuousOn).image _ e.symm.continuous.continuousOn)
      ⟨e.symm x, x, ⟨x, show F₁ x ∈ D from hx.symm ▸ hy, rfl⟩, rfl⟩ (by
        rintro _ ⟨_, ⟨⟨_, z, hz, rfl⟩, -, rfl⟩, rfl⟩
        simpa using hz)
    obtain ⟨z, hz⟩ := (h𝒞.2.2.1 C hC).1.isConnected.nonempty
    have hzD : (⟨e z, hsub hC (mem_image_of_mem e hz)⟩ : e '' ⋃₀ 𝒞) ∈ F₁ ⁻¹' D :=
      hCD (mem_image_of_mem _ (mem_image_of_mem e hz))
    obtain rfl : C' = C := by
      by_contra hne
      exact Set.disjoint_left.1 (h𝒞.2.2.2 hC' hC hne).1
        (hsub' ⟨_, ⟨_, hzD, rfl⟩, e.symm_apply_apply z⟩) hz
    refine ⟨x, ⟨e.symm x, hsub' ⟨_, ⟨x, show F₁ x ∈ D from hx.symm ▸ hy, rfl⟩, rfl⟩,
      e.apply_symm_apply _⟩, hx⟩
  refine ⟨D, hD, fun z => F (z.1, ⟨z.2.1, hsub hC z.2.2⟩), by fun_prop,
    fun t => (hemb t).comp (IsEmbedding.inclusion (hsub hC)), fun x => hF0 _, ?_⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact hCD ⟨⟨x.1, hsub hC x.2⟩, x.2, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := honto hy
    exact ⟨⟨x.1, hx⟩, rfl⟩

/-- **A preserved multicurve gives a periodic class.** -/
theorem IsEssentialMulticurve.exists_pow_fixed (h𝒞 : IsEssentialMulticurve 𝒞) (e : S ≃ₜ S)
    (hiso : IsotopicB (e '' ⋃₀ 𝒞) (⋃₀ 𝒞)) :
    ∃ (v : EssentialCurveClass S) (m : ℕ), 1 ≤ m ∧ (curveGraphMap S e ^ m) v = v := by
  have := h𝒞.2.1.to_subtype
  set cl : 𝒞 → EssentialCurveClass S := fun C =>
    EssentialCurveClass.mk C.1 (h𝒞.2.2.1 C.1 C.2) with hcl
  have hmaps : MapsTo (curveGraphMap S e) (range cl) (range cl) := by
    rintro _ ⟨C, rfl⟩
    obtain ⟨D, hD, hCD⟩ := h𝒞.exists_isotopicB e hiso C.2
    exact ⟨⟨D, hD⟩, (Subtype.ext (Quot.sound (r := fun A B : {C : Set S // IsMulticurve C} =>
      IsotopicB (A : Set S) B) (a := ⟨_, ((h𝒞.2.2.1 C.1 C.2).image e).isMulticurve⟩)
        (b := ⟨D, (h𝒞.2.2.1 D hD).isMulticurve⟩) hCD)).symm⟩
  obtain ⟨C₀, hC₀⟩ := h𝒞.1
  have hiter : ∀ k : ℕ, (curveGraphMap S e ^ k) (cl ⟨C₀, hC₀⟩) ∈ range cl := fun k => by
    induction k with
    | zero => exact mem_range_self _
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply]
      exact hmaps ih
  obtain ⟨a, -, b, -, hab, heq⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo
    (f := fun k : ℕ => (curveGraphMap S e ^ k) (cl ⟨C₀, hC₀⟩)) (fun k _ => hiter k)
    (finite_range cl)
  refine ⟨cl ⟨C₀, hC₀⟩, b - a, Nat.le_sub_of_add_le (by omega), ?_⟩
  refine (curveGraphMap S e ^ a).injective ?_
  rw [← RelIso.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le]
  exact heq.symm

end Surface
