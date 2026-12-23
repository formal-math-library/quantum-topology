/-
Extensions of two representatives of one mapping class to a larger surface.
-/
import Canon.Surface.MappingClassGroup
import Mathlib.Topology.UnitInterval

/-!
# Isotopic extensions of isotopic representatives

A compact surface is embedded in the intersection of two pieces of a space, meeting the rest of
it only in its boundary.  Two representatives of one mapping class of the surface, extended by
the identity, are joined by an isotopy of the intersection.

## Main results

* `Surface.exists_isotopy_extension`: the isotopy.
* `Surface.extension_symm`: the inverse of an extension extends the inverse.
-/

open Set Function Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  {o : Manifold.Orientation J S}

/-- **Extensions of two representatives of one class are joined by an isotopy of the splitting
surface**, when the compact surface meets the rest of it only in its boundary. -/
theorem exists_isotopy_extension [CompactSpace S] {M : Type*} [TopologicalSpace M] [T2Space M]
    {H₁ H₂ : Set M} {e : S → M}
    (hfr : ∀ x : S, e x ∈ closure ((H₁ ∩ H₂) \ range e) → x ∈ J.boundary S)
    (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂) {f f' : diffeoGroup o (∅ : Set S)}
    (hff : (QuotientGroup.mk f : Mod o (∅ : Set S)) = QuotientGroup.mk f')
    {ψ ψ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x))
    (hψi : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y)
    (hψe' : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ' y : M) = e ((f' : S ≃ₜ S) x))
    (hψi' : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ' y = y) :
    ∃ L : C(I × ↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂)), (∀ t, Bijective fun x => L (t, x)) ∧
      (∀ x, L (0, x) = ψ x) ∧ ∀ x, L (1, x) = ψ' x := by
  obtain ⟨F, hFG, hFs, hF0, hF1⟩ := Mod.mk_eq_mk_iff.1 hff
  let e' : S → ↥(H₁ ∩ H₂) := fun x => ⟨e x, hr (mem_range_self x)⟩
  have he' : IsClosedEmbedding e' := (he.continuous.subtype_mk _).isClosedEmbedding
    fun a b hab => he.injective (congrArg Subtype.val hab)
  let L : I → ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂) := fun t => extend e' (fun x => e' (F t.1 x)) id
  have hin : ∀ t x, L t (e' x) = e' (F t.1 x) := fun t x => he'.injective.extend_apply _ _ _
  have hfix : ∀ t, ∀ y ∈ closure (range e')ᶜ, L t y = y := fun t y hy => by
    by_cases h : ∃ x, e' x = y
    · obtain ⟨x, rfl⟩ := h
      have hx : x ∈ J.boundary S := hfr x (by
        rw [closure_subtype] at hy
        refine closure_mono ?_ hy
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.2, fun ⟨w, hw⟩ => hz ⟨w, Subtype.ext hw⟩⟩)
      rw [hin, (hFG t.1).1.2 x hx]
    · exact extend_apply' _ _ _ h
  have hLc : Continuous fun p : I × ↥(H₁ ∩ H₂) => L p.1 p.2 := by
    refine continuousOn_univ.1 (?_ : ContinuousOn _ univ)
    rw [show (univ : Set (I × ↥(H₁ ∩ H₂))) =
        range (Prod.map id e') ∪ univ ×ˢ closure (range e')ᶜ from
      (eq_univ_of_forall fun p => (em (p.2 ∈ range e')).imp
        (fun ⟨x, hx⟩ => ⟨(p.1, x), Prod.ext rfl hx⟩)
        fun hx => ⟨mem_univ _, subset_closure hx⟩).symm]
    have hP := IsClosedEmbedding.id.prodMap (X := I) he'
    refine ContinuousOn.union_of_isClosed ?_
      (continuousOn_snd.congr fun p hp => hfix p.1 p.2 hp.2)
      hP.isClosed_range (isClosed_univ.prod isClosed_closure)
    rw [← image_univ, hP.isEmbedding.isInducing.continuousOn_image_iff, continuousOn_univ]
    refine (he'.continuous.comp (hFs.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).congr fun p => ?_
    exact (hin p.1 p.2).symm
  have hLb : ∀ t, Bijective (L t) := fun t => by
    refine bijective_iff_has_inverse.2 ⟨extend e' (fun x => e' ((F t.1).symm x)) id, ?_, ?_⟩ <;>
    · intro y
      by_cases h : ∃ x, e' x = y
      · obtain ⟨x, rfl⟩ := h
        simp [L, he'.injective.extend_apply]
      · simp [L, extend_apply' _ _ _ h]
  have hval : ∀ (g : diffeoGroup o (∅ : Set S)) (χ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)),
      (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (χ y : M) = e ((g : S ≃ₜ S) x)) →
      (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → χ y = y) →
      ∀ t, F t.1 = g → ∀ y, L t y = χ y := by
    intro g χ hg hi t ht y
    by_cases h : ∃ x, e' x = y
    · obtain ⟨x, rfl⟩ := h
      rw [hin, ht]
      exact Subtype.ext (hg (e' x) x rfl).symm
    · rw [hi y fun ⟨x, hx⟩ => h ⟨x, Subtype.ext hx⟩]
      exact extend_apply' _ _ _ h
  exact ⟨⟨_, hLc⟩, hLb, hval f ψ hψe hψi 0 hF0, hval f' ψ' hψe' hψi' 1 hF1⟩

/-- The inverse of an extension by the identity extends the inverse. -/
theorem extension_symm {M : Type*} [TopologicalSpace M] {H₁ H₂ : Set M} {e : S → M}
    (hr : range e ⊆ H₁ ∩ H₂) {f : diffeoGroup o (∅ : Set S)} {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x))
    (hψi : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y) :
    (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x →
        (ψ.symm y : M) = e (((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) x)) ∧
      ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ.symm y = y := by
  refine ⟨fun y x hy => ?_, fun y hy => ψ.symm_apply_eq.2 (hψi y hy).symm⟩
  let y' : ↥(H₁ ∩ H₂) := ⟨e ((f : S ≃ₜ S).symm x), hr (mem_range_self _)⟩
  have h : ψ y' = y := Subtype.ext (by
    rw [hψe y' _ rfl, Homeomorph.apply_symm_apply, hy])
  rw [← h, Homeomorph.symm_apply_apply]
  rfl

end Surface
