import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PositiveConnected

/-!
# An embedded plane is positive, alone or after conjugation

A local homeomorphism of the plane preserves orientation at a point or does so after conjugation,
so an open embedding of the plane into an oriented surface is positive everywhere, or its composite
with conjugation is.

## Main results

* `Canon.SurfaceOrientation.isPositiveAt_or_conj`
* `Canon.SurfaceOrientation.nonempty_of_orientable`
-/

noncomputable section

open Set Filter Topology
open scoped ComplexConjugate

namespace Canon

/-- A local homeomorphism of the plane preserves orientation at the origin or does so after
conjugation. -/
theorem isPlaneOrientationPreservingAt_or_conj {g : OpenPartialHomeomorph ℂ ℂ}
    (h0 : (0 : ℂ) ∈ g.source) :
    IsPlaneOrientationPreservingAt g 0 ∨ IsPlaneOrientationPreservingAt (g ∘ conj) 0 := by
  let c := (Complex.orthonormalBasisOneI.repr).toHomeomorph
  let ρ : ℂ ≃ₜ ℂ := (c.trans (coordReflection 2).toHomeomorph).trans c.symm
  have key : ∀ f : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ f.source →
      IsPlaneOrientationPreservingAt f 0 ∨ IsPlaneOrientationPreservingAt (ρ ∘ f) 0 := by
    intro f hf
    rcases isOrientationPreservingAt_or_reflection
      (g := (c.symm.toOpenPartialHomeomorph.trans f).trans c.toOpenPartialHomeomorph) (p := c 0)
      ⟨⟨mem_univ _, by simpa [c] using hf⟩, mem_univ _⟩ with h | h
    · exact Or.inl h
    · exact Or.inr (HasLocalClass.congr h
        (Eventually.of_forall fun y => (c.apply_symm_apply _).symm))
  refine or_iff_not_imp_left.2 fun hg => ?_
  have h1 := (key g h0).resolve_left hg
  let f := Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph.trans g
  have hf : (0 : ℂ) ∈ f.source := ⟨mem_univ _, by simpa using h0⟩
  refine (key f hf).resolve_right fun h2 => not_isPlaneOrientationPreservingAt_conj 0 ?_
  -- both followed by the reflection would make conjugation preserve orientation
  let A := g.trans ρ.toOpenPartialHomeomorph
  have hA : (0 : ℂ) ∈ A.source := ⟨h0, mem_univ _⟩
  have hAs := isPlaneOrientationPreservingAt_symm A hA h1
  have hfA : (ρ ∘ f) 0 = A 0 := by simp [f, A]
  have hm := A.open_target.mem_nhds (A.map_source hA)
  have hb : SurfaceOrientation.plane.IsPositiveAt A.symm ((ρ ∘ f) 0) :=
    hfA.symm ▸ SurfaceOrientation.isPositiveAt_plane (A.continuousAt_symm (A.map_source hA)) hAs
  refine (SurfaceOrientation.IsPositiveAt.preserves (hb.comp h2
    (ρ.continuous.continuousAt.comp (f.continuousAt hf)) (hfA.symm ▸ hm) A.continuousOn_symm
    A.symm.injOn)).congr ?_
  filter_upwards [f.open_source.mem_nhds hf] with z hz
  exact A.left_inv ⟨hz.2, mem_univ _⟩

namespace SurfaceOrientation

variable {S : Type*} [TopologicalSpace S]

/-- A surface with an oriented atlas in Euclidean coordinates has an orientation. -/
theorem nonempty_of_orientable (h : IsOrientableManifold 2 S) :
    Nonempty (SurfaceOrientation S) := by
  obtain ⟨-, A, hA, hAA⟩ := h
  let c := Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨⟨(·.trans c.symm.toOpenPartialHomeomorph) '' A, fun x hx => ?_, ?_⟩⟩
  · obtain ⟨e, he, hxe⟩ := hA x hx
    exact ⟨_, mem_image_of_mem _ he, hxe, mem_univ _⟩
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
  have hd := hAA e he e' he' x ⟨hx.1.1, hx.2.1⟩
  rw [← c.apply_symm_apply (e x)] at hd
  refine HasLocalClass.congr hd (Eventually.of_forall fun y => ?_)
  show e' (e.symm y) = c (c.symm (e' (e.symm (c (c.symm y)))))
  rw [c.apply_symm_apply, c.apply_symm_apply]

/-- An open embedding of the plane into an oriented surface is positive everywhere, or its
composite with conjugation is. -/
theorem isPositiveAt_or_conj (o : SurfaceOrientation S) {f : ℂ → S} (hf : IsOpenEmbedding f) :
    (∀ z, o.IsPositiveAt f z) ∨ ∀ z, o.IsPositiveAt (f ∘ conj) z := by
  have hint : ∀ z, f z ∈ manifoldInterior 2 S := fun z =>
    ⟨(hf.toOpenPartialHomeomorph f).symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      ⟨by simp, trivial⟩⟩
  obtain ⟨e, he, h0⟩ := o.exists_chart _ (hint 0)
  let g := (hf.toOpenPartialHomeomorph f).trans e
  have hg : (0 : ℂ) ∈ g.source := ⟨by simp, h0⟩
  have hpos : ∀ u : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ u.source →
      ∀ k : ℂ → S, Continuous k → k 0 = f 0 → e ∘ k =ᶠ[𝓝 0] u →
      IsPlaneOrientationPreservingAt u 0 → o.IsPositiveAt k 0 := fun u hu k hk hk0 heq h => by
    refine ⟨hk0 ▸ hint 0, hk.continuousAt, fun c hc hcx => ?_⟩
    rw [hk0] at hcx
    have hu0 : u 0 = e (f 0) := hk0 ▸ heq.eq_of_nhds.symm
    let τ := e.symm.trans c
    have hτ : u 0 ∈ τ.source := by
      rw [hu0]; exact ⟨e.map_source h0, by simpa [e.left_inv h0] using hcx⟩
    have h' := ((isPositiveAt_plane (τ.continuousAt hτ)
      (hu0 ▸ o.compatible e he c hc _ ⟨h0, hcx⟩)).comp h (u.continuousAt hu)
      (τ.open_source.mem_nhds hτ) τ.continuousOn τ.injOn).preserves
    refine h'.congr ?_
    filter_upwards [heq, hk.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (hk0 ▸ h0))] with z hz hze
    show c (e.symm (u z)) = c (k z)
    rw [← hz, Function.comp_apply, e.left_inv hze]
  have hspread : ∀ k : ℂ → S, IsOpenEmbedding k → o.IsPositiveAt k 0 →
      ∀ z, o.IsPositiveAt k z := fun k hk h z =>
    h.of_isPreconnected isOpen_univ isPreconnected_univ hk.continuous.continuousOn
      hk.injective.injOn (fun w _ => by
        obtain ⟨χ, hχ⟩ : k w ∈ manifoldInterior 2 S :=
          ⟨(hk.toOpenPartialHomeomorph k).symm.trans
            Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
            ⟨by simp, trivial⟩⟩
        exact ⟨χ, hχ⟩) (mem_univ _) (mem_univ z)
  rcases isPlaneOrientationPreservingAt_or_conj hg with h | h
  · exact Or.inl (hspread f hf (hpos g hg f hf.continuous rfl
      (Eventually.of_forall fun z => rfl) h))
  · have hk : IsOpenEmbedding (f ∘ conj) := hf.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding
    exact Or.inr (hspread _ hk (hpos (Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph.trans g)
      ⟨mem_univ _, by simpa using hg⟩ _ hk.continuous (by simp)
      (Eventually.of_forall fun z => rfl) h))

end SurfaceOrientation

end Canon

end
