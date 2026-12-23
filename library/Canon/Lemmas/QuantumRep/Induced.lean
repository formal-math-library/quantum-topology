/-
Mapping classes act on the operator space of a coloured surface.
-/
import Canon.Lemmas.QuantumRep.Invariance
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.ModuleLift

/-!
# The action of a mapping class on the operator space

Let `f` be a diffeomorphism of the marked surface `(S, P)`.  The map `f × id` of the thickened
punctured surface induces a linear automorphism of its skein module.  When `f` preserves the
colours of the marked points this automorphism preserves the relations of the operator space,
and it depends only on the mapping class of `f`.  So a mapping class preserving the colours acts
on the operator space, and its action is the unique linear automorphism which sends the class of
every framed link to the class of its image under `f × id`.

## Main results

* `QuantumRep.exists_shadow_eq_image`: the image of a framed link under `f × id` is a framed
  link.
* `QuantumRep.exists_skeinEquiv`: the linear automorphism of the skein module induced by
  `f × id`.
* `QuantumRep.skeinMap_eq_of_smoothIsotopicThrough`: isotopic diffeomorphisms induce the same
  map.
* `QuantumRep.span_range_operatorSpace_mk`: the classes of framed links span the operator space.
* `QuantumRep.existsUnique_linearEquiv_operatorSpace`: the action of a mapping class.
-/

open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- The map `(f × id)⁻¹` of the thickened punctured surface preserves the product orientation
when `f` is a diffeomorphism preserving the orientation of the surface. -/
theorem preserves_thickenedHomeo_symm {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) :
    (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
      (thickenedHomeo f hf.2).symm :=
  Manifold.Orientation.Preserves.of_inverse
    (preserves_thickenedHomeo o f hf.2 hf.1.1.1 hf.1.1.2.2)
    (thickenedHomeo f hf.2).apply_symm_apply
    ((contMDiff_thickenedHomeo f hf.2 hf.1.1.1).mdifferentiable (by simp))
    ((contMDiff_thickenedHomeo_symm f hf.2 hf.1.1.2.1).mdifferentiable (by simp))

/-- The image of a framed link of the thickened punctured surface under `f × id`, for a
diffeomorphism `f` of the marked surface, is a framed link. -/
theorem exists_shadow_eq_image {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map f id '' shadow L :=
  ⟨L.map (thickenedHomeo f hf.2), (shadow_eq_image_iff f hf.2 L _).2
    (Skein.FramedLink.coe_map (contMDiff_thickenedHomeo f hf.2 hf.1.1.1)
      (thickenedHomeo f hf.2).injective (preserves_thickenedHomeo o f hf.2 hf.1.1.1 hf.1.1.2.2)
      L)⟩

/-- The homomorphism of the skein module of the thickened punctured surface induced by `f × id`
sends the class of a framed link to the class of its image. -/
theorem skeinMap_mk {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) (A : ℂˣ)
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (h : shadow L' = Prod.map f id '' shadow L) :
    Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P))) (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
        (thickenedHomeo f hf.2) (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L) =
      Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L' :=
  Skein.SkeinModule.map_mk_of_coe_eq (contMDiff_thickenedHomeo f hf.2 hf.1.1.1)
    (thickenedHomeo f hf.2).injective (preserves_thickenedHomeo o f hf.2 hf.1.1.1 hf.1.1.2.2)
    ((shadow_eq_image_iff f hf.2 L L').1 h)

/-- The map `f × id` of the thickened punctured surface, for a diffeomorphism `f` of the marked
surface, induces a linear automorphism of the skein module, which sends the class of a framed
link to the class of its image. -/
theorem exists_skeinEquiv {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) (A : ℂˣ) :
    ∃ T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ≃ₗ[ℂ]
        Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A,
      (T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
        Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A) =
        Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P))) (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
          (thickenedHomeo f hf.2) := by
  have h1 := contMDiff_thickenedHomeo f hf.2 hf.1.1.1
  have h2 := contMDiff_thickenedHomeo_symm f hf.2 hf.1.1.2.1
  have h3 := preserves_thickenedHomeo o f hf.2 hf.1.1.1 hf.1.1.2.2
  have h4 := preserves_thickenedHomeo_symm hf
  exact ⟨LinearEquiv.ofLinearMap
    (Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P))) (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
      (thickenedHomeo f hf.2))
    (Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P))) (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
      (thickenedHomeo f hf.2).symm)
    (Skein.SkeinModule.map_comp_map_of_leftInverse h1 (thickenedHomeo f hf.2).injective h3 h2
      (thickenedHomeo f hf.2).symm.injective h4 (thickenedHomeo f hf.2).apply_symm_apply)
    (Skein.SkeinModule.map_comp_map_of_leftInverse h2 (thickenedHomeo f hf.2).symm.injective h4 h1
      (thickenedHomeo f hf.2).injective h3 (thickenedHomeo f hf.2).symm_apply_apply), rfl⟩

/-- Diffeomorphisms of the marked surface that are smoothly isotopic through such
diffeomorphisms induce the same homomorphism of the skein module of the thickened punctured
surface. -/
theorem skeinMap_eq_of_smoothIsotopicThrough {f g : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P)
    (hg : g ∈ Surface.diffeoGroup o P)
    (h : Surface.SmoothIsotopicThrough I (Surface.diffeoGroup o P) f g) (A : ℂˣ) :
    Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P))) (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
        (thickenedHomeo f hf.2) =
      Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P))) (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
        (thickenedHomeo g hg.2) := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  exact Skein.SkeinModule.map_eq_of_family
    (G := fun u => (thickenedHomeo (F u) (hF u).2 : punctured P × ℝ → punctured P × ℝ))
    (contMDiff_thickenedHomeo_family F (fun t => (hF t).2) hs)
    (fun u _ => (thickenedHomeo (F u) (hF u).2).injective)
    (fun u _ => preserves_thickenedHomeo o (F u) (hF u).2 (hF u).1.1.1 (hF u).1.1.2.2)

variable (o P) in
/-- The classes of framed links span the operator space. -/
theorem span_range_operatorSpace_mk (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ)
    (d : S → ℕ) : Submodule.span ℂ (Set.range (OperatorSpace.mk o P A c d)) = ⊤ := by
  have h := Skein.SkeinModule.span_range_mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
  have h2 : Set.range (OperatorSpace.mk o P A c d) =
      (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d).mkQ ''
        Set.range (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A) := by
    rw [← Set.range_comp]
    rfl
  rw [h2]
  change Submodule.span ℂ ((relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d).mkQ '' _) = ⊤
  rw [← Submodule.map_span, h, Submodule.map_top, Submodule.range_mkQ]

/-- Two linear automorphisms of the operator space that agree on the classes of framed links
are equal. -/
theorem linearEquiv_operatorSpace_ext {A : ℂˣ} {c : ConnectedComponents (I.boundary S) → ℕ}
    {d : S → ℕ} {T T' : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d}
    (h : ∀ L, T (OperatorSpace.mk o P A c d L) = T' (OperatorSpace.mk o P A c d L)) :
    T = T' := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range (span_range_operatorSpace_mk o P A c d)
  exact h

/-- **The action of a mapping class on the operator space.**  Let `φ` be a mapping class of the
marked surface all of whose representatives preserve the colours `d` of the marked points.
There is exactly one linear automorphism of the operator space which, for every representative
`f` of `φ`, sends the class of every framed link to the class of its image under `f × id`. -/
theorem existsUnique_linearEquiv_operatorSpace (o : Manifold.Orientation I S) (P : Set S)
    (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    ∃! T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
      ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
          T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L' := by
  obtain ⟨f₀, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨T₀, hT₀⟩ := exists_skeinEquiv f₀.2 A
  have hT₀mk : ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map (f₀ : S ≃ₜ S) id '' shadow L →
        T₀ (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L) =
          Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L' := by
    intro L L' h
    have h2 := skeinMap_mk f₀.2 A h
    rw [← hT₀] at h2
    exact h2
  have hrel := map_relations_eq c d (f₀ : S ≃ₜ S) f₀.2 (hφ f₀ rfl) T₀
    (fun g hg L => exists_shadow_eq_image hg L) hT₀mk
  refine ⟨Submodule.Quotient.equiv (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d) (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d) T₀ hrel,
    fun f hf L L' h => ?_, fun T' hT' => ?_⟩
  · have hiso : Surface.SmoothIsotopicThrough I (Surface.diffeoGroup o P) (f₀ : S ≃ₜ S) f :=
      Surface.Mod.mk_eq_mk_iff.1 hf.symm
    have hmap := skeinMap_eq_of_smoothIsotopicThrough f₀.2 f.2 hiso A
    have h2 := skeinMap_mk f.2 A h
    rw [← hmap, ← hT₀] at h2
    change Submodule.Quotient.mk (T₀ (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L)) =
      Submodule.Quotient.mk (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L')
    exact congrArg _ h2
  · refine linearEquiv_operatorSpace_ext fun L => ?_
    obtain ⟨L', hL'⟩ := exists_shadow_eq_image f₀.2 L
    rw [hT' f₀ rfl L L' hL']
    change _ = Submodule.Quotient.mk (T₀ (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L))
    rw [hT₀mk L L' hL']
    rfl

end QuantumRep
