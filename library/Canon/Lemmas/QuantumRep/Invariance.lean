/-
The relations of the operator space are preserved by diffeomorphisms of the marked surface.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Invariance of the radical and of the peripheral relations

A diffeomorphism `g` of oriented manifolds carries framed links to framed links.  Let `T` be a
linear map between the skein modules which sends the class of every framed link to the class of
its image.  This file shows that `T` maps the radical into the radical and, when `g` is the map
`f × id` of a thickened punctured surface for a diffeomorphism `f` of the marked surface that
preserves the colours, that `T` maps the peripheral relations into themselves.  Hence `T`
preserves the submodule `QuantumRep.relations` and descends to the operator space.

The map `T` enters through its values on classes of framed links only, so the results apply to
any construction of the push-forward of skeins.
-/

open scoped Manifold ContDiff

namespace QuantumRep

section Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- A linear map of skein modules that sends the class of every framed link to the class of its
image under an orientation-preserving diffeomorphism `g` maps the radical into the radical:
an embedding of the target into `ℝ³` composed with `g` is an embedding of the source. -/
theorem map_radical_le {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'} {A : ℂˣ}
    (g : M ≃ₜ M') (hg : ContMDiff I I ∞ g) (hgo : o.Preserves o' g)
    (T : Skein.SkeinModule o ℂ A →ₗ[ℂ] Skein.SkeinModule o' ℂ A)
    (hex : ∀ L : Skein.FramedLink I M, ∃ L' : Skein.FramedLink I M',
      (L' : Set M') = g '' (L : Set M))
    (hT : ∀ (L : Skein.FramedLink I M) (L' : Skein.FramedLink I M'),
      (L' : Set M') = g '' (L : Set M) →
        T (Skein.SkeinModule.mk o ℂ A L) = Skein.SkeinModule.mk o' ℂ A L') :
    (radical o A).map T ≤ radical o' A := by
  rw [radical, Submodule.map_span_le]
  rintro x ⟨n, a, L, rfl, hx⟩
  choose L₂ hL₂ using fun i => hex (L i)
  have hTx : T (∑ i, a i • Skein.SkeinModule.mk o ℂ A (L i)) =
      ∑ i, a i • Skein.SkeinModule.mk o' ℂ A (L₂ i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT (L i) (L₂ i) (hL₂ i)]
  rw [hTx]
  refine Submodule.subset_span
    ⟨n, a, L₂, rfl, fun j m K L' N hj hinj hjo hK hjK hjL' hKL' hN => ?_⟩
  have hrange : Set.range (j ∘ g) = Set.range j := by
    rw [Set.range_comp, g.surjective.range_eq, Set.image_univ]
  refine hx (j ∘ g) m K L' N (hj.comp hg) (hinj.comp g.injective) (fun x => ?_) hK ?_ ?_ hKL'
    fun i k => ?_
  · exact Manifold.Orientation.PreservesAt.comp (hjo (g x)) (hgo x)
      (hj.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  · rwa [hrange]
  · rwa [hrange]
  · rw [hN i k, hL₂ i, Set.image_image]
    rfl

end Radical

/-- The image under `f × id` of the product of a set with a subset of the line. -/
theorem image_prodMap_id_prod {X Y : Type*} (f : X → Y) (s : Set X) (J : Set ℝ) :
    Prod.map f id '' (s ×ˢ J) = (f '' s) ×ˢ J := by
  rw [Set.prodMap_image_prod, Set.image_id]

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ}

/-- A linear map of the skein module of the thickened punctured surface that sends the class of
every framed link to the class of its image under `f × id` maps the relations at the marked
points into themselves, when `f` maps `P` onto itself and preserves the colours of the marked
points. -/
theorem map_markedPointRelators_subset (d : S → ℕ) (f : S ≃ₜ S) (hf : f '' P = P)
    (hd : ∀ p ∈ P, d (f p) = d p)
    (T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A)
    (hex : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
        shadow L' = Prod.map f id '' shadow L)
    (hT : ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map f id '' shadow L →
        T (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L) =
          Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L') :
    T '' markedPointRelators (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A d ⊆ markedPointRelators (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A d := by
  rintro _ ⟨x, ⟨L, L', e, hp, hec, hei, heP, hdisj, hL', rfl⟩, rfl⟩
  obtain ⟨L₂, hL₂⟩ := hex L
  obtain ⟨L₂', hL₂'⟩ := hex L'
  have hfinj : Function.Injective (Prod.map f (id : ℝ → ℝ)) :=
    f.injective.prodMap Function.injective_id
  refine ⟨L₂, L₂', f ∘ e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf]
    exact Set.mem_image_of_mem f hp
  · exact f.continuous.comp_continuousOn hec
  · exact f.injective.comp_injOn hei
  · rw [Set.image_comp, ← image_closure_of_image_eq f hf, ← Set.image_inter f.injective, heP,
      Set.image_singleton]
    rfl
  · rw [hL₂, Set.image_comp, ← image_prodMap_id_prod]
    exact (Set.disjoint_image_iff hfinj).2 hdisj
  · rw [hL₂', hL₂, hL', Set.image_union, image_prodMap_id_prod, Set.image_comp]
  · rw [map_sub, map_smul, hT L' L₂' hL₂', hT L L₂ hL₂]
    change _ = _ - peripheralValue (A : ℂ) (d (f (e 0))) • _
    rw [hd (e 0) hp]

/-- A linear map of the skein module of the thickened punctured surface that sends the class of
every framed link to the class of its image under `f × id` maps the relations at the boundary
into themselves, when `f` maps `P` onto itself and fixes every boundary point. -/
theorem map_boundaryRelators_subset (c : ConnectedComponents (I.boundary S) → ℕ) (f : S ≃ₜ S)
    (hf : f '' P = P) (hb : ∀ x ∈ I.boundary S, f x = x)
    (T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A)
    (hex : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
        shadow L' = Prod.map f id '' shadow L)
    (hT : ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map f id '' shadow L →
        T (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L) =
          Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L') :
    T '' boundaryRelators (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c ⊆ boundaryRelators (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c := by
  rintro _ ⟨x, ⟨L, L', e, b, hec, hei, heb, heP, hdisj, hL', rfl⟩, rfl⟩
  obtain ⟨L₂, hL₂⟩ := hex L
  obtain ⟨L₂', hL₂'⟩ := hex L'
  have hfinj : Function.Injective (Prod.map f (id : ℝ → ℝ)) :=
    f.injective.prodMap Function.injective_id
  refine ⟨L₂, L₂', f ∘ e, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f.continuous.comp_continuousOn hec
  · exact f.injective.comp_injOn hei
  · rw [Set.image_comp, heb]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (hb z z.2).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z, hz, rfl⟩, hb z z.2⟩
  · rw [Set.image_comp, ← image_closure_of_image_eq f hf]
    exact (Set.disjoint_image_iff f.injective).2 heP
  · rw [hL₂, Set.image_comp, ← image_prodMap_id_prod]
    exact (Set.disjoint_image_iff hfinj).2 hdisj
  · rw [hL₂', hL₂, hL', Set.image_union, image_prodMap_id_prod, Set.image_comp]
  · rw [map_sub, map_smul, hT L' L₂' hL₂', hT L L₂ hL₂]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- For framed links of the thickened punctured surface, being the image under `f × id` can be
read in `S × ℝ` or in the thickened punctured surface itself. -/
theorem shadow_eq_image_iff (f : S ≃ₜ S) (hf : f '' P = P)
    (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    shadow L' = Prod.map f id '' shadow L ↔
      (L' : Set (punctured P × ℝ)) = thickenedHomeo f hf '' (L : Set (punctured P × ℝ)) := by
  rw [shadow, shadow, ← image_thickenedHomeo f hf]
  exact (Set.image_injective.2
    (Subtype.val_injective.prodMap Function.injective_id)).eq_iff

/-- A linear map of the skein module of the thickened punctured surface that sends the class of
every framed link to the class of its image under `f × id`, for a diffeomorphism `f` of the
marked surface which preserves the colours of the marked points, maps the submodule of relations
of the operator space into itself. -/
theorem map_relations_le (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (f : S ≃ₜ S)
    (hf : f ∈ Surface.diffeoGroup o P) (hd : ∀ p ∈ P, d (f p) = d p)
    (T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A)
    (hex : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
        shadow L' = Prod.map f id '' shadow L)
    (hT : ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map f id '' shadow L →
        T (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L) =
          Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L') :
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d).map T ≤ relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d := by
  have hP : f '' P = P := hf.2
  rw [relations, Submodule.map_sup]
  refine sup_le (le_trans ?_ le_sup_left) (le_trans ?_ le_sup_right)
  · refine map_radical_le (thickenedHomeo f hP) (contMDiff_thickenedHomeo f hP hf.1.1.1)
      (preserves_thickenedHomeo o f hP hf.1.1.1 hf.1.1.2.2) T (fun L => ?_) fun L L' h => ?_
    · obtain ⟨L', hL'⟩ := hex L
      exact ⟨L', (shadow_eq_image_iff f hP L L').1 hL'⟩
    · exact hT L L' ((shadow_eq_image_iff f hP L L').2 h)
  · rw [Submodule.map_span_le]
    rintro x (hx | hx)
    · exact Submodule.subset_span (Or.inl
        (map_markedPointRelators_subset d f hP hd T hex hT ⟨x, hx, rfl⟩))
    · exact Submodule.subset_span (Or.inr
        (map_boundaryRelators_subset c f hP hf.1.2 T hex hT ⟨x, hx, rfl⟩))

/-- A linear automorphism of the skein module of the thickened punctured surface that sends the
class of every framed link to the class of its image under `f × id`, for a diffeomorphism `f`
of the marked surface which preserves the colours of the marked points, maps the submodule of
relations of the operator space onto itself. -/
theorem map_relations_eq (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (f : S ≃ₜ S)
    (hf : f ∈ Surface.diffeoGroup o P) (hd : ∀ p ∈ P, d (f p) = d p)
    (T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ≃ₗ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A)
    (hex : ∀ g : S ≃ₜ S, g ∈ Surface.diffeoGroup o P →
      ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
        ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L' = Prod.map g id '' shadow L)
    (hT : ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map f id '' shadow L →
        T (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L) =
          Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L') :
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d).map (T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A) = relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d := by
  have hP : f '' P = P := hf.2
  have hfinv : (f⁻¹ : S ≃ₜ S) ∈ Surface.diffeoGroup o P := inv_mem hf
  refine le_antisymm (map_relations_le c d f hf hd
    (T : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A) (hex f hf) hT) ?_
  have hd' : ∀ p ∈ P, d ((f⁻¹ : S ≃ₜ S) p) = d p := by
    intro p hp
    have hq : (f⁻¹ : S ≃ₜ S) p ∈ P := by
      rw [← hP] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simpa using hq
    have h := hd _ hq
    rw [← h]
    congr 1
    exact f.apply_symm_apply p
  have hT' : ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map (f⁻¹ : S ≃ₜ S) id '' shadow L →
        (T.symm : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
          Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A)
            (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L) =
          Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L' := by
    intro L L' h
    have h2 : shadow L = Prod.map f id '' shadow L' := by
      rw [h, Set.image_image]
      have : (fun x : S × ℝ => Prod.map f id (Prod.map (f⁻¹ : S ≃ₜ S) id x)) = id := by
        funext x
        exact Prod.ext (f.apply_symm_apply x.1) rfl
      rw [this, Set.image_id]
    change T.symm _ = _
    rw [LinearEquiv.symm_apply_eq, hT L' L h2]
  have key := map_relations_le c d (f⁻¹ : S ≃ₜ S) hfinv hd'
    (T.symm : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A →ₗ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A) (hex _ hfinv) hT'
  intro x hx
  exact ⟨T.symm x, key ⟨x, hx, rfl⟩, T.apply_symm_apply x⟩

end Relations

end QuantumRep
