/-
Cappings of diffeomorphic surfaces.
-/
import Canon.Lemmas.StableMappingClass.Gluing.CappingDiffeo
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Published2.MappingClass.Congr
import Canon.StableMappingClass.SurfaceBundle

/-!
# Cappings of diffeomorphic surfaces

An orientation-preserving diffeomorphism of surfaces carries the left boundary twist to the left
boundary twist, a gluing to a gluing and a capping to a capping, whether it is one of the surface
with boundary or of the surface it is capped in.

## Main results

* `StableMappingClass.IsLeftBoundaryTwist.congr`: the boundary twist.
* `StableMappingClass.IsPointedExtensionHom.comp_congr`: another surface with boundary.
* `StableMappingClass.IsPointedExtensionHom.congr_comp`: another capped surface.
* `StableMappingClass.IsGluingOn.isOfType_of_disc`: the type of the surface with boundary.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H₁ S₁] [IsManifold I₁ ∞ S₁]
  {o : Manifold.Orientation I S} {o₁ : Manifold.Orientation I₁ S₁}

/-- The inverse diffeomorphism induces the inverse isomorphism. -/
theorem congr_symm (h : S ≃ₘ⟮I, I₁⟯ S₁) (ho : o.Preserves o₁ h) {P : Set S} {P₁ : Set S₁}
    (hP : h '' P = P₁) (hP' : h.symm '' P₁ = P) :
    Published2.MappingClass.congr h.symm ho.diffeomorph_symm hP' =
      (Published2.MappingClass.congr h ho hP).symm := by
  refine MulEquiv.ext fun φ => (MulEquiv.eq_symm_apply _).2 ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun y => by
    change h (h.symm ((f : S₁ ≃ₜ S₁) (h (h.symm y)))) = _
    rw [h.apply_symm_apply, h.apply_symm_apply]))

/-- A diffeomorphism carries the left boundary twist to the left boundary twist. -/
theorem IsLeftBoundaryTwist.congr {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t)
    (h : S ≃ₘ⟮I, I₁⟯ S₁) (ho : o.Preserves o₁ h) :
    IsLeftBoundaryTwist o₁ (Published2.MappingClass.congr h ho (image_empty h) t) := by
  obtain ⟨a, f, ha, has, hor, hbd, hfa, hfo, rfl⟩ := ht
  refine ⟨h ∘ a, ⟨_, Published2.MappingClass.conj_mem_diffeoGroup h ho (image_empty h) f.2⟩,
    h.toHomeomorph.isEmbedding.comp ha, h.contMDiff.comp has, fun p => ?_, ?_, fun p => ?_,
    fun x hx => ?_, rfl⟩
  · exact (ho _).comp (hor p) (h.mdifferentiable (by simp) _) (has.mdifferentiableAt (by simp))
  · rw [image_comp, ← h.image_boundary (by simp)]
    exact image_mono hbd
  · change h ((f : S ≃ₜ S) (h.symm (h (a p)))) = h (a _)
    rw [h.symm_apply_apply, hfa]
  · change h ((f : S ≃ₜ S) (h.symm x)) = x
    rw [hfo _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, h.apply_symm_apply]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H'' Y] [IsManifold I'' ∞ Y]
  {oX : Manifold.Orientation I' X} {oY : Manifold.Orientation I'' Y} {m n : ℕ}

/-- A gluing followed by a diffeomorphism of the glued surface is a gluing. -/
theorem IsGluingOn.congr_comp {e : S → X} (he : IsGluingOn o oX e m n) (h : X ≃ₘ⟮I', I''⟯ Y)
    (ho : oX.Preserves oY h) : IsGluingOn o oY (h ∘ e) m n := by
  obtain ⟨hcl, hs, -, hp, ⟨b, hb, hbe⟩, ht⟩ := he
  have hp' : o.Preserves oY (h ∘ e) := fun p =>
    (ho _).comp (hp p) (h.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) p)
  refine ⟨h.toHomeomorph.isClosedEmbedding.comp hcl, h.contMDiff.comp hs,
    injective_mfderiv_of_preserves hp', hp', ⟨b, hb, ?_⟩, ht.of_homeomorph ?_⟩
  · rw [← hbe, preimage_comp, h.preimage_boundary (by simp)]
  · refine (h.toHomeomorph.image _).trans (Homeomorph.setCongr ?_)
    rw [h.toHomeomorph.image_closure, image_compl_eq h.toHomeomorph.bijective, range_comp]
    rfl

/-- A gluing after a diffeomorphism of the surface with boundary is a gluing. -/
theorem IsGluingOn.comp_congr {e : S₁ → X} (he : IsGluingOn o₁ oX e m n) (h : S ≃ₘ⟮I, I₁⟯ S₁)
    (ho : o.Preserves o₁ h) : IsGluingOn o oX (e ∘ h) m n := by
  obtain ⟨hcl, hs, -, hp, ⟨b, hb, hbe⟩, ht⟩ := he
  have hp' : o.Preserves oX (e ∘ h) := fun p =>
    (hp _).comp (ho p) (hs.mdifferentiable (by simp) _) (h.mdifferentiable (by simp) p)
  have hb' : h.symm '' I₁.boundary S₁ = I.boundary S := h.symm.image_boundary (by simp)
  refine ⟨hcl.comp h.toHomeomorph.isClosedEmbedding, hs.comp h.contMDiff,
    injective_mfderiv_of_preserves hp', hp', ⟨h.symm b, hb' ▸ mem_image_of_mem _ hb, ?_⟩, ?_⟩
  · have hc := h.toHomeomorph.symm.image_connectedComponentIn hb
    rw [← hbe] at hc
    change h.symm '' _ = connectedComponentIn (h.symm '' _) (h.symm b) at hc
    rw [image_sdiff (show Injective ⇑h.symm from h.symm.injective), hb'] at hc
    rw [← hc, preimage_comp]
    congr 1
    exact (h.toEquiv.image_symm_eq_preimage _).symm
  · rwa [show range (e ∘ h) = range e from h.surjective.range_comp e]

/-- A capping of the surface with boundary along `e`, after the isomorphism of a diffeomorphism `h`,
is a capping along `e ∘ h`. -/
theorem IsPointedExtensionHom.comp_congr {S₁ S X : Type} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [TopologicalSpace S₁] [ChartedSpace H₁ S₁]
    [IsManifold I₁ ∞ S₁] [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
    {o : Manifold.Orientation I S} {o₁ : Manifold.Orientation I₁ S₁}
    {oX : Manifold.Orientation I' X} {x : X}
    {cap : Surface.Mod o₁ (∅ : Set S₁) →* Surface.Mod oX ({x} : Set X)} {e : S₁ → X}
    (hcap : IsPointedExtensionHom o₁ oX x cap e) (h : S ≃ₘ⟮I, I₁⟯ S₁) (ho : o.Preserves o₁ h) :
    IsPointedExtensionHom o oX x
      (cap.comp (Published2.MappingClass.congr h ho (image_empty h)).toMonoidHom) (e ∘ h) := by
  have hr : range (e ∘ h) = range e := h.surjective.range_comp e
  intro φ ψ
  refine (hcap _ ψ).trans ⟨?_, ?_⟩
  · rintro ⟨f, f', hf, hf', hfe, hfo⟩
    refine ⟨⟨_, Published2.MappingClass.conj_mem_diffeoGroup h.symm ho.diffeomorph_symm
      (image_empty _) f.2⟩, f', ?_, hf', fun p => (hfe _).trans ?_, hr ▸ hfo⟩
    · refine (DFunLike.congr_fun (congr_symm h ho (image_empty h) (image_empty _))
        (QuotientGroup.mk f)).trans ?_
      rw [hf]
      exact MulEquiv.symm_apply_apply _ φ
    · exact congrArg e (h.apply_symm_apply ((f : S₁ ≃ₜ S₁) (h p))).symm
  · rintro ⟨f, f', rfl, hf', hfe, hfo⟩
    refine ⟨⟨_, Published2.MappingClass.conj_mem_diffeoGroup h ho (image_empty _) f.2⟩, f', rfl,
      hf', fun p => ?_, hr ▸ hfo⟩
    obtain ⟨p, rfl⟩ := h.surjective p
    refine (hfe p).trans (congrArg e ?_)
    exact (congrArg (fun q => h ((f : S ≃ₜ S) q)) (h.symm_apply_apply p)).symm

/-- A capping along `e`, followed by the isomorphism of a diffeomorphism `h` of the capped surface,
is a capping along `h ∘ e`. -/
theorem IsPointedExtensionHom.congr_comp {S X Y : Type} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' ∞ X] [TopologicalSpace Y] [ChartedSpace H'' Y] [IsManifold I'' ∞ Y]
    {o : Manifold.Orientation I S} {oX : Manifold.Orientation I' X}
    {oY : Manifold.Orientation I'' Y} {x : X} {y : Y}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod oX ({x} : Set X)} {e : S → X}
    (hcap : IsPointedExtensionHom o oX x cap e) (h : X ≃ₘ⟮I', I''⟯ Y) (ho : oX.Preserves oY h)
    (hxy : h '' {x} = {y}) :
    IsPointedExtensionHom o oY y
      ((Published2.MappingClass.congr h ho hxy).toMonoidHom.comp cap) (h ∘ e) := by
  have hyx : h.symm '' {y} = {x} := by
    rw [← hxy, image_image]
    simp
  intro φ ψ
  constructor
  · rintro rfl
    obtain ⟨f, f', hf, hf', hfe, hfo⟩ := (hcap φ _).1 rfl
    refine ⟨f, ⟨_, Published2.MappingClass.conj_mem_diffeoGroup h ho hxy f'.2⟩, hf,
      congrArg (Published2.MappingClass.congr h ho hxy) hf', fun p => ?_, fun q hq => ?_⟩
    · change h ((f' : X ≃ₜ X) (h.symm (h (e p)))) = h (e _)
      rw [h.symm_apply_apply, hfe]
    · change h ((f' : X ≃ₜ X) (h.symm q)) = q
      rw [hfo _ fun ⟨p, hp⟩ => hq ⟨p, by simp [hp]⟩, h.apply_symm_apply]
  · rintro ⟨f, f', hf, rfl, hfe, hfo⟩
    have h1 := (hcap φ (QuotientGroup.mk ⟨_, Published2.MappingClass.conj_mem_diffeoGroup h.symm
      ho.diffeomorph_symm hyx f'.2⟩)).2 ⟨f, _, hf, rfl, fun p => ?_, fun q hq => ?_⟩
    · exact (congrArg (Published2.MappingClass.congr h ho hxy)
        (h1.trans (DFunLike.congr_fun (congr_symm h ho hxy hyx) (QuotientGroup.mk f')))).trans
          (MulEquiv.apply_symm_apply _ _)
    · change h.symm ((f' : Y ≃ₜ Y) (h (e p))) = _
      exact (congrArg h.symm (hfe p)).trans (h.symm_apply_apply _)
    · exact (congrArg h.symm (hfo (h q) fun ⟨p, hp⟩ => hq ⟨p, h.injective hp⟩)).trans
        (h.symm_apply_apply q)

end Congr

/-- A surface with boundary from which a closed surface of genus `g` arises by gluing on a disc has
genus `g` and one boundary circle. -/
theorem IsGluingOn.isOfType_of_disc {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {o : Manifold.Orientation (𝓡∂ 2) S} {oX : Manifold.Orientation (𝓡 2) X} {e : S → X} {g : ℕ}
    (he : IsGluingOn o oX e 0 1) (hX : Surface.IsOfType X g 0 0) : Surface.IsOfType S g 1 0 := by
  have := hX.t2Space
  have := hX.compactSpace
  have := hX.connectedSpace
  have : T2Space S := he.isClosedEmbedding.isEmbedding.t2Space
  have : CompactSpace S := he.isClosedEmbedding.compactSpace
  -- the boundary is connected
  obtain ⟨b, hb, hbe⟩ := he.2.2.2.2.1
  rw [(ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 2)), preimage_empty,
    sdiff_empty] at hbe
  have hbc : IsConnected ((𝓡∂ 2).boundary S) := hbe ▸ isConnected_connectedComponentIn_iff.2 hb
  -- the surface is connected
  have hpart : ∀ s : Set S, IsClopen s → Disjoint s ((𝓡∂ 2).boundary S) → s = ∅ := by
    intro s hs hd
    have hcl : IsClopen (e '' s) := by
      refine ⟨he.isClosedEmbedding.isClosedMap _ hs.isClosed, isOpen_iff_mem_nhds.2 ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hloc := isLocalDiffeomorphAt_of_interior he.contMDiff
        (bijective_mfderiv_of_preserves he.preserves) (x := p)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 fun hb => disjoint_left.1 hd hp hb)
      have hs' : hloc.localInverse ⁻¹' s ∈ 𝓝 (e p) :=
        hloc.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
          (hs.isOpen.mem_nhds (by rwa [hloc.localInverse_left_inv hloc.localInverse_mem_target]))
      filter_upwards [hs', hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with y hy hy'
      exact ⟨_, hy, hloc.localInverse_right_inv hy'⟩
    rcases isClopen_iff.1 hcl with h | h
    · exact image_eq_empty.1 h
    · have hne := he.isOfType.connectedSpace.toNonempty
      simp [eq_univ_of_univ_subset (h ▸ image_subset_range e s)] at hne
  have : ConnectedSpace S := by
    have : PreconnectedSpace S := by
      refine preconnectedSpace_iff_clopen.2 fun s hs => ?_
      by_cases h : ((𝓡∂ 2).boundary S ∩ s).Nonempty
      · exact Or.inr (compl_empty_iff.1 (hpart _ hs.compl
          (disjoint_compl_left_iff_subset.2 (hbc.isPreconnected.subset_isClopen hs h))))
      · exact Or.inl (hpart _ hs (disjoint_iff_inter_eq_empty.2
          (by rwa [inter_comm, ← not_nonempty_iff_eq_empty])))
    exact ⟨⟨b⟩⟩
  -- the type of a connected surface with one boundary circle
  obtain ⟨k, hk⟩ : ∃ k, Surface.IsOfType S k 1 0 := by
    obtain ⟨L, W, f, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
    have : ConnectedSpace W.carrier :=
      f.toHomeomorph.symm.surjective.connectedSpace f.toHomeomorph.symm.continuous
    obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
    have h := (BordismB.isOfType_carrier_of_connectedSpace W
      (ConnectedComponents.mk x)).of_homeomorph f.toHomeomorph
    obtain ⟨D, P, hD, hdisj, hDP, -, ⟨u⟩⟩ := id h
    have hn := Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph D
      (P : Set (Surface.standard _)) (fun x => Surface.StandardModel.exists_chart _ x)
      (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP u
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hbc
    have : ConnectedSpace {s : S // ¬ Surface.IsPlanarAt s} := isConnected_iff_connectedSpace.1 hbc
    rw [← hn, Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩] at h
    exact ⟨_, h⟩
  let M := Surface.Hyperelliptic.standardClosedOriented k
  have := M.isOfType.t2Space
  have := M.isOfType.compactSpace
  obtain ⟨e', he'⟩ := exists_isGluingOn_disc o M.orientation hk M.isOfType
  obtain ⟨h, -⟩ := exists_diffeomorph_comp_eq_of_isGluingOn he he'
  exact (hX.of_homeomorph h).genus_unique M.isOfType ▸ hk

end StableMappingClass
