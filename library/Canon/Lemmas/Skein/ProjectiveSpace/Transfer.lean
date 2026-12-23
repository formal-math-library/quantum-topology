/-
The conclusion of the theorem on the skein algebra of `L(2, 1)` passes along diffeomorphisms.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Skein.ProjectiveSpace.Conclusion
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Transport along diffeomorphisms

The theorem on the skein algebra of the lens space `L(2, 1)` is proved for the model
`Skein.RP3.Space` of real projective three-space. This file carries its ingredients along a
diffeomorphism onto any other manifold.

## Main results

* `Manifold3.IsSolidTorusCore.image`: a homeomorphism carries a core of a solid torus to a core
  of the image solid torus.
* `Manifold.Orientation.preserves_or_neg_preserves_diffeomorph`: a diffeomorphism of a connected
  oriented manifold onto an oriented manifold preserves orientation, or does so after the
  orientation of its source is reversed.
* `Skein.FramedLink.IsFramingOf.map`, `Skein.FramedLink.IsCableOf.map`: a smooth injective
  orientation-preserving map carries a framing of a link to a framing of the image link, and
  parallel copies of a framed link to parallel copies of its image.
* `Skein.RP3.Conclusion.map`: the conclusion passes along an orientation-preserving
  diffeomorphism.
* `Skein.RP3.conclusion_of_diffeomorph`: the Heegaard splitting, the core and the conclusion
  pass from projective space to every manifold diffeomorphic to it, with any orientation.
-/

open Set Function
open scoped Manifold ContDiff

namespace Manifold3

/-- A homeomorphism carries a core of a solid torus to a core of the image solid torus. -/
theorem IsSolidTorusCore.image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {V c : Set M} (h : IsSolidTorusCore V c) (f : M ≃ₜ N) :
    IsSolidTorusCore (f '' V) (f '' c) := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(f.image V).symm.trans e, ?_⟩
  ext y
  constructor
  · rintro ⟨-, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f.image V x, by simpa using hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨(f.image V).symm z, hz, rfl⟩, ?_⟩
    exact congrArg Subtype.val ((f.image V).apply_symm_apply z)

end Manifold3

namespace Manifold

/-- A diffeomorphism of a connected oriented manifold onto an oriented manifold preserves
orientation, or does so after the orientation of its source is reversed. -/
theorem Orientation.preserves_or_neg_preserves_diffeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] [PreconnectedSpace M] (o : Orientation I M)
    (o' : Orientation I' M') (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    o.Preserves o' Φ ∨ (-o).Preserves o' Φ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact Or.inl fun x => (hM.false x).elim
  have hloc : ∀ x, IsLocalDiffeomorphAt I I' ∞ Φ x := Φ.isLocalDiffeomorph
  have hbij : Function.Bijective (mfderiv I I' Φ x₀) :=
    ((hloc x₀).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Orientation.preservesAt_or_neg o o' hbij with h | h
  · exact Or.inl fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hloc y) (mem_univ x₀) (mem_univ x)
  · refine Or.inr (Orientation.neg_preserves_iff.2 fun x => ?_)
    exact h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hloc y) (mem_univ x₀) (mem_univ x)

end Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

namespace FramedLink

/-- A smooth injective orientation-preserving map into a Hausdorff manifold carries a framing of
a link to a framing of the image of the link. -/
theorem IsFramingOf.map [T2Space M'] {L : FramedLink I M} {K : Set M} (h : L.IsFramingOf K)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    (L.map j : FramedLink I' M').IsFramingOf (j '' K) := by
  obtain ⟨-, -, n, b, hb, hL, rfl⟩ := h
  refine ⟨inferInstance, inferInstance, n, fun i p => j (b i p),
    hb.comp_of_preserves hj hinj ho, ?_, ?_⟩
  · rw [coe_map hj hinj ho, hL, bandSet_comp]
  · ext y
    constructor
    · rintro ⟨-, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, rfl⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨_, ⟨i, s, rfl⟩, rfl⟩

/-- A smooth injective orientation-preserving map carries parallel copies of a framed link to
parallel copies of the image of the framed link. -/
theorem IsCableOf.map [T2Space M] [T2Space M'] {L₂ L : FramedLink I M} {k : ℕ}
    (h : L₂.IsCableOf k L)
    {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    (L₂.map j : FramedLink I' M').IsCableOf k (L.map j) := by
  obtain ⟨n, b, hb, hL, rfl⟩ := h
  have hb' := hb.comp_of_preserves hj hinj ho
  refine ⟨n, fun i p => j (b i p), hb', ?_, FramedLink.ext ?_⟩
  · rw [coe_map hj hinj ho, hL, bandSet_comp]
  · rw [coe_map hj hinj ho, coe_cable hb, coe_cable hb']
    ext y
    constructor
    · rintro ⟨-, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩

end FramedLink

namespace RP3

/-- R1b. The conclusion passes along an orientation-preserving diffeomorphism. -/
theorem Conclusion.map {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {c : Set M}
    {R : Type*} [CommRing R] {A : Rˣ} (Ψ : M ≃ₘ^∞⟮I, I'⟯ M') (ho : o.Preserves o' Ψ)
    (h : Conclusion o c R A) : Conclusion o' (Ψ '' c) R A := by
  obtain ⟨K, K₂, hK, hK₂, hli, hsp, hrel⟩ := h
  have hj : ContMDiff I I' ∞ Ψ := Ψ.contMDiff
  have hinj : Injective Ψ := Ψ.injective
  have he : ∀ L : FramedLink I M, SkeinModule.mapEquiv (R := R) (A := A) Ψ ho
      (SkeinModule.mk o R A L) = SkeinModule.mk o' R A (L.map Ψ) :=
    fun L => SkeinModule.map_mk hj hinj ho L
  have he0 : SkeinModule.mapEquiv (R := R) (A := A) Ψ ho (SkeinModule.mk o R A ∅) =
      SkeinModule.mk o' R A ∅ := by
    rw [he, FramedLink.map_empty]
  refine ⟨K.map Ψ, K₂.map Ψ, hK.map hj hinj ho, hK₂.map hj hinj ho, ?_, ?_, ?_⟩
  · have h1 := hli.map' (SkeinModule.mapEquiv (R := R) (A := A) Ψ ho).toLinearMap
      (SkeinModule.mapEquiv (R := R) (A := A) Ψ ho).ker
    have h2 : (SkeinModule.mapEquiv (R := R) (A := A) Ψ ho).toLinearMap ∘
        ![SkeinModule.mk o R A ∅, SkeinModule.mk o R A K] =
        ![SkeinModule.mk o' R A ∅, SkeinModule.mk o' R A (K.map Ψ)] := by
      funext i
      fin_cases i
      · exact he0
      · exact he K
    rwa [h2] at h1
  · have h1 := congrArg
      (Submodule.map (SkeinModule.mapEquiv (R := R) (A := A) Ψ ho).toLinearMap) hsp
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2
      (SkeinModule.mapEquiv (R := R) (A := A) Ψ ho).surjective, image_pair] at h1
    rw [← h1]
    congr 2
    · exact he0.symm
    · exact congrArg _ (he K).symm
  · rw [← he, hrel, map_smul, he0]

/-- R1. The conclusion, and the Heegaard data, pass to a manifold diffeomorphic to projective
space. -/
theorem conclusion_of_diffeomorph {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (Ψ : Space ≃ₘ^∞⟮𝓡 3, I⟯ M) (R : Type*) [CommRing R] (A : Rˣ)
    (hH : Manifold3.IsHeegaardSplitting 1 solidA solidB)
    (hc : Manifold3.IsSolidTorusCore solidA coreA)
    (h : ∀ o' : Manifold.Orientation (𝓡 3) Space, Conclusion o' coreA R A) :
    Manifold3.IsHeegaardSplitting 1 (Ψ '' solidA) (Ψ '' solidB) ∧
      Manifold3.IsSolidTorusCore (Ψ '' solidA) (Ψ '' coreA) ∧ Conclusion o (Ψ '' coreA) R A := by
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 3) Space, o'.Preserves o Ψ := by
    rcases Manifold.Orientation.preserves_or_neg_preserves_diffeomorph modelOrientation o Ψ
      with h' | h'
    exacts [⟨_, h'⟩, ⟨_, h'⟩]
  exact ⟨hH.image Ψ.toHomeomorph, hc.image Ψ.toHomeomorph, (h o').map Ψ ho'⟩

end RP3

end Skein
