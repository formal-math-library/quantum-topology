/-
Oriented charts, oriented balls and the honest skein triple: the facts behind the tests of
`KauffmanSkein.IsSkeinRelated`.
-/
import Canon.Skein.KauffmanPictures
import Canon.Lemmas.ComplementaryLemmas.FibreClauseMap
import Canon.Lemmas.Skein.HonestCube
import Canon.Lemmas.Topology.LocalDegree

/-!
# Oriented balls and Kauffman skein related links

Supporting facts for `KauffmanSkein.IsSkeinRelated`.

* `KauffmanSkein.IsSkeinRelated.mem_orientedGroupoid_iff`: a local homeomorphism of `ℝ³` lies in
  the oriented groupoid when it preserves orientation at the points of its source.
* `KauffmanSkein.IsSkeinRelated.isOrientationPreservingAt_chart_comp`: in an oriented
  3-manifold the charts around a point agree on whether a map into the manifold preserves
  orientation.
* `KauffmanSkein.IsSkeinRelated.isOrientedBall_iff_chartAt`: an oriented ball may be tested in
  the preferred charts.
* `KauffmanSkein.IsSkeinRelated.isOrientedBall_iff`, `isOrientedBall_add_clm`: oriented balls
  of `ℝ³`.
* `KauffmanSkein.IsSkeinRelated.isTripleAt_honest`, `KauffmanSkein.isSkeinRelated_honest`: the
  honest triple of `Canon.Skein.HonestTriple` is Kauffman skein related.
* `KauffmanSkein.IsSkeinRelated.of_isotopic`, `KauffmanSkein.IsSkeinRelated.image`: the relation
  is invariant under isotopy and under orientation preserving homeomorphisms of `ℝ³`.
-/

open Set Topology Filter

namespace KauffmanSkein

namespace IsSkeinRelated

/-- A local homeomorphism of `ℝ³` belongs to the oriented groupoid if and only if it preserves
orientation at every point of its source; its inverse then preserves orientation at every point
of its target. -/
theorem mem_orientedGroupoid_iff (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :
    e ∈ orientedGroupoid ↔ ∀ x ∈ e.source, IsOrientationPreservingAt e x := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun y hy => ?_⟩⟩
  have hx := e.map_target hy
  have h1 := (h _ hx).of_leftInverse (k := e.symm) (by rw [e.right_inv hy])
    (by
      rw [e.right_inv hy]
      filter_upwards [e.open_target.mem_nhds hy] with z hz using e.continuousAt_symm hz)
    (by
      rw [e.right_inv hy]
      filter_upwards [e.open_target.mem_nhds hy] with z hz using e.right_inv hz)
  rwa [e.right_inv hy] at h1

/-- The oriented groupoid is closed under restriction to open subsets: an open subset of an
oriented 3-manifold is an oriented 3-manifold. -/
instance : ClosedUnderRestriction orientedGroupoid :=
  ⟨fun {e} he s _ => (mem_orientedGroupoid_iff _).2 fun x hx =>
    (mem_orientedGroupoid_iff e).1 he x (by
      rw [OpenPartialHomeomorph.restr_source] at hx
      exact hx.1)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ × ℝ) M]

/-- In an oriented 3-manifold, two charts around the point `φ p` agree on whether the map `φ`
of `ℝ³` into the manifold preserves orientation at `p`. -/
theorem isOrientationPreservingAt_chart_comp [HasGroupoid M orientedGroupoid]
    {φ : ℝ × ℝ × ℝ → M} {p : ℝ × ℝ × ℝ} (hφ : ContinuousAt φ p)
    {e e' : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ × ℝ) M)
    (he' : e' ∈ atlas (ℝ × ℝ × ℝ) M) (hp : φ p ∈ e.source) (hp' : φ p ∈ e'.source)
    (h : IsOrientationPreservingAt (e ∘ φ) p) : IsOrientationPreservingAt (e' ∘ φ) p := by
  have hG := (mem_orientedGroupoid_iff _).1 (HasGroupoid.compatible he he') (e (φ p))
    ⟨e.map_source hp, by
      show e.symm (e (φ p)) ∈ e'.source
      rwa [e.left_inv hp]⟩
  refine (IsOrientationPreservingAt.comp (g := e ∘ φ) hG h).congr ?_
  filter_upwards [hφ (e.open_source.mem_nhds hp)] with q hq
  show e' (e.symm (e (φ q))) = e' (φ q)
  rw [e.left_inv hq]

omit [ChartedSpace (ℝ × ℝ × ℝ) M] in
/-- A map whose restriction to the cube is an embedding is continuous at the interior points
of the cube. -/
theorem continuousAt_of_isEmbedding_domRestrict {φ : ℝ × ℝ × ℝ → M}
    (h : IsEmbedding ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ interior (Icc (-1 : ℝ × ℝ × ℝ) 1)) : ContinuousAt φ p :=
  (continuousOn_iff_continuous_domRestrict.2 h.continuous).continuousAt
    (mem_interior_iff_mem_nhds.1 hp)

/-- In an oriented 3-manifold, an oriented ball may be tested in the preferred chart at each of
its points: the choice of the charts plays no role. -/
theorem isOrientedBall_iff_chartAt [HasGroupoid M orientedGroupoid] {φ : ℝ × ℝ × ℝ → M} :
    IsOrientedBall φ ↔ IsEmbedding ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ) ∧
      ∀ p ∈ interior (Icc (-1 : ℝ × ℝ × ℝ) 1),
        IsOrientationPreservingAt (chartAt (ℝ × ℝ × ℝ) (φ p) ∘ φ) p := by
  refine ⟨fun h => ⟨h.1, fun p hp => h.2 p hp _ (chart_mem_atlas _ _) (mem_chart_source _ _)⟩,
    fun h => ⟨h.1, fun p hp e he hpe => ?_⟩⟩
  exact isOrientationPreservingAt_chart_comp (continuousAt_of_isEmbedding_domRestrict h.1 hp)
    (chart_mem_atlas _ _) he (mem_chart_source _ _) hpe (h.2 p hp)

/-- In `ℝ³` a map parametrises an oriented ball when its restriction to the cube is an embedding
and it preserves orientation at the interior points of the cube. -/
theorem isOrientedBall_iff {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} :
    IsOrientedBall φ ↔ IsEmbedding ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ) ∧
      ∀ p ∈ interior (Icc (-1 : ℝ × ℝ × ℝ) 1), IsOrientationPreservingAt φ p := by
  refine and_congr Iff.rfl (forall₂_congr fun p _ => ⟨fun h => ?_, fun h e he _ => ?_⟩)
  · exact h _ (chartedSpaceSelf_atlas.2 rfl) (mem_univ _)
  · rw [chartedSpaceSelf_atlas.1 he]
    exact h

/-- The restriction to the cube of a homeomorphism of `ℝ³` is an embedding. -/
theorem isEmbedding_domRestrict_homeomorph (h : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) :
    IsEmbedding ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict h) :=
  h.isEmbedding.comp IsEmbedding.subtypeVal

/-- An affine map of `ℝ³` whose linear part has positive determinant parametrises an oriented
ball: the image of the cube under it. -/
theorem isOrientedBall_add_clm (c : ℝ × ℝ × ℝ) (A : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ))
    (hA : 0 < (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).det) :
    IsOrientedBall (M := ℝ × ℝ × ℝ) fun p => c + A p := by
  refine isOrientedBall_iff.2
    ⟨isEmbedding_domRestrict_homeomorph (A.toHomeomorph.trans (Homeomorph.addLeft c)),
      fun p _ => ?_⟩
  exact isOrientationPreservingAt_of_hasFDerivAt
    ((A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).hasFDerivAt.const_add c)
    (Eventually.of_forall fun y => by fun_prop) hA

/-- The identity parametrises an oriented ball of `ℝ³`: the cube itself. -/
theorem isOrientedBall_id : IsOrientedBall (M := ℝ × ℝ × ℝ) id :=
  isOrientedBall_iff.2 ⟨IsEmbedding.subtypeVal, fun p _ => isOrientationPreservingAt_id p⟩

/-- The reflection `z ↦ -z` does not parametrise an oriented ball of `ℝ³`, although its
restriction to the cube is an embedding. -/
theorem not_isOrientedBall_mirror : ¬ IsOrientedBall (M := ℝ × ℝ × ℝ) Canon.Skein.mirror := by
  intro h
  refine Canon.Skein.not_isOrientationPreservingAt_mirror 0 (isOrientedBall_iff.1 h |>.2 0 ?_)
  rw [Canon.Skein.mem_interior_cube_iff]
  norm_num

open Canon.Skein Canon.Skein.HonestPort

/-- The honest crossing link and its two smoothings are a crossing and its two smoothings in the
cube, parametrised by the identity. -/
theorem isTripleAt_honest : IsTripleAt (M := ℝ × ℝ × ℝ) id LxFull La Lb := by
  refine ⟨isOrientedBall_id, ?_, ?_, ?_, ?_, ?_, β, fun _ => rfl, LxFull_fibreClause,
    La_fibreClause, Lb_fibreClause⟩
  · rw [image_id]
    exact ribbon_diff_cube_eq.1
  · rw [image_id]
    exact ribbon_diff_cube_eq.2
  · exact cube_inter_ribbon_LxFull
  · exact cube_inter_ribbon_La
  · exact cube_inter_ribbon_Lb

end IsSkeinRelated

open Canon.Skein Canon.Skein.HonestPort

/-- The honest crossing link and its two smoothings are Kauffman skein related in `ℝ³`. -/
theorem isSkeinRelated_honest : IsSkeinRelated (M := ℝ × ℝ × ℝ) LxFull La Lb :=
  ⟨LxFull, La, Lb, AmbientIsotopic.refl _, AmbientIsotopic.refl _, AmbientIsotopic.refl _, id,
    IsSkeinRelated.isTripleAt_honest⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ × ℝ) M]
  [HasGroupoid M IsSkeinRelated.orientedGroupoid]

/-- Kauffman skein related framed links remain so when each is replaced by an isotopic framed
link. -/
theorem IsSkeinRelated.of_isotopic {L L₀ Linf L' L₀' Linf' : FramedLink M ∅}
    (h : IsSkeinRelated L L₀ Linf) (hL : L.Isotopic L') (hL₀ : L₀.Isotopic L₀')
    (hLinf : Linf.Isotopic Linf') : IsSkeinRelated L' L₀' Linf' := by
  obtain ⟨K, K₀, Kinf, hK, hK₀, hKinf, φ, hφ⟩ := h
  exact ⟨K, K₀, Kinf, AmbientIsotopic.trans hK hL, AmbientIsotopic.trans hK₀ hL₀,
    AmbientIsotopic.trans hKinf hLinf, φ, hφ⟩

/-- A homeomorphism of `ℝ³` which preserves orientation at every point carries Kauffman skein
related framed links to Kauffman skein related framed links. -/
theorem IsSkeinRelated.image {L L₀ Linf : FramedLink (ℝ × ℝ × ℝ) ∅}
    (h : IsSkeinRelated L L₀ Linf) (f : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ))
    (hf : ∀ p, IsOrientationPreservingAt f p) :
    IsSkeinRelated (L.image f) (L₀.image f) (Linf.image f) := by
  obtain ⟨K, K₀, Kinf, hK, hK₀, hKinf, φ, hφ, h1, h2, h3, h4, h5, β, hβ, h6, h7, h8⟩ := h
  refine ⟨K.image f, K₀.image f, Kinf.image f, hK.image f, hK₀.image f, hKinf.image f, f ∘ φ,
    ?_, ?_, ?_, ?_, ?_, ?_, (f : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp β, fun p => congrArg f (hβ p),
    (ComplementaryLemmas.fibreClause_iff_of_injective f.injective K (fun _ => rfl) fun _ => rfl).2 h6,
    (ComplementaryLemmas.fibreClause_iff_of_injective f.injective K₀ (fun _ => rfl) fun _ => rfl).2 h7,
    (ComplementaryLemmas.fibreClause_iff_of_injective f.injective Kinf (fun _ => rfl) fun _ => rfl).2 h8⟩
  · rw [IsSkeinRelated.isOrientedBall_iff] at hφ ⊢
    exact ⟨f.isEmbedding.comp hφ.1, fun p hp => (hf (φ p)).comp (hφ.2 p hp)⟩
  · rw [FramedLink.ribbon_image_diff, FramedLink.ribbon_image_diff, h1]
  · rw [FramedLink.ribbon_image_diff, FramedLink.ribbon_image_diff, h2]
  · rw [FramedLink.preimage_ribbon_image, h3]
  · rw [FramedLink.preimage_ribbon_image, h4]
  · rw [FramedLink.preimage_ribbon_image, h5]

/-- The three pictures are not empty. -/
theorem IsSkeinRelated.nonempty_pictures :
    IsSkeinRelated.crossingRibbon.Nonempty ∧ IsSkeinRelated.aSmoothingRibbon.Nonempty ∧
      IsSkeinRelated.bSmoothingRibbon.Nonempty :=
  ⟨⟨(0, 0, 1 / 2), by norm_num [IsSkeinRelated.crossingRibbon]⟩,
    ⟨(1 / 2, 0, 0), by norm_num [IsSkeinRelated.aSmoothingRibbon, abs_le]⟩,
    ⟨(0, 1 / 2, 0), by norm_num [IsSkeinRelated.bSmoothingRibbon]⟩⟩

/-- Kauffman skein related framed links are not empty. -/
theorem IsSkeinRelated.nonempty {L L₀ Linf : FramedLink M ∅} (h : IsSkeinRelated L L₀ Linf) :
    L.ribbon.Nonempty ∧ L₀.ribbon.Nonempty ∧ Linf.ribbon.Nonempty := by
  obtain ⟨K, K₀, Kinf, hK, hK₀, hKinf, φ, -, -, -, h1, h2, h3, -⟩ := h
  have key : ∀ {S : Set M} {P : Set (ℝ × ℝ × ℝ)},
      Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ φ ⁻¹' S = P → P.Nonempty → S.Nonempty := by
    rintro S P rfl ⟨p, -, hp⟩
    exact ⟨φ p, hp⟩
  exact ⟨hK.nonempty (key h1 IsSkeinRelated.nonempty_pictures.1),
    hK₀.nonempty (key h2 IsSkeinRelated.nonempty_pictures.2.1),
    hKinf.nonempty (key h3 IsSkeinRelated.nonempty_pictures.2.2)⟩

end KauffmanSkein
