import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The skein module and orientation-preserving diffeomorphisms

An orientation-preserving diffeomorphism `ψ : M → M'` of oriented manifolds carries ribbon
graphs of `M` to ribbon graphs of `M'`, isotopic graphs to isotopic graphs, and instances of
the skein relation in a cube `β` to instances in the cube `ψ ∘ β`.  It therefore induces a
linear map of skein modules, which is an isomorphism: the skein module of a linear ribbon
category is an invariant of the oriented manifold.

## Main results

* `RibbonSkein.IsRelationInstance.mapDiffeomorph`: the image of an instance of the skein
  relation.
* `RibbonSkein.EmbeddedRibbonGraph.Isotopic.mapDiffeomorph`: the images of isotopic graphs are
  isotopic.
* `RibbonSkein.skeinModule.mapDiffeomorph ψ hψ`: the linear map of skein modules, with
  `RibbonSkein.skeinModule.mapDiffeomorph_mk`.
* `RibbonSkein.skeinModule.equivDiffeomorph ψ hψ`: the linear isomorphism of skein modules.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

variable (I') in
/-- The image of a figure of the manifold `M` under a map `ψ : M → M'`: points are moved by
`ψ`, tangent and framing vectors by the differential of `ψ`, squares by composition with `ψ`,
and colours are kept. -/
def ManifoldFigure.map (ψ : M → M') (F : ManifoldFigure V I M) : ManifoldFigure V I' M' :=
  ((fun z => ⟨ψ z.1, mfderiv I I' ψ z.1 z.2.1, mfderiv I I' ψ z.1 z.2.2.1, z.2.2.2⟩) '' F.1,
    (fun w => (ψ ∘ w.1, w.2)) '' F.2)

/-- The part in the image of a set `K` of the image of a figure under an injective map is the
image of the part of the figure in `K`. -/
theorem ManifoldFigure.part_map {ψ : M → M'} (hψ : Function.Injective ψ)
    (F : ManifoldFigure V I M) (K : Set M) :
    (F.map I' ψ).part (ψ '' K) = (F.part K).map I' ψ := by
  refine Prod.ext ?_ ?_
  · ext z'
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hK⟩
      exact ⟨z, ⟨hz, (hψ.mem_set_image).1 hK⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, mem_image_of_mem ψ hK⟩
  · ext w'
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, y, ⟨q, rfl⟩, hy⟩
      exact ⟨w, ⟨hw, w.1 q, mem_range_self q, (hψ.mem_set_image).1 hy⟩, rfl⟩
    · rintro ⟨w, ⟨hw, y, ⟨q, rfl⟩, hy⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, ψ (w.1 q), ⟨q, rfl⟩, mem_image_of_mem ψ hy⟩

variable [MonoidalCategory V] [RightRigidCategory V] [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- An orientation-preserving diffeomorphism carries an oriented coordinate cube to an oriented
coordinate cube. -/
theorem IsOrientedCube.comp_diffeomorph {β : ℝ × ℝ × ℝ → M} (h : IsOrientedCube o β)
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) : IsOrientedCube o' (ψ ∘ β) :=
  ⟨ψ.contMDiff.comp h.1,
    fun p => (hψ (β p)).comp (h.2.1 p) (ψ.mdifferentiable (by simp) _)
      ((h.1 p).mdifferentiableAt (by simp)),
    ψ.injective.comp_injOn h.2.2⟩

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

namespace EmbeddedRibbonGraph

/-- The conjugate by an orientation-preserving diffeomorphism `ψ` of an ambient isotopy from a
ribbon graph to another one is an ambient isotopy between their images under `ψ`. -/
theorem IsAmbientIsotopy.mapDiffeomorph {Φ : ℝ → M → M} {T T' : InManifold V o}
    (h : IsAmbientIsotopy Φ T T') (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsAmbientIsotopy (fun t => ψ ∘ Φ t ∘ ψ.symm) (InManifold.mapDiffeomorph T ψ hψ)
      (InManifold.mapDiffeomorph T' ψ hψ) := by
  obtain ⟨hΦ, h0, hdiff, hC⟩ := h
  obtain ⟨e₁, he₁⟩ := hdiff 1
  have hΦ1 : ContMDiff I I ∞ (Φ 1) := he₁ ▸ e₁.contMDiff
  refine ⟨ψ.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (ψ.symm.contMDiff.comp contMDiff_snd))),
    fun y => ?_, fun t => ?_, ?_⟩
  · show ψ (Φ 0 (ψ.symm y)) = y
    rw [h0, ψ.apply_symm_apply]
  · obtain ⟨e, he⟩ := hdiff t
    refine ⟨ψ.symm.trans (e.trans ψ), ?_⟩
    show ⇑(ψ.symm.trans (e.trans ψ)) = ψ ∘ Φ t ∘ ψ.symm
    rw [← he]
    rfl
  · have c1 : InManifold.Carries ψ.symm (InManifold.mapDiffeomorph T ψ hψ) T :=
      (InManifold.carries_mapDiffeomorph T ψ hψ).symm
    have c3 : InManifold.Carries ψ T' (InManifold.mapDiffeomorph T' ψ hψ) :=
      InManifold.carries_mapDiffeomorph T' ψ hψ
    exact (InManifold.Carries.trans (hΦ1.comp ψ.symm.contMDiff) ψ.contMDiff
      (InManifold.Carries.trans ψ.symm.contMDiff hΦ1 c1 hC.carries) c3).isImage

/-- A drawing followed by a diffeomorphism draws the image of the graph that it draws. -/
theorem mapDiffeomorph_drawing_graph (P : InManifold.Drawing V o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) :
    (P.mapDiffeomorph ψ hψ).graph = InManifold.mapDiffeomorph P.graph ψ hψ :=
  InManifold.ext_figure (P.image_mapDiffeomorph ψ hψ)

/-- The image under an orientation-preserving diffeomorphism `ψ` of a deformation inside a drawing
is a deformation inside the drawing followed by `ψ`. -/
theorem IsDrawnIsotopy.mapDiffeomorph {T T' : InManifold V o} (h : IsDrawnIsotopy T T')
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsDrawnIsotopy (InManifold.mapDiffeomorph T ψ hψ) (InManifold.mapDiffeomorph T' ψ hψ) := by
  obtain ⟨P, P', F, hnhd, hchart, h0, h1, hsub, rfl, rfl⟩ := isDrawnIsotopy_iff.1 h
  exact isDrawnIsotopy_iff.2
    ⟨P.mapDiffeomorph ψ hψ, P'.mapDiffeomorph ψ hψ, F, hnhd, congrArg (⇑ψ ∘ ·) hchart, h0, h1, hsub, mapDiffeomorph_drawing_graph P ψ hψ, mapDiffeomorph_drawing_graph P' ψ hψ⟩

/-- The images of isotopic ribbon graphs under an orientation-preserving diffeomorphism are
isotopic. -/
theorem Isotopic.mapDiffeomorph {T T' : InManifold V o} (h : Isotopic T T')
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    Isotopic (InManifold.mapDiffeomorph T ψ hψ) (InManifold.mapDiffeomorph T' ψ hψ) := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, hΦ⟩ | h := h
    · exact (hΦ.mapDiffeomorph ψ hψ).isotopic
    · exact (h.mapDiffeomorph ψ hψ).isotopic
  | refl T => exact Isotopic.refl _
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- The image under the inverse diffeomorphism of the image of a ribbon graph is the graph. -/
theorem mapDiffeomorph_symm_mapDiffeomorph (T : InManifold V o)
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) (hψ' : o'.Preserves o ψ.symm) :
    InManifold.mapDiffeomorph (InManifold.mapDiffeomorph T ψ hψ) ψ.symm hψ' = T := by
  have c1 : InManifold.Carries ψ.symm (InManifold.mapDiffeomorph T ψ hψ) T :=
    (InManifold.carries_mapDiffeomorph T ψ hψ).symm
  have c2 := InManifold.carries_mapDiffeomorph (InManifold.mapDiffeomorph T ψ hψ) ψ.symm hψ'
  exact InManifold.ext_figure (Prod.ext (c2.1.trans c1.1.symm)
    ((InManifold.carries_iff.1 c2).2.trans (InManifold.carries_iff.1 c1).2.symm))

/-- The image under a diffeomorphism of the image of a ribbon graph under the inverse
diffeomorphism is the graph. -/
theorem mapDiffeomorph_mapDiffeomorph_symm (T : InManifold V o')
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) (hψ' : o'.Preserves o ψ.symm) :
    InManifold.mapDiffeomorph (InManifold.mapDiffeomorph T ψ.symm hψ') ψ hψ = T := by
  have c1 : InManifold.Carries ψ (InManifold.mapDiffeomorph T ψ.symm hψ') T :=
    (InManifold.carries_mapDiffeomorph T ψ.symm hψ').symm
  have c2 := InManifold.carries_mapDiffeomorph (InManifold.mapDiffeomorph T ψ.symm hψ') ψ hψ
  exact InManifold.ext_figure (Prod.ext (c2.1.trans c1.1.symm)
    ((InManifold.carries_iff.1 c2).2.trans (InManifold.carries_iff.1 c1).2.symm))

end EmbeddedRibbonGraph

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

/-- An orientation-preserving diffeomorphism `ψ` carries an instance of the skein relation in
the cube `β` to an instance of the skein relation in the cube `ψ ∘ β`, drawn by the same
diagrams. -/
theorem IsRelationInstance.mapDiffeomorph {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsRelationInstance θ o' c (fun i => InManifold.mapDiffeomorph (T i) ψ hψ) (ψ ∘ β) D := by
  obtain ⟨hθ, hβ, hout, hin, hsum⟩ := h
  have hinj : Function.Injective (ψ : M → M') := ψ.injective
  have hsurj : Function.Surjective (ψ : M → M') := ψ.surjective
  refine ⟨hθ, hβ.comp_diffeomorph ψ hψ, fun i j => ?_, fun i => ?_, hsum⟩
  · show (ManifoldFigure.map I' ψ (T i).figure).part ((ψ ∘ β) '' Icc 0 1)ᶜ =
      (ManifoldFigure.map I' ψ (T j).figure).part ((ψ ∘ β) '' Icc 0 1)ᶜ
    rw [image_comp, ← image_compl_eq ⟨hinj, hsurj⟩, ManifoldFigure.part_map hinj,
      ManifoldFigure.part_map hinj, hout i j]
  · show (ManifoldFigure.map I' ψ (T i).figure).part ((ψ ∘ β) '' Icc 0 1) = _
    rw [image_comp, ManifoldFigure.part_map hinj, hin i]
    exact (Figure.image_comp β ψ (D i).figure
      (fun z _ => (hβ.1 z.1).mdifferentiableAt (by simp))
      (fun z _ => ψ.mdifferentiable (by simp) _)).symm

namespace skeinModule

variable (k θ) in
/-- The linear map of skein modules induced by an orientation-preserving diffeomorphism
`ψ : M → M'`: it sends the class of a ribbon graph to the class of its image. -/
def mapDiffeomorph (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    skeinModule k θ o →ₗ[k] skeinModule k θ o' :=
  lift k θ (fun T => mk k θ (InManifold.mapDiffeomorph T ψ hψ))
    (fun _ _ h => mk_eq_of_isotopic (h.mapDiffeomorph ψ hψ))
    (fun _ _ _ _ _ _ _ h => sum_smul_mk_eq_zero (h.mapDiffeomorph ψ hψ))

/-- The map induced by a diffeomorphism sends the class of a graph to the class of its
image. -/
@[simp]
theorem mapDiffeomorph_mk (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ)
    (T : InManifold V o) :
    mapDiffeomorph k θ ψ hψ (mk k θ T) = mk k θ (InManifold.mapDiffeomorph T ψ hψ) :=
  lift_mk _ _ _ T

variable (k θ) in
/-- The skein modules of two oriented manifolds related by an orientation-preserving
diffeomorphism are isomorphic: the isomorphism sends the class of a ribbon graph to the class
of its image. -/
def equivDiffeomorph (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    skeinModule k θ o ≃ₗ[k] skeinModule k θ o' :=
  LinearEquiv.ofLinearMap (mapDiffeomorph k θ ψ hψ)
    (mapDiffeomorph k θ ψ.symm hψ.diffeomorph_symm)
    (hom_ext fun T => by
      rw [LinearMap.comp_apply, mapDiffeomorph_mk, mapDiffeomorph_mk, LinearMap.id_apply,
        EmbeddedRibbonGraph.mapDiffeomorph_mapDiffeomorph_symm])
    (hom_ext fun T => by
      rw [LinearMap.comp_apply, mapDiffeomorph_mk, mapDiffeomorph_mk, LinearMap.id_apply,
        EmbeddedRibbonGraph.mapDiffeomorph_symm_mapDiffeomorph])

/-- The isomorphism of skein modules induced by a diffeomorphism sends the class of a graph to
the class of its image. -/
@[simp]
theorem equivDiffeomorph_mk (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ)
    (T : InManifold V o) :
    equivDiffeomorph k θ ψ hψ (mk k θ T) = mk k θ (InManifold.mapDiffeomorph T ψ hψ) :=
  mapDiffeomorph_mk ψ hψ T

end skeinModule

end RibbonSkein

end
