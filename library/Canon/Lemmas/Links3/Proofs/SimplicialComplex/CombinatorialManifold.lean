import Canon.Bridge.Proofs.Pachner.PLEquiv
import Canon.Lemmas.Links3.Proofs.SimplicialComplex.OrientationPreserving
import Canon.Lemmas.SimplicialComplex.OnFinsuppLink
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold

/-!
# Links of vertices and combinatorial manifolds

The proofs define combinatorial spheres and manifolds for finite abstract complexes, through their
realisations in coordinates.  Officially they are defined for geometric complexes.  An abstract
complex has a standard realisation, and the two definitions agree on it.

## Main results

* `Published3.Links.CombinatorialManifold.map_val_vertexLink`: the links of vertices.
* `Published3.Links.CombinatorialManifold.nonempty_plHomeomorph_iff`: piecewise linear
  homeomorphisms.
* `Published3.Links.CombinatorialManifold.isCombinatorialFourManifold_iff`: combinatorial
  4-manifolds.
-/

universe u u'

open Set Geometry.SimplicialComplex
open Published3.Links.OrientationPreserving (coordinateComplex)

noncomputable section

namespace Published3.Links.CombinatorialManifold

/-- **Links of vertices.**  The link of a vertex `v` in the proofs, a complex on the neighbours of
`v`, is the official link of the simplex `{v}`, whose faces are sets of vertices of the complex. -/
theorem map_val_vertexLink {V : Type u} [DecidableEq V] (K : AbstractSimplicialComplex V) (v : V) :
    (Canon.SimplicialComplex.vertexLink K v).toPreAbstractSimplicialComplex.map Subtype.val =
      K.toPreAbstractSimplicialComplex.link {v} := by
  classical
  ext s
  constructor
  · rintro ⟨t, ⟨ht, hv⟩, rfl⟩
    rw [Finset.map_eq_image] at hv
    refine ⟨ht.image _, Finset.disjoint_singleton_right.2 fun h => ?_, ?_⟩
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
      exact w.2.1 (Finset.mem_singleton.2 hw)
    · rw [Finset.union_comm]
      exact hv
  · rintro ⟨hs, hd, hu⟩
    rw [Finset.disjoint_singleton_right] at hd
    rw [Finset.union_comm] at hu
    have hmem : ∀ w ∈ s, w ∈ Canon.SimplicialComplex.linkVertices K {v} := fun w hw =>
      ⟨fun h => hd (Finset.mem_singleton.1 h ▸ hw), (K.isRelLowerSet_faces hu).2
        (Finset.insert_subset (Finset.mem_union_right _ hw) Finset.subset_union_left)
        (Finset.insert_nonempty _ _)⟩
    have h₀ : (s.subtype (· ∈ Canon.SimplicialComplex.linkVertices K {v})).map
        (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem hmem
    refine ⟨s.subtype (· ∈ Canon.SimplicialComplex.linkVertices K {v}), ⟨?_, ?_⟩, ?_⟩
    · exact Finset.map_nonempty.1 (h₀.symm ▸ hs)
    · exact h₀.symm ▸ hu
    · exact (Finset.map_eq_image _ _).symm.trans h₀

section PiecewiseLinear

variable {V : Type u} {W : Type u'} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The standard realisation on finitely supported functions is piecewise linearly homeomorphic to
that in coordinates. -/
def coordinateEquiv (K : AbstractSimplicialComplex V) :
    PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex) (coordinateComplex K) :=
  PLEquiv.ofLinearBijOn (PreAbstractSimplicialComplex.finite_faces_realisation (Set.toFinite _))
    (OrientationPreserving.isBasisRealization K).finite_faces
    (Finsupp.linearEquivFunOnFinite ℝ ℝ V).toLinearMap (by
      rw [coordinateComplex, space_imageOfInjOn]
      exact (Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.injOn.bijOn_image)

omit [DecidableEq W] in
/-- A piecewise linear map between the realisations in coordinates, extended by zero, is piecewise
affine. -/
theorem isPiecewiseAffineOn_of_isPLMap {K : AbstractSimplicialComplex V} {f : (V → ℝ) → W → ℝ}
    (hf : (coordinateComplex K).IsPLMap fun x => f x) :
    Canon.IsPiecewiseAffineOn f (Canon.geometricRealization K) := by
  obtain ⟨-, T, hT, hTK, hg⟩ := hf
  choose g hg using hg
  have := hT.to_subtype
  have hU : Canon.geometricRealization K =
      ⋃ t : T.faces, convexHull ℝ ((t : Finset (V → ℝ)) : Set (V → ℝ)) := by
    rw [← Set.ext (OrientationPreserving.mem_space_iff K), ← hTK, Geometry.SimplicialComplex.space,
      biUnion_eq_iUnion]
  rw [hU]
  refine PreAbstractSimplicialComplex.isPiecewiseAffineOn_of_finite_cover _
    (fun t => (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed) (fun t => g t t.2)
    fun t x hx => hg t t.2 ⟨x, hTK ▸ T.convexHull_subset_space t.2 hx⟩ hx

/-- **Piecewise linear homeomorphisms.**  Two finite complexes are piecewise linearly homeomorphic
in the proofs exactly when their standard realisations officially are. -/
theorem nonempty_plHomeomorph_iff (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) :
    Nonempty (Canon.PLHomeomorph K L) ↔
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
        (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex)) := by
  classical
  constructor
  · rintro ⟨h⟩
    exact ⟨((coordinateEquiv K).trans (OrientationPreserving.plEquiv h)).trans
      (coordinateEquiv L).symm⟩
  · rintro ⟨e₀⟩
    let e : PLEquiv (coordinateComplex K) (coordinateComplex L) :=
      ((coordinateEquiv K).symm.trans e₀).trans (coordinateEquiv L)
    have hK := OrientationPreserving.mem_space_iff K
    have hL := OrientationPreserving.mem_space_iff L
    let f : (V → ℝ) → W → ℝ := fun x =>
      if hx : x ∈ (coordinateComplex K).space then e.toEquiv ⟨x, hx⟩ else 0
    let g : (W → ℝ) → V → ℝ := fun y =>
      if hy : y ∈ (coordinateComplex L).space then e.toEquiv.symm ⟨y, hy⟩ else 0
    have hf : ∀ x : (coordinateComplex K).space, f x = e.toEquiv x := fun x => dif_pos x.2
    have hg : ∀ y : (coordinateComplex L).space, g y = e.toEquiv.symm y := fun y => dif_pos y.2
    refine ⟨⟨f, g, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_,
      isPiecewiseAffineOn_of_isPLMap ?_, isPiecewiseAffineOn_of_isPLMap ?_⟩⟩
    · rw [← hK] at hx
      rw [← hL, hf ⟨x, hx⟩]
      exact Subtype.coe_prop _
    · rw [← hL] at hy
      rw [← hK, hg ⟨y, hy⟩]
      exact Subtype.coe_prop _
    · rw [← hK] at hx
      rw [hf ⟨x, hx⟩, hg, Equiv.symm_apply_apply]
    · rw [← hL] at hy
      rw [hg ⟨y, hy⟩, hf, Equiv.apply_symm_apply]
    · simp only [hf]
      exact e.isPLMap_toFun
    · simp only [hg]
      exact e.isPLMap_invFun

end PiecewiseLinear

/-- A finite complex is a combinatorial sphere in the proofs exactly when its standard realisation
officially is one. -/
theorem isCombinatorialSphere_iff {W : Type u} [Fintype W] [DecidableEq W] (n : ℕ)
    (L : AbstractSimplicialComplex W) :
    Canon.SimplicialComplex.IsCombinatorialSphere n L ↔
      (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex).IsCombinatorialSphere n :=
  nonempty_plHomeomorph_iff L (Canon.SimplicialComplex.simplexBoundary n)

/-- The link of a vertex in the proofs is piecewise linearly homeomorphic to the official link of
the corresponding basis vector in the standard realisation. -/
theorem nonempty_plEquiv_vertexLink {V : Type u} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (v : V) :
    Nonempty (PLEquiv
      (onFinsupp (𝕜 := ℝ)
        (Canon.SimplicialComplex.vertexLink K v).toPreAbstractSimplicialComplex)
      ((onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).link {Finsupp.single v 1})) := by
  classical
  have hinj : Function.Injective fun w : V => Finsupp.single w (1 : ℝ) :=
    Finsupp.single_left_injective one_ne_zero
  refine PreAbstractSimplicialComplex.nonempty_plEquiv_of_image (Set.toFinite _)
    (fun w : Canon.SimplicialComplex.linkVertices K {v} => Finsupp.single (w : V) (1 : ℝ)) _
    (hinj.comp Subtype.val_injective).injOn ?_
  have himage : (fun s => s.image fun w : Canon.SimplicialComplex.linkVertices K {v} =>
      Finsupp.single (w : V) (1 : ℝ)) '' (Canon.SimplicialComplex.vertexLink K v).faces =
        (fun u : Finset V => u.image fun w => Finsupp.single w (1 : ℝ)) ''
          (K.toPreAbstractSimplicialComplex.link {v}).faces := by
    rw [← map_val_vertexLink, PreAbstractSimplicialComplex.map, image_image]
    simp only [Finset.image_image, Function.comp_def]
  rw [himage]
  have hlink := image_single_mem_faces_link_onFinsupp_iff K.toPreAbstractSimplicialComplex {v}
  rw [Finset.image_singleton] at hlink
  ext s
  constructor
  · intro hs
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs.1
    obtain ⟨h1, h2, h3⟩ := (hlink u).1 hs
    exact ⟨u, ⟨(K.isRelLowerSet_faces h1).1, h2.symm, Finset.union_comm u _ ▸ h3⟩, rfl⟩
  · rintro ⟨u, ⟨h1, h2, h3⟩, rfl⟩
    exact (hlink u).2 ⟨(K.isRelLowerSet_faces h3).2 Finset.subset_union_left h1, h2.symm,
      Finset.union_comm u _ ▸ h3⟩

/-- **Combinatorial 4-manifolds.**  A finite complex is a combinatorial 4-manifold in the proofs
exactly when its standard realisation officially is one. -/
theorem isCombinatorialFourManifold_iff {V : Type u} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) :
    Canon.SimplicialComplex.IsCombinatorialFourManifold K ↔
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold 4 := by
  classical
  have hsphere : ∀ v, (Canon.SimplicialComplex.IsCombinatorialSphere 3
      (Canon.SimplicialComplex.vertexLink K v) ↔ ((onFinsupp (𝕜 := ℝ)
        K.toPreAbstractSimplicialComplex).link {Finsupp.single v 1}).IsCombinatorialSphere 3) := by
    intro v
    obtain ⟨e⟩ := nonempty_plEquiv_vertexLink K v
    rw [isCombinatorialSphere_iff]
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  constructor
  · intro h
    refine ⟨PreAbstractSimplicialComplex.finite_faces_realisation (Set.toFinite _), fun x hx => ?_⟩
    obtain ⟨u, hu, hux⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hx
    obtain ⟨v, rfl⟩ : ∃ v, Finsupp.single v 1 = x := by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (hux.symm ▸ Finset.mem_singleton_self x)
      exact ⟨v, hv⟩
    exact (hsphere v).1 (h v)
  · intro h v
    refine (hsphere v).2 (h.2 _ ?_)
    rw [mem_vertices, ← Finset.image_singleton (fun w => Finsupp.single w (1 : ℝ)),
      image_single_mem_faces_onFinsupp]
    exact K.singleton_mem v

end Published3.Links.CombinatorialManifold
