/-
A swept subdivision of a gluing whose space is the 3-sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineOfGluing
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.PuncturedPL
import Canon.Other.Proofs.Lemmas.Manifold.PL.AffineWalls
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere
import Canon.Lemmas.NormalSurfaces.Sweep.PointedSimplex
import Canon.Lemmas.TopManifold.Closed

/-!
# Sweeping a subdivided gluing of the 3-sphere

A gluing whose space is the 3-sphere is carried piecewise affinely onto the boundary of a convex
polyhedron, a given vertex going to the only highest point of a linear function.  On a
subdivision on which the map is affine this gives a height of the vertices in whose order every
vertex other than the first and the last is added to a nonempty connected part of its link.

## Main results

* `NormalSurfaces.exists_piecewiseAffine_bijection_space`: closed gluings homeomorphic to a
  finite polyhedron are piecewise affinely bijective with it.
* `NormalSurfaces.exists_sweptSubdivision`: the subdivision and the height.
-/

open Set Metric Geometry Canon

noncomputable section

namespace NormalSurfaces

variable {σ : Type} [Finite σ] (K : TetrahedralGluing σ)
  [Fintype K.secondSubdivision.Vertices] [DecidableEq K.secondSubdivision.Vertices]

/-- The second subdivision of a gluing as a complex on the unit vectors of its vertices. -/
def subdivisionComplex : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ) :=
  SpineModels.realise K.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex

/-- A closed gluing and a finite polyhedron that are homeomorphic are matched by a bijection
that is piecewise affine in both directions. -/
theorem exists_piecewiseAffine_bijection_space (hM : TopManifold.IsClosedManifold 3 K.space)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : SimplicialComplex ℝ F} (hL : L.faces.Finite) (e : K.space ≃ₜ L.space) :
    ∃ (g : (K.secondSubdivision.Vertices → ℝ) → F) (g' : F → K.secondSubdivision.Vertices → ℝ),
      BijOn g (subdivisionComplex K).space L.space ∧
      InvOn g' g (subdivisionComplex K).space L.space ∧
      IsPiecewiseAffineOn g (subdivisionComplex K).space ∧ IsPiecewiseAffineOn g' L.space := by
  obtain ⟨-, -, ⟨c⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hM
  obtain ⟨h, -⟩ := K.exists_homeomorph_secondSubdivision
  let h' : K.space ≃ₜ ↥((subdivisionComplex K).space \
      ((∅ : Finset (K.secondSubdivision.Vertices → ℝ)) : Set _)) :=
    h.symm.trans (Homeomorph.setCongr (by simp [subdivisionComplex]))
  let e' : K.space ≃ₜ ↥(L.space \ ((∅ : Finset F) : Set F)) :=
    e.trans (Homeomorph.setCongr (by simp))
  let := c
  let := h'.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  let := e'.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  simpa using Canon.Ends.exists_piecewiseAffine_bijection_off (K := subdivisionComplex K)
    (SpineModels.finite_faces_realise _) (V := ∅) (by simp)
    hL (V' := ∅) (by simp) (h'.symm.trans e')

omit [Finite σ] in
/-- The corner of a subdivision vertex is a vertex of every subdivision of its complex. -/
theorem singleton_corner_mem_faces {T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ)}
    (hT : IsSubdivision T (subdivisionComplex K)) (i : K.secondSubdivision.Vertices) :
    {SpineModels.corner i} ∈ T.faces := by
  classical
  have hX : SpineModels.corner i ∈ (subdivisionComplex K).space := by
    refine (subdivisionComplex K).convexHull_subset_space
      (s := {SpineModels.corner i}) ?_ (by simp)
    exact SpineModels.mem_faces_realise_iff.2
      ⟨{i}, K.secondSubdivision.simplicialComplex.singleton_mem i, by simp⟩
  obtain ⟨s, hs, his⟩ := SimplicialComplex.mem_space_iff.1 (hT.space_eq.symm ▸ hX)
  by_contra hni
  -- coordinate `i` is below one on the vertices of `s`
  have hlt : ∀ y ∈ s, y i < 1 := fun y hy => by
    have hyX : y ∈ (subdivisionComplex K).space :=
      hT.space_eq ▸ T.convexHull_subset_space hs (subset_convexHull ℝ _ hy)
    obtain ⟨h0, h1, -⟩ := SpineModels.mem_space_realise_iff.1 hyX
    refine lt_of_le_of_ne (h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i))
      fun hyi => hni ?_
    have hrest : ∀ j ≠ i, y j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hyi, add_eq_left,
        Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j] at h1
      exact fun j hj => h1 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    have hyeq : y = SpineModels.corner i := funext fun j => by
      by_cases hj : j = i
      · subst hj; simp [SpineModels.corner, hyi]
      · simp [SpineModels.corner, hj, hrest j hj]
    exact hyeq ▸ T.down_closed hs (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y)
  have hconv : Convex ℝ {y : K.secondSubdivision.Vertices → ℝ | y i < 1} :=
    convex_halfSpace_lt (LinearMap.proj i).isLinear 1
  have hone : SpineModels.corner i i < 1 := convexHull_min hlt hconv his
  simp [SpineModels.corner] at hone

/-- Near a linear function largest at one image of a finite set on which a map is injective
there is one with different values at all images and still largest at that image. -/
private theorem exists_separating_functional {E : Type*} {G : E → Fin 4 → ℝ} {V : Set E}
    (hV : V.Finite) (hG : InjOn G V) {v : E} (hv : v ∈ V) {l : (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hl : ∀ x ∈ V, G x ≠ G v → l (G x) < l (G v)) :
    ∃ l' : (Fin 4 → ℝ) →L[ℝ] ℝ, InjOn (l' ∘ G) V ∧
      ∀ w ∈ V, w ≠ v → l' (G w) < l' (G v) := by
  classical
  set Gv := G v
  set W := hV.toFinset.image G
  set O : Set ((Fin 4 → ℝ) →L[ℝ] ℝ) := {l' | ∀ y ∈ W, y ≠ Gv → l' y < l' Gv}
  have hO : IsOpen O := by
    have : O = ⋂ y ∈ W, ⋂ (_ : y ≠ Gv), {l' : (Fin 4 → ℝ) →L[ℝ] ℝ | l' y < l' Gv} := by
      ext; simp [O]
    rw [this]
    exact isOpen_biInter_finset fun y _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (ContinuousLinearMap.apply ℝ ℝ y).continuous
        (ContinuousLinearMap.apply ℝ ℝ Gv).continuous
  have hlO : l ∈ O := fun y hy hne => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hl x (hV.mem_toFinset.1 hx) hne
  obtain ⟨l', hl', hsep⟩ := exists_forall_apply_ne_zero W.offDiag
    (fun y => (ContinuousLinearMap.apply ℝ ℝ (y.1 - y.2)).toContinuousAffineMap) hO ⟨l, hlO⟩
    fun y hy => by
      obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.1 hy
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
      exact ⟨ContinuousLinearMap.proj k, by simpa using sub_ne_zero.2 hk⟩
  have hW : ∀ {x}, x ∈ V → G x ∈ W := fun hx =>
    Finset.mem_image_of_mem G (hV.mem_toFinset.2 hx)
  refine ⟨l', fun x hx y hy hxy => ?_, fun w hw hne =>
    hl' _ (hW hw) fun h => hne (hG hw hv h)⟩
  by_contra hne
  refine hsep (G x, G y) (Finset.mem_offDiag.2 ⟨hW hx, hW hy, fun h => hne (hG hx hy h)⟩) ?_
  simpa [sub_eq_zero] using hxy

/-- A gluing whose space is the 3-sphere has, for each vertex `v` of its second subdivision, a
subdivision of that complex and a height, different at different vertices and greatest at `v`, so
that below each other vertex there is a neighbour, unless it is lowest, and these neighbours are
connected. -/
theorem exists_sweptSubdivision (hM : TopManifold.IsClosedManifold 3 K.space)
    (e : K.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : K.secondSubdivision.Vertices) :
    ∃ (T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ))
      (height : (K.secondSubdivision.Vertices → ℝ) → ℝ),
      T.faces.Finite ∧ IsSubdivision T (subdivisionComplex K) ∧ InjOn height T.vertices ∧
      {SpineModels.corner v} ∈ T.faces ∧
      (∀ w ∈ T.vertices, w ≠ SpineModels.corner v → height w < height (SpineModels.corner v)) ∧
      (∀ w ∈ T.vertices, w ≠ SpineModels.corner v → (∃ u ∈ T.vertices, height u < height w) →
        ∃ s ∈ T.faces, w ∈ s ∧ ∃ x ∈ s, height x < height w) ∧
      ∀ w ∈ T.vertices, w ≠ SpineModels.corner v → ∀ (a b) (sa sb : Finset _),
        sa ∈ T.faces → w ∈ sa → a ∈ sa → height a < height w →
        sb ∈ T.faces → w ∈ sb → b ∈ sb → height b < height w →
          Relation.ReflTransGen (LowerAdj T height w) a b := by
  classical
  obtain ⟨L, hL, hLspace⟩ := exists_simplexBoundaryComplex
  obtain ⟨f⟩ := nonempty_homeomorph_simplexBoundary
  obtain ⟨g, -, hbij, -, hg, -⟩ := exists_piecewiseAffine_bijection_space K hM hL
    (e.trans ((plSphereHomeomorph 3).symm.trans ((Homeomorph.setCongr (plSphere_eq_sphere 3)).trans
      (f.symm.trans (Homeomorph.setCongr hLspace.symm)))))
  set X := subdivisionComplex K
  have hX : X.faces.Finite := SpineModels.finite_faces_realise _
  have hvX : SpineModels.corner v ∈ X.space :=
    X.convexHull_subset_space (s := {SpineModels.corner v})
      (SpineModels.mem_faces_realise_iff.2
        ⟨{v}, K.secondSubdivision.simplicialComplex.singleton_mem v, by simp⟩) (by simp)
  obtain ⟨Φ, A, Λ, q, l, hΦc, hA, hΦA, hΦi, hΦim, hq, hl⟩ :=
    exists_pointing (hLspace ▸ hbij.mapsTo hvX)
  set G : (K.secondSubdivision.Vertices → ℝ) → Fin 4 → ℝ := Φ ∘ g
  have hGinj : InjOn G X.space := hΦi.comp_injOn hbij.injOn
  have hGim : G '' X.space = polyhedronBoundary Λ := by
    rw [image_comp, hbij.image_eq, hLspace, hΦim]
  have hΦpa : IsPiecewiseAffineOn Φ univ :=
    ⟨hΦc.continuousOn, fun x _ => ⟨univ, Filter.univ_mem, A, hA, fun y _ => hΦA y⟩⟩
  obtain ⟨T, hT, hTsub, haff⟩ :=
    exists_subdivision_affineOn hX (hΦpa.comp hg (mapsTo_univ _ _) : IsPiecewiseAffineOn G X.space)
  have hTspace : ∀ s ∈ T.faces, convexHull ℝ (s : Set _) ⊆ X.space := fun s hs =>
    hTsub.space_eq ▸ T.convexHull_subset_space hs
  obtain ⟨T₁, hfaces, hT₁, hT₁space⟩ := exists_imageComplex hT haff
    (fun s hs => hGinj.mono (hTspace s hs)) fun s hs t ht x hx y hy h =>
      ⟨t, ht, rfl, hGinj (hTspace s hs hx) (hTspace t ht hy) h ▸ hy⟩
  rw [hTsub.space_eq, hGim] at hT₁space
  have hvert : ∀ {s}, s ∈ T.faces → ∀ x ∈ s, x ∈ X.space := fun hs x hx =>
    hTspace _ hs (subset_convexHull ℝ _ hx)
  have hGv : ∀ x ∈ X.space, ∀ φ ∈ Λ, 0 ≤ φ (G x) := fun x hx =>
    (hGim.subset (mem_image_of_mem G hx)).1
  have hvT : {SpineModels.corner v} ∈ T.faces := singleton_corner_mem_faces K hTsub v
  have hVfin : T.vertices.Finite :=
    hT.preimage (Finset.singleton_injective.injOn)
  set Gv := G (SpineModels.corner v)
  -- a linear function separating the images of the vertices
  have hinjT : InjOn G T.vertices := fun x hx y hy => hGinj
    (hvert hx x (Finset.mem_singleton_self x)) (hvert hy y (Finset.mem_singleton_self y))
  obtain ⟨l', hheight, htop⟩ := exists_separating_functional hVfin hinjT hvT (l := l)
    fun x hx hne => hl _ (hGv x (hvert hx x (Finset.mem_singleton_self x))) hne
  have himg : ∀ {w}, w ∈ T.vertices → {G w} ∈ T₁.faces := fun {w} hw =>
    hfaces ▸ ⟨{w}, hw, Finset.image_singleton G w⟩
  have hexit : ∀ w ∈ T.vertices, w ≠ SpineModels.corner v →
      ∃ d, IsExitDirection Λ l' (G w) d := fun w hw hne =>
    exists_isExitDirection hq (hGv _ hvX) (htop w hw hne)
  refine ⟨T, l' ∘ G, hT, hTsub, hheight, hvT, htop, fun w hw hne ⟨u, hu, hlu⟩ => ?_,
    fun w hw hne a b sa sb hsa hwa ha hla hsb hwb hb hlb => ?_⟩
  · obtain ⟨d, hd⟩ := hexit w hw hne
    obtain ⟨_, hs', hws, x', hx', hlx⟩ := exists_lowerNeighbour hT₁ hT₁space (himg hw) hd
      (hGv u (hvert hu u (Finset.mem_singleton_self u))) hlu
    obtain ⟨s, hs, rfl⟩ := hfaces ▸ hs'
    obtain ⟨w', hw', hwe⟩ := Finset.mem_image.1 hws
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have : w' = w := hGinj (hvert hs w' hw') (hvert hw w (Finset.mem_singleton_self w)) hwe
    exact ⟨s, hs, this ▸ hw', x, hx, hlx⟩
  · obtain ⟨d, hd⟩ := hexit w hw hne
    have key : ∀ {x y}, LowerAdj T₁ l' (G w) (G x) y →
        x ∈ X.space → ∃ y', y = G y' ∧ y' ∈ X.space ∧ LowerAdj T (l' ∘ G) w x y' := by
      rintro x y ⟨hlx, hly, s', hs', hws, hxs, hys⟩ hxX
      obtain ⟨s, hs, rfl⟩ := hfaces ▸ hs'
      obtain ⟨w', hw', hwe⟩ := Finset.mem_image.1 hws
      obtain ⟨x', hx', hxe⟩ := Finset.mem_image.1 hxs
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hys
      obtain rfl := hGinj (hvert hs w' hw') (hvert hw w (Finset.mem_singleton_self w)) hwe
      obtain rfl := hGinj (hvert hs x' hx') hxX hxe
      exact ⟨y', rfl, hvert hs y' hy', hlx, hly, s, hs, hw', hx', hy'⟩
    have hchain : ∀ {y}, Relation.ReflTransGen (LowerAdj T₁ l' (G w)) (G a) y →
        ∃ y', y = G y' ∧ y' ∈ X.space ∧
          Relation.ReflTransGen (LowerAdj T (l' ∘ G) w) a y' := by
      intro y h
      induction h with
      | refl => exact ⟨a, rfl, hvert hsa a ha, .refl⟩
      | tail _ hstep ih =>
        obtain ⟨y', rfl, hy', hr⟩ := ih
        obtain ⟨z, hz, hzX, hadj⟩ := key hstep hy'
        exact ⟨z, hz, hzX, hr.tail hadj⟩
    obtain ⟨b', hb', hb'X, hr⟩ := hchain (reflTransGen_lowerAdj hT₁ hT₁space (himg hw) hd
      (hfaces ▸ mem_image_of_mem _ hsa) (Finset.mem_image_of_mem G hwa)
      (Finset.mem_image_of_mem G ha) hla (hfaces ▸ mem_image_of_mem _ hsb)
      (Finset.mem_image_of_mem G hwb) (Finset.mem_image_of_mem G hb) hlb)
    exact hGinj (hvert hsb b hb) hb'X hb' ▸ hr

end NormalSurfaces
