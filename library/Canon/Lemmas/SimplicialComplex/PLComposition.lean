/-
Composites of maps that are affine on the faces of subdivisions.
-/
import Canon.Lemmas.SimplicialComplex.ConvexInFace
import Canon.Lemmas.SimplicialComplex.SignSubdivision

/-!
# Composites of piecewise affine maps

Let `T` and `S` be simplicial complexes with finitely many faces in real vector spaces `E` and
`F`.

* `Geometry.SimplicialComplex.exists_subdivision_image_subset`: given for each face `s` of `T` an
  affine map `a s` that takes the convex hull of `s` into the polyhedron of `S`, the complex `T`
  has a subdivision with finitely many faces such that each `a s` takes every face of the
  subdivision that lies in `s` into the convex hull of one face of `S`.
* `Geometry.SimplicialComplex.exists_subdivision_comp`: let `f` map the polyhedron of a complex
  `K` to that of a complex `L`, and `g` map the polyhedron of `L` to a real vector space. If `f`
  agrees with an affine map on the convex hull of each face of a complex with finitely many faces
  and the polyhedron of `K`, and `g` does so for a complex with finitely many faces and the
  polyhedron of `L`, then `g ∘ f` does so for a complex with finitely many faces and the
  polyhedron of `K`.

For the proof, `T` is subdivided until the barycentric coordinates of the faces of `S`, carried
back along the affine maps, keep one sign on each face
(`Geometry.SimplicialComplex.exists_subdivision_sign_of_finite`); the image of each face then lies
in one face of `S` (`Geometry.SimplicialComplex.exists_face_convexHull_superset`).

The file rests on Mathlib and on lemma files of this folder alone.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- Affine maps on the faces of a finite complex `T`, with values in the polyhedron of a finite
complex `S`, take the faces of a finite subdivision of `T` into faces of `S`. -/
theorem exists_subdivision_image_subset (T : SimplicialComplex ℝ E) (hT : T.faces.Finite)
    (S : SimplicialComplex ℝ F) (hS : S.faces.Finite) (a : Finset E → E →ᵃ[ℝ] F)
    (ha : ∀ s ∈ T.faces, a s '' convexHull ℝ (s : Set E) ⊆ S.space) :
    ∃ T' : SimplicialComplex ℝ E, T'.faces.Finite ∧ T'.space = T.space ∧
      (∀ σ ∈ T'.faces, ∃ s ∈ T.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ σ ∈ T'.faces, ∀ s ∈ T.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) →
        ∃ u ∈ S.faces, a s '' convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (u : Set F) := by
  classical
  have hc : ∀ u ∈ S.faces, ∃ c : F →ᵃ[ℝ] (F →₀ ℝ), ∀ w ∈ convexHull ℝ
      ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (F →₀ ℝ)) : Set (F →₀ ℝ)),
      c (weightedSum F w) = w := fun u hu => exists_affineMap_weights S hu
  choose! c hc using hc
  -- the barycentric coordinates of the faces of `S`, carried back along the affine maps
  let Λ : Set (E →ᵃ[ℝ] ℝ) := ⋃ s ∈ T.faces, ⋃ u ∈ S.faces, ⋃ k ∈ u,
    {((Finsupp.lapply k : (F →₀ ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (c u)).comp (a s)}
  have hΛ : Λ.Finite := hT.biUnion fun s _ => hS.biUnion fun u _ =>
    u.finite_toSet.biUnion fun k _ => Set.finite_singleton _
  obtain ⟨T', hT', hsp, href, hsign⟩ := exists_subdivision_sign_of_finite T hT hΛ
  refine ⟨T', hT', hsp, href, fun σ hσ s hs hσs => ?_⟩
  exact exists_face_convexHull_superset S hS c hc
    ((convex_convexHull ℝ (σ : Set E)).affine_image (a s))
    ((convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 (T'.nonempty_of_mem_faces hσ))).image _)
    ((image_mono hσs).trans (ha s hs)) (fun u hu k hk =>
      (hsign σ hσ _ (mem_biUnion hs (mem_biUnion hu (mem_biUnion hk rfl)))).imp
        (fun h => by
          rintro _ ⟨x, hx, rfl⟩
          exact h x hx)
        (fun h => by
          rintro _ ⟨x, hx, rfl⟩
          exact h x hx))

/-- The composite of two maps that are affine on the faces of finite subdivisions is affine on
the faces of a finite subdivision. -/
theorem exists_subdivision_comp {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (f : K.space → L.space) (g : L.space → G)
    (hf : ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
      ∀ s ∈ T.faces, ∃ a : E →ᵃ[ℝ] F,
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → (f x : F) = a x)
    (hg : ∃ S : SimplicialComplex ℝ F, S.faces.Finite ∧ S.space = L.space ∧
      ∀ u ∈ S.faces, ∃ b : F →ᵃ[ℝ] G,
        ∀ y : L.space, (y : F) ∈ convexHull ℝ (u : Set F) → g y = b y) :
    ∃ T' : SimplicialComplex ℝ E, T'.faces.Finite ∧ T'.space = K.space ∧
      ∀ s ∈ T'.faces, ∃ h : E →ᵃ[ℝ] G,
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → g (f x) = h x := by
  obtain ⟨T, hT, hTK, hfT⟩ := hf
  obtain ⟨S, hS, hSL, hgS⟩ := hg
  choose! a ha using hfT
  choose! b hb using hgS
  have haS : ∀ s ∈ T.faces, a s '' convexHull ℝ (s : Set E) ⊆ S.space := by
    rintro s hs _ ⟨x, hx, rfl⟩
    have hxK : x ∈ K.space := hTK ▸ T.convexHull_subset_space hs hx
    rw [hSL, ← ha s hs ⟨x, hxK⟩ hx]
    exact (f ⟨x, hxK⟩).2
  obtain ⟨T', hT', hsp, href, himage⟩ := exists_subdivision_image_subset T hT S hS a haS
  refine ⟨T', hT', hsp.trans hTK, fun σ hσ => ?_⟩
  obtain ⟨s, hs, hσs⟩ := href σ hσ
  obtain ⟨u, hu, hDu⟩ := himage σ hσ s hs hσs
  have hfa : ∀ x : K.space, (x : E) ∈ convexHull ℝ (σ : Set E) → (f x : F) = a s x :=
    fun x hx => ha s hs x (hσs hx)
  refine ⟨(b u).comp (a s), fun x hx => ?_⟩
  have hmem : (f x : F) ∈ convexHull ℝ (u : Set F) := hfa x hx ▸ hDu (mem_image_of_mem _ hx)
  rw [hb u hu (f x) hmem, hfa x hx]
  rfl

end Geometry.SimplicialComplex
