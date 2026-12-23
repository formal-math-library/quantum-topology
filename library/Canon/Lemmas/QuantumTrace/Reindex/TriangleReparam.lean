/-
A quantum trace does not see a re-parametrisation of the faces of a triangulation by a
diffeomorphism of the surface which keeps every face.
-/
import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace
import Canon.Lemmas.QuantumTrace.Reindex.Defect
import Canon.Lemmas.QuantumTrace.Reindex.RelabelGluing
import Canon.Lemmas.QuantumTrace.TraceExists

/-!
# Faces re-parametrised by a diffeomorphism which keeps them

Let `b` be an orientation-preserving diffeomorphism of a surface `S` which carries every face of
the smooth ideal triangulation `lam` onto itself, every side going onto itself: on the face `f`
it is a homeomorphism `β` of the ideal triangle, `b (lam.faceMap f x) = lam.faceMap f (β x)`,
which keeps the three sides.  The face trace being natural under such diffeomorphisms, a quantum
trace takes the same value for `lam` at a stated tangle and at its image under `b`.

The faces of `lam` followed by `b` form a second triangulation `lam'` with the same faces,
sides and edges, but other parametrisations.  A quantum trace takes the same values for `lam'`
and for `lam`: the relabelling defect of the two triangulations, for the identity of the faces
and of the edges, vanishes at every stated tangle.  This is what compares the two
parametrisations of a triangle glued to a boundary edge which two triangulations of the surface
parametrise differently.

## Main statements

* `Skein.IsQuantumTrace.apply_mk_mapEmbedding_of_faceMap`: the invariance of the quantum trace
  of `lam` under `b`.
* `Skein.IsQuantumTrace.relabelDefect_eq_zero_of_faceMap_eq_comp`: the quantum traces of `lam`
  and of `lam` followed by `b` agree.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam lam' : IdealTriangulation S F E} {b c : S → S}

/-- **A quantum trace is invariant under diffeomorphisms which keep the faces.**  Let `b` be an
orientation-preserving diffeomorphism of the surface, with inverse `c`, which carries every face
of the smooth ideal triangulation `lam` onto itself through a homeomorphism of the ideal
triangle that keeps the three sides.  Then a quantum trace takes for `lam` the same value at
the class of a stated tangle and at the class of its image under `b`. -/
theorem apply_mk_mapEmbedding_of_faceMap (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h1 : ∀ x, c (b x) = x) (h2 : ∀ y, b (c y) = y)
    (hb : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ b) (hc : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ c)
    (ho : o.Preserves o b) (ho' : o.Preserves o c)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, b (lam.faceMap f x) = lam.faceMap f (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hemb : IsMarkedEmbedding o o ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S) b)
    (L : StatedSurfaceTangle (𝓡∂ 2) S) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (L.mapEmbedding hemb))) =
      Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ L)) := by
  have hid : ∀ f i, lam.side (Equiv.refl F f) (i + (fun _ : F => (0 : Fin 3)) f) =
      Equiv.refl E (lam.side f i) := fun f i => by
    rw [Equiv.refl_apply, Equiv.refl_apply, add_zero]
  have key := (hTr.isFaceTrace h).coe_apply_mapEmbedding (hTr.isFaceTrace h) (Equiv.refl E)
    (Equiv.refl F) (fun _ => 0) hid h1 h2 hb hc ho ho'
    (fun f => by
      obtain ⟨β, hβ, hβ'⟩ := hface f
      exact ⟨β, hβ, fun i x => by rw [add_zero]; exact hβ' i x⟩) L
  rw [ChekhovFock.relabel_refl] at key
  exact Subtype.ext key

/-- **A quantum trace does not see a re-parametrisation of the faces.**  Let `b` be an
orientation-preserving diffeomorphism of the surface, with inverse `c`, which carries every face
of the smooth ideal triangulation `lam` onto itself through a homeomorphism of the ideal
triangle that keeps the three sides, and let `lam'` be a smooth ideal triangulation with the
same labels of the sides whose faces are those of `lam` followed by `b`.  Then the relabelling
defect of `lam` and `lam'`, for the identity of the faces and of the edges and no rotation,
vanishes at every stated tangle: a quantum trace takes the same values for `lam'` and for
`lam`. -/
theorem relabelDefect_eq_zero_of_faceMap_eq_comp (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (h1 : ∀ x, c (b x) = x) (h2 : ∀ y, b (c y) = y)
    (hb : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ b) (hc : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ c)
    (ho : o.Preserves o b) (ho' : o.Preserves o c)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, b (lam.faceMap f x) = lam.faceMap f (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hface' : ∀ f x, lam'.faceMap f x = b (lam.faceMap f x))
    (hside : ∀ f k, lam'.side (Equiv.refl F f) (k + (fun _ : F => (0 : Fin 3)) f) =
      Equiv.refl E (lam.side f k))
    (L : StatedSurfaceTangle (𝓡∂ 2) S) :
    relabelDefect Tr h h' (Equiv.refl E) (Equiv.refl F) (fun _ => 0) hside L = 0 := by
  rw [relabelDefect_eq_zero_iff]
  have hemb : IsMarkedEmbedding o o ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S) b :=
    IsMarkedEmbedding.of_inverse h1 h2 hb hc ho ho'
  have hemb' : IsMarkedEmbedding o o ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S) c :=
    IsMarkedEmbedding.of_inverse h2 h1 hc hb ho' ho
  -- the tangle whose image under `b` is `L`
  have hL : (L.mapEmbedding hemb').mapEmbedding hemb = L :=
    StatedTangle.mapEmbedding_mapEmbedding hemb' hemb h2 L
  -- naturality of the face traces under `b`, from `lam` to `lam'`
  have e' := (hTr.isFaceTrace h).coe_apply_mapEmbedding (hTr.isFaceTrace h') (Equiv.refl E)
    (Equiv.refl F) (fun _ => 0) hside h1 h2 hb hc ho ho'
    (fun f => ⟨Homeomorph.refl _, fun x => (hface' f x).symm, fun i x => by
      rw [add_zero]
      rfl⟩) (L.mapEmbedding hemb')
  -- invariance of the quantum trace of `lam` under `b`
  have e := hTr.apply_mk_mapEmbedding_of_faceMap h h1 h2 hb hc ho ho' hface hemb
    (L.mapEmbedding hemb')
  rw [hL] at e e'
  rw [e', e]

end IsQuantumTrace

end Skein
