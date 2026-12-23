/-
An ideal triangulation with its faces re-indexed and each face rotated.
-/
import Canon.Lemmas.FareySet.SurfaceUnique
import Canon.Lemmas.Surface.IdealRealization.RotatedSmooth

/-!
# Re-indexing the faces of an ideal triangulation and rotating each of them

An ideal triangulation `T'` with faces indexed by `F'`, a bijection `τ : F ≃ F'` and a rotation
`r f` for every `f : F` give an ideal triangulation of the same surface with faces indexed by
`F`: the face `f` is the face `τ f` of `T'`, parametrised through the rotation of the ideal
triangle which moves the side `k` to the side `k + r f`.  It has the same faces and edges as
subsets of the surface, and it is smooth for an orientation when `T'` is.

## Main definitions and statements

* `Surface.IdealTriangulation.rotateReindex`: the re-indexed and rotated triangulation.
* `Surface.IdealTriangulation.IsSmooth.of_faceMap_eq_iterate`: a triangulation each of whose
  faces is a face of a smooth triangulation, rotated, is smooth.
* `Surface.IdealTriangulation.IsSmooth.rotateReindex`: the re-indexed and rotated
  triangulation of a smooth one is smooth.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

/-- The rotation of the ideal triangle by `r` is the `r`-th power of the rotation by one. -/
theorem rotateTriangle_eq_iterate (r : Fin 3) (x : idealTriangle) :
    rotateTriangle r x = IdealTriangulation.rotate^[(r : ℕ)] x := by
  apply Subtype.ext
  funext i
  fin_cases r
  · simp
  · change (x : Fin 3 → ℝ) (i - 1) = (x : Fin 3 → ℝ) (i + 2)
    have e : i - 1 = i + 2 := by fin_cases i <;> rfl
    rw [e]
  · change (x : Fin 3 → ℝ) (i - 2) = (x : Fin 3 → ℝ) (i + 2 + 2)
    have e : i - 2 = i + 2 + 2 := by fin_cases i <;> rfl
    rw [e]

namespace IdealTriangulation

variable {F F' E E' : Type*} {S : Type*} [TopologicalSpace S]

/-- The ideal triangulation whose face `f` is the face `τ f` of `T'`, parametrised through the
rotation of the ideal triangle that moves the side `k` to the side `k + r f`: its side `k` of
the face `f` is the side `k + r f` of the face `τ f` of `T'`. -/
def rotateReindex (T' : IdealTriangulation S F' E') (τ : F ≃ F') (r : F → Fin 3) :
    IdealTriangulation S F E' where
  side f k := T'.side (τ f) (k + r f)
  finite_faces := haveI := T'.finite_faces; Finite.of_equiv F' τ.symm
  side_surjective e := by
    obtain ⟨f', k, h⟩ := T'.side_surjective e
    exact ⟨τ.symm f', k - r (τ.symm f'), by rw [Equiv.apply_symm_apply, sub_add_cancel, h]⟩
  side_le_two p q s hpq hqs := by
    have key : ∀ x y : F × Fin 3, ((τ x.1, x.2 + r x.1) : F' × Fin 3) = (τ y.1, y.2 + r y.1) →
        x = y := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      have h3 : x.1 = y.1 := τ.injective h1
      rw [h3] at h2
      exact Prod.ext h3 (add_right_cancel h2)
    exact (T'.side_le_two (τ p.1, p.2 + r p.1) (τ q.1, q.2 + r q.1) (τ s.1, s.2 + r s.1) hpq
      hqs).imp (key p q) (Or.imp (key q s) (key p s))
  toHomeomorph := (IdealRealization.rotateHomeomorph τ r fun _ _ => rfl).trans T'.toHomeomorph

/-- The characteristic maps of the faces of the re-indexed and rotated triangulation. -/
theorem rotateReindex_faceMap (T' : IdealTriangulation S F' E') (τ : F ≃ F') (r : F → Fin 3)
    (f : F) (x : idealTriangle) :
    (T'.rotateReindex τ r).faceMap f x = T'.faceMap (τ f) (rotateTriangle (r f) x) :=
  rfl

/-- The face maps of an iterated rotated triangulation. -/
theorem iterate_rotated_faceMap (T : IdealTriangulation S F E) (n : ℕ) (f : F)
    (x : idealTriangle) :
    ((IdealTriangulation.rotated)^[n] T).faceMap f x = T.faceMap f (rotate^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', rotated_faceMap, ih, Function.iterate_succ_apply]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- The iterated rotated triangulations of a smooth triangulation are smooth. -/
theorem IsSmooth.iterate_rotated {T : IdealTriangulation S F E} (h : T.IsSmooth I o) (n : ℕ) :
    ((IdealTriangulation.rotated)^[n] T).IsSmooth I o := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.rotated

/-- **A triangulation whose faces are rotated faces of a smooth triangulation is smooth.**  If
every face map of `T` is a face map of a smooth ideal triangulation `T'` of the same surface,
composed with a power of the rotation of the ideal triangle, then `T` is smooth for the same
orientation. -/
theorem IsSmooth.of_faceMap_eq_iterate {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E'} (h' : T'.IsSmooth I o) (φ : F → F') (n : F → ℕ)
    (hT : ∀ f x, T.faceMap f x = T'.faceMap (φ f) (rotate^[n f] x)) : T.IsSmooth I o := by
  obtain ⟨hd, -⟩ := id h'
  refine ⟨hd, fun f => ?_⟩
  obtain ⟨hd', hg⟩ := h'.iterate_rotated (n f)
  obtain ⟨g, hgf, hgs, hgb⟩ := hg (φ f)
  refine ⟨g, fun p hp => ?_, hgs, hgb⟩
  rw [hgf p hp, iterate_rotated_faceMap, hT]

/-- The re-indexed and rotated triangulation of a smooth ideal triangulation is smooth for the
same orientation. -/
theorem IsSmooth.rotateReindex {T' : IdealTriangulation S F' E'} (h' : T'.IsSmooth I o)
    (τ : F ≃ F') (r : F → Fin 3) : (T'.rotateReindex τ r).IsSmooth I o :=
  h'.of_faceMap_eq_iterate τ (fun f => (r f : ℕ)) fun f x => by
    rw [rotateReindex_faceMap, rotateTriangle_eq_iterate]

end IdealTriangulation

end Surface
