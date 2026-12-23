import Canon.Lemmas.PlanarAlgebra.Sphere.Closures
import Canon.PlanarAlgebra.SphericalPlanar

/-!
# Spherical planar algebras and isotopies of the sphere

A presentation is spherical if its partition function is equal at the two closures of every tangle
with one string. This holds exactly when the partition function is invariant under all isotopies of
labelled networks on the sphere.

## Main results

* `PlanarAlgebraB.Presentation.isSpherical_iff_isotopy_invariant`: spherical presentations are those
  whose partition function is an invariant of labelled networks on the sphere.
* `PlanarAlgebraB.Presentation.isSphericalPlanar_iff_isotopy_invariant`: the same for planar
  algebras.
-/

universe u v w

open Checks.LabelledTangle FurtherNotions FurtherNotions.PlanarIsotopy PlanarAlgebra
open scoped Manifold

namespace PlanarAlgebraB.Presentation

section CommRing

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **A presentation is spherical exactly when its partition function is an invariant of labelled
networks on the sphere.** The networks `N` and `N'` lie in the unit disc of the plane, and the
sphere is the plane with a point at infinity. The end of a smooth isotopy `F` of the sphere carries
`N` to `N'`: the strings to the strings, the black regions to the black regions, and the disc number
`i`, with its star, to the disc number `σ i` with its star, which has the same label. The region
that contains the point at infinity may change. Then the partition function has the same value at
`N` and `N'`. It is a function of lists of slices: `IsTangleOf s 0 0 w N` says that `N` is a drawing
of the list `w`, with a black outer region iff `s` holds. -/
theorem isSpherical_iff_isotopy_invariant (Φ : Presentation K L P incl) :
    Φ.IsSpherical ↔ ∀ (N N' : LabelledPlanarTangle L) (σ : Fin N.diagram.n ≃ Fin N'.diagram.n)
      (F : Published2.AmbientIsotopy (𝓡 2) TwoSphere),
      F.stage 1 '' (toSphere '' N.diagram.curves.support) = toSphere '' N'.diagram.curves.support →
      F.stage 1 '' N.sphereBlack = N'.sphereBlack →
      (∀ i, F.stage 1 '' (toSphere '' N.diagram.disc i.succ) =
          toSphere '' N'.diagram.disc (σ i).succ ∧
        F.stage 1 '' (toSphere '' N.star i.succ) = toSphere '' N'.star (σ i).succ ∧
        labels N i = labels N' (σ i)) →
      ∀ (s s' : Bool) (w w' : List (Slice L)) (hw : Valid s 0 w 0) (hw' : Valid s' 0 w' 0),
        IsTangleOf s 0 0 w N → IsTangleOf s' 0 0 w' N' →
          Φ.partitionFunction s (MonoidAlgebra.of K _ (.ofWord w hw)) =
            Φ.partitionFunction s' (MonoidAlgebra.of K _ (.ofWord w' hw')) := by
  constructor
  · rintro hΦ N N' σ F h h' hi s s' w w' hw hw' ⟨T, hd, hT⟩ ⟨T', hd', hT'⟩
    have hf : labels N = labels N' ∘ σ := funext fun i => (hi i).2.2
    obtain ⟨T'', hd'', hT''⟩ : ∃ T'' : ShadedPlanar.Picture (colour (labels N)) (s', 0),
        IsDrawing (labels N) 0 w' T'' ∧
          (ShadedTangle.ofPlanarTangle N'.toPlanarTangle).IsTangleOf T'' σ := by
      rw [hf]
      exact ⟨T'.relabel σ, isDrawing_relabel hd' σ, isTangleOf_relabel hT' σ⟩
    obtain ⟨u₁, u₂, n, j, h1, h2, -, h3, h4, h5⟩ :=
      exists_isoIn_of_isCarried ⟨h, h', hi⟩ (fun _ => rfl) hT hT''
    rw [← ofWord_undraw hd hw, ← ofWord_undraw hd'' hw']
    exact (partitionFunction_undraw_eq hΦ h1 h2 h3 h4 h5).symm
  · intro h s T
    obtain ⟨N, N', σ, F, w, w', hw, hw', ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ :=
      exists_isCarried_closures T
    rw [h6, h7]
    exact h N N' σ F h1 h2 h3 s _ w w' hw hw' h4 h5

end CommRing

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **A planar algebra is spherical exactly when its partition function is an invariant of labelled
networks on the sphere.** The networks `N` and `N'` lie in the unit disc of the plane, and the end
of a smooth isotopy `F` of the sphere, which is the plane with a point at infinity, carries `N` to
`N'` with the black regions, the discs, their stars and labels. The region that contains the point
at infinity may change. `IsTangleOf s 0 0 w N` says that `N` is a drawing of the list of slices `w`,
with a black outer region iff `s` holds. -/
theorem isSphericalPlanar_iff_isotopy_invariant (Φ : Presentation K L P incl) :
    Φ.IsSphericalPlanar ↔ Φ.IsPlanar ∧ ∀ (N N' : LabelledPlanarTangle L)
      (σ : Fin N.diagram.n ≃ Fin N'.diagram.n) (F : Published2.AmbientIsotopy (𝓡 2) TwoSphere),
      F.stage 1 '' (toSphere '' N.diagram.curves.support) = toSphere '' N'.diagram.curves.support →
      F.stage 1 '' N.sphereBlack = N'.sphereBlack →
      (∀ i, F.stage 1 '' (toSphere '' N.diagram.disc i.succ) =
          toSphere '' N'.diagram.disc (σ i).succ ∧
        F.stage 1 '' (toSphere '' N.star i.succ) = toSphere '' N'.star (σ i).succ ∧
        labels N i = labels N' (σ i)) →
      ∀ (s s' : Bool) (w w' : List (Slice L)) (hw : Valid s 0 w 0) (hw' : Valid s' 0 w' 0),
        IsTangleOf s 0 0 w N → IsTangleOf s' 0 0 w' N' →
          Φ.partitionFunction s (MonoidAlgebra.of K _ (.ofWord w hw)) =
            Φ.partitionFunction s' (MonoidAlgebra.of K _ (.ofWord w' hw')) :=
  and_congr_right fun _ => Φ.isSpherical_iff_isotopy_invariant

end PlanarAlgebraB.Presentation
