/-
The exterior of a knot of the 3-sphere: a compact, orientable, irreducible 3-manifold with one
boundary torus.
-/
import Canon.Bridge.Proofs.Knot.ExteriorAtlas
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.BorderedFloer.SolidTorusSphere
import Canon.Lemmas.Knot.ExteriorOrientable
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The exterior of a knot

The topological clauses of the formula for the simplicial volume of a knot exterior.

## Main results

* `Manifold3.GromovThurston.nonempty_rOrientation_exterior`: the interior is orientable.
* `Manifold3.GromovThurston.exists_orientable_smoothStructure_exterior`: the exterior of a link is
  an orientable smooth manifold with boundary.
* `Manifold3.GromovThurston.knotExterior_topology`: all the clauses, for any compact complement.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Manifold3.GromovThurston

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The interior of the exterior of a knot is open in the 3-sphere, so it is orientable. -/
theorem nonempty_rOrientation_exterior (T : Knot.Tube K) :
    Nonempty (TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) := by
  let ι : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => ((y : T.exterior) : _)
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have hr : range ι = T.closedTubeᶜ := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩ hc
        rw [T.closedTube_eq] at hc
        rcases hc with hc | hc
        · exact (y : T.exterior).2 hc
        · exact y.2 ((Set.ext_iff.1 T.boundary_exterior _).2 hc)
      · intro hx
        rw [T.closedTube_eq, mem_compl_iff, mem_union, not_or] at hx
        exact ⟨⟨⟨x, hx.1⟩, fun hb => hx.2 ((Set.ext_iff.1 T.boundary_exterior _).1 hb)⟩, rfl⟩
    rw [hr]
    exact T.isClosed_closedTube.isOpen_compl
  obtain ⟨ν⟩ := BorderedFloer.SolidTorus.nonempty_rOrientation_sphere
  obtain ⟨μ, -⟩ := TopManifold.ROrientation.exists_map_eq ι hι ν
  exact ⟨μ⟩

/-- The exterior of a link carries the structure of an orientable smooth manifold with
boundary, pulled back from the 3-sphere. -/
theorem exists_orientable_smoothStructure_exterior {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior) (_ : IsManifold (𝓡∂ 3) ∞ ↥T.exterior),
      Manifold.IsOrientableB (𝓡∂ 3) ↥T.exterior := by
  classical
  obtain ⟨cs, hM, hval, hret⟩ := T.exists_linkExteriorAtlas
  refine ⟨cs, hM, ?_⟩
  rcases isEmpty_or_nonempty ↥T.exterior with he | ⟨⟨x₀⟩⟩
  · exact ⟨⟨fun x => he.elim x, fun x => he.elim x⟩⟩
  let r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ↥T.exterior := fun x =>
    if h : x ∈ T.exterior then ⟨x, h⟩ else x₀
  have hr : ∀ x : ↥T.exterior, r x = x := fun x => dif_pos x.2
  have hrs := hret r hr
  have hS : Manifold.IsOrientableB (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨Manifold.sphereOrientation 3⟩
  refine hS.of_bijective_mfderiv (hval.of_le (by simp)) fun x => ?_
  have hd := ((hrs x x.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hcomp := hd.comp x ((hval x).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
    (s := univ) fun y _ => y.2
  rw [hasMFDerivWithinAt_univ] at hcomp
  have hid : r ∘ Subtype.val = id := funext hr
  rw [hid] at hcomp
  have he := hcomp.mfderiv.symm.trans mfderiv_id
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x
  have hinj : Function.Injective A := fun v w hvw => by
    have hv := DFunLike.congr_fun he v
    have hw := DFunLike.congr_fun he w
    exact hv.symm.trans ((congrArg _ hvw).trans hw)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hinj⟩

/-- A compact complement of a knot is a compact, orientable, irreducible 3-manifold bounded by
one torus, and is an orientable smooth manifold with boundary for some atlas. -/
theorem knotExterior_topology {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : K.IsCompactComplement E) :
    CompactSpace ↥E ∧ Nonempty (↥(TopManifold.boundary 3 ↥E) ≃ₜ Circle × Circle) ∧
    IsIrreducible ↥E ∧
    Nonempty (TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥E) (_ : IsManifold (𝓡∂ 3) ∞ ↥E),
      Manifold.IsOrientableB (𝓡∂ 3) ↥E := by
  obtain ⟨T, rfl⟩ := hE
  exact ⟨isCompact_iff_compactSpace.1 T.isCompact_exterior,
    T.nonempty_homeomorph_boundary_exterior, T.isIrreducible_exterior_other.toManifold3,
    nonempty_rOrientation_exterior T, exists_orientable_smoothStructure_exterior T⟩

end Manifold3.GromovThurston
