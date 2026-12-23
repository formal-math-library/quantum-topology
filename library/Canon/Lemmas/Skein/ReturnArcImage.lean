/-
Images of the standard trivial arc under injective charts, with the states `-` and `+`.
-/
import Canon.Lemmas.Skein.ReturnArcValue
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# The trivial arc with the states `-` and `+` in a surface

In the stated skein module of the half-plane the standard trivial arc with the state `-` on its
higher and the state `+` on its lower end has the value `-q^(-5/2)`
(`Skein.StatedSkein.mk_returnTangle_neg_pos`).  An injective orientation-preserving chart of a
surface at a boundary point is an embedding of marked surfaces of the half-plane, so the same
value holds for the image of the standard trivial arc under such a chart.

## Main statements

* `Skein.IsOrientedHalfDisc.isMarkedEmbedding`: an injective orientation-preserving chart at a
  boundary point is an embedding of marked surfaces.
* `Skein.mapEmbedding_returnTangle_snd`: the ends of the image of the standard trivial arc.
* `Skein.StatedSkein.mk_image_returnArc_neg_pos`: the value `-r⁻⁵` for the image of the
  standard trivial arc under an injective orientation-preserving chart.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {L : Type*}

omit [FiniteDimensional ℝ E] in
/-- An injective orientation-preserving chart of a surface at a boundary point is an embedding
of marked surfaces, from the half-plane with its boundary line to the surface with its
boundary. -/
theorem IsOrientedHalfDisc.isMarkedEmbedding (h : IsOrientedHalfDisc o ψ)
    (hinj : Function.Injective ψ) :
    IsMarkedEmbedding halfPlaneOrientation o ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (I.boundary S) ψ where
  contMDiff := h.1
  injective := hinj
  preserves := h.2.1
  boundary := fun x hx => (h.2.2.2 x).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff x).1 hx)
  mapsTo := fun x hx => (h.2.2.2 x).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff x).1 hx)
  component := fun _ hx _ hy _ =>
    (isPreconnected_boundary_halfPlane.connectedComponentIn hx).trans
      (isPreconnected_boundary_halfPlane.connectedComponentIn hy).symm

/-- The image of the standard trivial arc under an embedding of the half-plane has the image of
the upper end, with the label `μ`, and the image of the lower end, with the label `ν`, as its
ends. -/
theorem mapEmbedding_returnTangle_snd
    (h : IsMarkedEmbedding halfPlaneOrientation o ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (I.boundary S) ψ) (μ ν : L) :
    ((returnTangle μ ν).mapEmbedding h).1.2 = addEnds (fun _ => ∅)
      (Prod.map ψ (id : ℝ → ℝ) '' upperEnd) (Prod.map ψ (id : ℝ → ℝ) '' lowerEnd) μ ν := by
  funext l
  ext q
  rw [StatedTangle.mapEmbedding_snd]
  simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_returnTangle_ends μ ν l p).1 hp with ⟨hu, hl⟩ | ⟨hu, hl⟩
    · exact Or.inl ⟨⟨p, hu, rfl⟩, hl⟩
    · exact Or.inr ⟨⟨p, hu, rfl⟩, hl⟩
  · rintro (⟨⟨p, hu, rfl⟩, hl⟩ | ⟨⟨p, hu, rfl⟩, hl⟩)
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inl ⟨hu, hl⟩), rfl⟩
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inr ⟨hu, hl⟩), rfl⟩

namespace StatedSkein

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The trivial arc with the states `-` and `+` in a surface.**  Let `ψ` be an injective
orientation-preserving chart of an oriented surface at a boundary point.  A stated tangle whose
bands are the image of the standard trivial arc under `ψ`, the heights being kept, with the
state `-` on the image of the upper end and the state `+` on the image of the lower end, has
the class `-r⁻⁵`, that is `-q^(-5/2)`, times the class of the empty tangle. -/
theorem mk_image_returnArc_neg_pos (hψ : IsOrientedHalfDisc o ψ) (hinj : Function.Injective ψ)
    {T : StatedTangle I (I.boundary S) ℤˣ}
    (hb : T.1.1 = Prod.map ψ (id : ℝ → ℝ) '' returnArc)
    (he : T.1.2 = addEnds (fun _ => ∅) (Prod.map ψ (id : ℝ → ℝ) '' upperEnd)
      (Prod.map ψ (id : ℝ → ℝ) '' lowerEnd) (-1) 1) :
    mk o R r T =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) := by
  have h := hψ.isMarkedEmbedding hinj
  obtain ⟨F, hF⟩ := exists_linearMap_mapEmbedding R r h
  have e1 : T = (returnTangle (-1 : ℤˣ) 1).mapEmbedding h := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [hb, StatedTangle.mapEmbedding_fst, returnTangle_bands]
    · rw [he, mapEmbedding_returnTangle_snd]
  have e2 : StatedTangle.empty I (I.boundary S) ℤˣ = (emptyHalfPlaneTangle ℤˣ).mapEmbedding h :=
    Subtype.ext (Prod.ext (image_empty _).symm (funext fun _ => (image_empty _).symm))
  rw [e1, e2, ← hF, ← hF, mk_returnTangle_neg_pos, map_neg, map_smul]

end StatedSkein

end Skein
