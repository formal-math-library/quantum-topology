/-
Seifert surfaces capped off by a meridian disc in the surgery on a knot.
-/
import Canon.Knot.Seifert
import Canon.Manifold3.DehnSurgery

/-!
# Capping off a Seifert surface in the zero surgery

Let `F` be a Seifert surface of a knot `K` in a 3-manifold `M`, placed so that it meets the solid
torus of a tubular neighbourhood of `K` in an annulus that joins `K` to a longitude on the
boundary torus.  The zero surgery on `K` is the Dehn surgery along this longitude.  In the
surgered space the longitude bounds a meridian disc of the new solid torus, and the part of `F`
in the exterior of the knot together with this disc is a closed surface: the surface `F` capped
off, which is `F` with a disc in place of the annulus.

## Main definition

* `Manifold3.IsCappedOff T F S`: the subset `S` of the surgered space is the Seifert surface `F`
  capped off.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1}

/-- `IsCappedOff T F S` says that the subset `S` of the space `W` is the Seifert surface `F` of
the knot `K`, capped off in the surgery on `K` along the parallel of the tube `T`.  The set `F`
is a Seifert surface of `K` in the 3-manifold `M`, and it meets the closed solid torus of `T`
exactly in the annulus of the points `T (t, s)` with `s` real and `0 ≤ s ≤ 1`, which joins the
knot `t ↦ T (t, 0)` to the parallel `t ↦ T (t, 1)` of the tube; so the part of `F` in the exterior
of the knot is `F` without a collar of its boundary, and it is bounded by the parallel.  And there
are gluing maps of the Dehn surgery along `T` with coefficient `0/1` (`IsDehnSurgeryVia`), a map
`j` of the exterior and a map `g` of the solid torus `D² × S¹` into `W`, which glue the meridian
`∂D² × {1}` of the solid torus onto the parallel, such that `S` is the union of the image under
`j` of the part of `F` in the exterior and of the meridian disc `g (D² × {1})`.

In the sources the surgery is the zero surgery, along the longitude of the knot, and `S` is the
closed surface that they write `F̂`.

See more: ni-null-homotopic-property-r p.2
See more: ozsvath-szabo-knot-invariants p.19
Convention: the Seifert surface is taken in a position in which it meets the solid torus of the tube exactly in the annulus between the knot and the parallel of the tube, and the surgery is the one along this parallel; the cap in the solid torus `D² × S¹` is the disc `D² × {1}`. -/
def IsCappedOff (T : Knot.Tube K) (F : Set M) {W : Type*} [TopologicalSpace W] (S : Set W) :
    Prop :=
  Knot.IsSeifertSurface K F ∧
    F ∩ T.closedTube = (fun p : ℝ × ℝ => T 0 (p.1, p.2)) '' (Set.univ ×ˢ Set.Icc 0 1) ∧
    ∃ (j : T.exterior → W) (g : Metric.closedBall (0 : ℂ) 1 × Circle → W),
      IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) j (fun _ => g) ∧
        S = j '' (Subtype.val ⁻¹' F) ∪ g '' {x | x.2 = 1}

end Manifold3
