/-
The signs of the tetrahedra of a smooth triangulation.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.Ptolemy.SignsExistence

/-!
# Signs of smooth tetrahedra

The sign of a tetrahedron of an ordered triangulation is read from a local degree, so that the
triangulation need only be topological.  Where the tetrahedron is smooth, the sign says whether the
orientation by the order of its vertices agrees with that of the manifold.

## Main results

* `Ptolemy.HasSigns.eq_one_iff_preservesAt`: the sign of a tetrahedron that is smooth at its
  barycentre.
-/

open Manifold

namespace Ptolemy

variable {M : Type*} [TopologicalSpace M] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H M] [IsManifold I 1 M]
  {τ : Type*} {g : TetrahedralGluing τ} {ι : C(↥(g.idealVerticesᶜ), M)} {ε : τ → ℤ}
  {o : Manifold.Orientation I M}

/-- **The sign of a smooth tetrahedron.**  Let a tetrahedron of an ordered gluing in an oriented
3-manifold be smooth at its barycentre, with an invertible derivative.  Its sign is `1` exactly when
the orientation by the order of its vertices agrees there with that of the manifold, and otherwise
it is `-1` (`Ptolemy.HasSigns.eq_one_or_neg_one`). -/
theorem HasSigns.eq_one_iff_preservesAt (h : HasSigns o g ι ε) {t : τ}
    (hd : MDifferentiableAt (𝓡 3) I (tetrahedronMap g ι t) (WithLp.toLp 2 fun _ => 1 / 4))
    (hb : Function.Bijective
      (mfderiv (𝓡 3) I (tetrahedronMap g ι t) (WithLp.toLp 2 fun _ => 1 / 4))) :
    ε t = 1 ↔ (Orientation.euclidean 3).PreservesAt o (tetrahedronMap g ι t)
      (WithLp.toLp 2 fun _ => 1 / 4) := by
  have hc : ContinuousOn (tetrahedronMap g ι t) openTetrahedron :=
    (continuousOn_tetrahedronMap g ι t).mono fun _ => mem_domain_of_mem_openTetrahedron
  have hy : (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ openTetrahedron :=
    fun i => Fin.cases (by norm_num [simplexPoint]) (fun j => by norm_num [simplexPoint]) i
  have key {o' : Manifold.Orientation I M} (h' : (Orientation.euclidean 3).PreservesAt o'
      (tetrahedronMap g ι t) (WithLp.toLp 2 fun _ => 1 / 4)) :
      o'.HasLocalSign (tetrahedronMap g ι t) (WithLp.toLp 2 fun _ => 1 / 4) 1 :=
    Manifold.Orientation.hasLocalSign_of_preservesAt h' hd
      (Filter.mem_of_superset (isOpen_openTetrahedron.mem_nhds hy) fun z hz =>
        hc.continuousAt (isOpen_openTetrahedron.mem_nhds hz))
  have huniq {s : ℤ} (hs : o.HasLocalSign (tetrahedronMap g ι t) (WithLp.toLp 2 fun _ => 1 / 4) s) :
      ε t = s := Manifold.Orientation.HasLocalSign.unique isOpen_openTetrahedron hc
        (injOn_tetrahedronMap h.isEmbedding.injective t) hy (h.sign t) hs
  refine ⟨fun h1 => ?_, fun h' => huniq (key h')⟩
  refine (Orientation.preservesAt_or_neg (Orientation.euclidean 3) o hb).resolve_right fun hn => ?_
  have h2 := hasLocalSign_neg_orientation (key hn)
  rw [Orientation.neg_neg] at h2
  exact absurd ((huniq h2).symm.trans h1) (by norm_num)

end Ptolemy
