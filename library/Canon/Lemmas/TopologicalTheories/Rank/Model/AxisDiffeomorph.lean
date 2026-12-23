/-
Moving a monotone winding curve to the axis of an infection.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.SliceRotate
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.Solvable.CapTube
import Canon.Lemmas.Knot.Sphere

/-!
# Moving a winding curve to the axis of an infection

A closed curve that winds once monotonically around the vertical axis of space, given by radius
and height as functions of the angle, is isotopic to the round circle.  Followed by an exchange of
the coordinate pairs of four-space, the ambient isotopy is a diffeomorphism of the sphere that
carries the curve onto the great circle `z = 0` and slice knots to slice knots.

## Main results

* `FarTopology.Rank.exists_axis_diffeomorph`: the diffeomorphism.
-/

open Metric Knot Braid.ClosedBraid
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rank

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

open CappedTube (Sphere₃ linkPoint)

/-- A curve that winds once monotonically around the vertical axis can be carried onto the axis of
an infection by a diffeomorphism of the sphere that keeps slice knots slice. -/
theorem exists_axis_diffeomorph {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ θ, P (θ + 2 * Real.pi) = P θ) (hpos : ∀ θ, 0 < (P θ).1) :
    ∃ Φ : Sphere₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Sphere₃,
      (∀ θ, Φ (stereoInv (Braid.ClosedBraid.cyl (P θ) θ)) = linkPoint (Circle.exp θ) 0) ∧
        ∀ K : Link (𝓡 3) Sphere₃ 1, IsSlice K → IsSlice (K.mapDiffeo Φ) := by
  have hf : ∀ k : Fin 1, ∃! c : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle c k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c _ => Subsingleton.elim _ _⟩
  have hinj : ∀ θ, Function.Injective fun _ : Fin 1 => P θ := fun θ a b _ => Subsingleton.elim a b
  let η := strandLink (1 : Equiv.Perm (Fin 1)) (fun _ => P) id hf (fun _ => hP) (fun _ => hper)
    hinj (fun _ => hpos)
  have hmp : Function.minimalPeriod (1 : Equiv.Perm (Fin 1)) 0 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 rfl
  have hη : ∀ t, η 0 t = Braid.ClosedBraid.cyl (P t) t := fun t => by
    rw [strandLink_apply, id_eq, hmp, Nat.cast_one, one_mul]
  have hiso : η.IsotopicB unknot := by
    refine isotopic_of_strand_segment (1 : Equiv.Perm (Fin 1)) id hf (fun _ => P)
      (fun _ _ => (1, 0)) (fun _ => hP) (fun _ => contDiff_const) (fun _ => hper) (fun _ _ => rfl)
      (fun _ => hpos) (fun _ _ => one_pos) (fun _ _ _ k l h => absurd (Subsingleton.elim k l) h)
      η unknot (fun c t => rfl) fun c t => ?_
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [id_eq, hmp, Nat.cast_one, one_mul, unknot_apply]
    ext i
    fin_cases i <;> simp [Braid.ClosedBraid.cyl] <;> rfl
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := hiso.toSphere.exists_diffeomorph_family_sphere
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  let Ψ : Sphere₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Sphere₃ :=
    ⟨Manifold.sphereEquiv A, (Manifold.contMDiff_sphereEquiv A).of_le le_top,
      (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top⟩
  refine ⟨(φ 1).trans Ψ, fun θ => ?_, fun K hK => ?_⟩
  · have h := hφ1 0 θ
    rw [Link.toSphere_apply, Link.toSphere_apply, hη, unknot_apply] at h
    refine Subtype.ext ?_
    show A ((φ 1 (stereoInv (Braid.ClosedBraid.cyl (P θ) θ))).1) = _
    rw [h, stereoInv_apply, show unknotCurve θ = !₂[Real.cos θ, Real.sin θ, 0] from rfl]
    have hn : ‖(!₂[Real.cos θ, Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [A, linkPoint, hn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, LinearIsometryEquiv.piLpCongrLeft_apply] <;>
      ring
  · have hiK : K.IsotopicB (K.mapDiffeo (φ 1)) :=
      (Link.IsotopicB.of_eq (Link.ext fun i t => by
        show K i t = φ 0 (K i t)
        rw [hφ0]; rfl)).trans (Link.isotopic_of_isSmoothFamily (F := fun u => K.mapDiffeo (φ u))
          (fun i => hφ.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))) 0 1)
    have h := (show IsSlice (K.mapDiffeo (φ 1)) from hiK.sliceGenus_eq.symm.trans hK).rotate A
    rwa [show (K.mapDiffeo (φ 1)).rotate A =
      K.mapDiffeo ((φ 1).trans Ψ) from
      Link.ext fun i t => rfl] at h

end FarTopology.Rank

end
