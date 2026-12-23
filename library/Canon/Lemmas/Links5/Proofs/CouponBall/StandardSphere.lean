/-
The standard decorated spheres relabelled to the spheres of rows of points.
-/
import Canon.CGP.StandardSphere
import Canon.Lemmas.Links5.Proofs.CouponBall.Relabelling
import Canon.Lemmas.Links5.Proofs.CouponBall.SphereMap
import Canon.Lemmas.Links5.Proofs.CouponBall.Straightening

/-!
# The standard decorated spheres and the spheres of rows

The sphere `S²_U` of the source and the sphere of a row of points with the colours of `U` differ by
a relabelling.  Its map is the map of spheres that belongs to the straightening of a coupon,
followed by any shift of rays which keeps the base point.

## Main results

* `Links5.exists_relabelling_standardSphere`
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Module Canon
open SphereCurves (southPole)
open SpherePlane (axisPoint embedding)
open CouponBall (legAxis)
open QuantumGroup.UnrolledSl2 CGP CGP.Bridge CGP.DecoratedSurface

noncomputable section

namespace Links5

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point `p_{k+1}` of the standard sphere on the great circle. -/
theorem coe_standardPoint (n k : ℕ) :
    (IsStandardSphere.point n k).1 = embedding !₂[realAxis n (k + 1), 0] := by
  refine (IsStandardSphere.planeVector_eq _ _).trans ?_
  ext i
  fin_cases i <;> simp [stereoVector, embedding, realAxis, div_eq_inv_mul]

/-- Tangent vectors of the sphere are compared in space. -/
theorem tangentBundle_sphere_ext {a b : TangentBundle (𝓡 2) (UnitSphere 2)}
    (h : (a.proj : EuclideanSpace ℝ (Fin 3)) = b.proj)
    (h' : sphereIncl a.proj a.2 = sphereIncl b.proj b.2) : a = b := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨x, v⟩ := a
  obtain ⟨y, w⟩ := b
  obtain rfl : x = y := Subtype.ext h
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (injective_mvfderiv_subtypeVal_sphere x h'))

/-- The stereographic parametrisation in the tangent planes, in space. -/
theorem sphereIncl_differential_point (w v : EuclideanSpace ℝ (Fin 2)) :
    sphereIncl (SpherePlane.point w) (differential (𝓡 2) (𝓡 2) SpherePlane.point w v) =
      fderiv ℝ embedding w v := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc := mfderiv_comp w ((contMDiff_coe_sphere (m := ∞) (E := E3)
      (n := 2)).mdifferentiableAt (x := SpherePlane.point w) (by simp))
    (SpherePlane.contMDiff_point.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

variable {r : ℕ} [r.AtLeastTwo]

/-- The standard decorated sphere is relabelled to the sphere of a row by the diffeomorphism that
straightens the coupon, followed by a shift of rays that keeps the base point. -/
theorem exists_relabelling_standardSphere {U : List (WeightModuleB r × Bool)}
    {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1}
    {h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0} {R : SphereRow r}
    (hn : R.ends.length = U.length)
    (hend : ∀ k, R.ends.get k = (toOtherObj U[Fin.cast hn k].1, U[Fin.cast hn k].2))
    (hdeg : ∀ k, R.degree k = d (Fin.cast hn k))
    {L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2} (hL : R.IsRayShift L)
    (hs : L southPole = southPole)
    {Ψ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)} {ρ : ℝ → ℝ}
    (h : IsStraightening R.ends.length (fun k => if (R.ends.get k).2 then 1 else -1) Ψ Φ ρ) :
    ∃ Λ : DecoratedSurface.Relabelling (standardSphere U d hd h0).toOther R.sphere,
      Λ.toDiffeomorph = (sphereRestrict h.norm_turn).trans L := by
  have hinj : Injective (IsStandardSphere.mark U d hd) := fun j k h =>
    Fin.ext (IsStandardSphere.point_injective _ (congrArg MarkedPoint.pt h))
  let m : Fin (standardSphere U d hd h0).toOther.numPoints ≃ Fin U.length :=
    (standardSphere U d hd h0).markEquiv.trans (Equiv.ofInjective _ hinj).symm
  have hm : ∀ p, (standardSphere U d hd h0).mark p = IsStandardSphere.mark U d hd (m p) := fun p =>
    (Equiv.apply_ofInjective_symm hinj _).symm
  let D := (sphereRestrict h.norm_turn).trans L
  have hD : IsOrientationPreserving (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2)
      D :=
    hL.positive.comp (isOrientationPreserving_sphereRestrict h.norm_turn h.south)
      (L.mdifferentiable (by simp)) ((sphereRestrict h.norm_turn).mdifferentiable (by simp))
  have hpt : ∀ j, R.point j = ⟨D (IsStandardSphere.mark U d hd (Fin.cast hn j)).pt,
      differential (𝓡 2) (𝓡 2) D (IsStandardSphere.mark U d hd (Fin.cast hn j)).pt
        (if (IsStandardSphere.mark U d hd (Fin.cast hn j)).positive then
          (IsStandardSphere.mark U d hd (Fin.cast hn j)).vec
        else -(IsStandardSphere.mark U d hd (Fin.cast hn j)).vec)⟩ := fun j => by
    set M := IsStandardSphere.mark U d hd (Fin.cast hn j) with hM
    have h1 : (⟨sphereRestrict h.norm_turn M.pt, differential (𝓡 2) (𝓡 2)
        (sphereRestrict h.norm_turn) M.pt (if M.positive then M.vec else -M.vec)⟩ :
          TangentBundle (𝓡 2) (UnitSphere 2)) = ⟨axisPoint (legAxis R.ends.length j),
        differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[legAxis R.ends.length j, 0]
          (EuclideanSpace.single 0 1)⟩ := by
      have hp : M.pt.1 = embedding !₂[realAxis R.ends.length (j + 1), 0] :=
        (coe_standardPoint _ _).trans
          (congrArg (fun n => embedding !₂[realAxis n ((j : ℕ) + 1), 0]) hn.symm)
      have hv : sphereIncl M.pt (if M.positive then M.vec else -M.vec) =
          !₂[0, if (R.ends.get j).2 then 1 else -1, 0] := by
        have h1 : sphereIncl M.pt M.vec = EuclideanSpace.single 1 1 :=
          spaceVector_sphereTangent _ _ (inner_single_one (IsStandardSphere.point_apply_one _ _))
        have h2 : (R.ends.get j).2 = M.positive := congrArg Prod.snd (hend j)
        rw [h2]
        cases M.positive
        · refine (map_neg (sphereIncl M.pt) M.vec).trans ((congrArg Neg.neg h1).trans ?_)
          ext i
          fin_cases i <;> simp
        · refine h1.trans ?_
          ext i
          fin_cases i <;> simp
      refine tangentBundle_sphere_ext ((congrArg Ψ hp).trans (h.point j))
        ((sphereIncl_differential_sphereRestrict _ _ _).trans ?_)
      refine (congrArg₂ (fun x v => fderiv ℝ Ψ x v) hp hv).trans ((h.vector j).trans ?_)
      exact (sphereIncl_differential_point _ _).symm
    have h2 := congrArg (tangentMap (𝓡 2) (𝓡 2) L) h1
    have h3 := mfderiv_comp M.pt ((L.contMDiff _).mdifferentiableAt (by simp))
      (((sphereRestrict h.norm_turn).contMDiff M.pt).mdifferentiableAt (by simp))
    refine Eq.trans ?_ (h2.symm.trans ?_)
    · exact Bundle.TotalSpace.ext (hL.point_eq j).symm (heq_of_eq (hL.vector_eq j).symm)
    · exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun h3 _).symm)
  refine exists_relabelling_of_diffeomorph _ R D ?_ ?_ (m.trans (finCongr hn.symm)) (fun p => ?_)
    (fun p => ?_) fun p => ?_
  · show IsOrientationPreserving (Manifold.sphereOrientation 2).toOther _ D
    rw [Manifold.toOther_sphereOrientation]
    exact hD
  · have hb : D bottomPole = southPole := by
      have h1 : bottomPole = southPole := Subtype.ext coe_southPole.symm
      have h2 : sphereRestrict h.norm_turn southPole = southPole :=
        Subtype.ext ((congrArg Ψ coe_southPole).trans
          (h.south.self_of_nhds.trans coe_southPole.symm))
      exact (congrArg D h1).trans ((congrArg L h2).trans hs)
    exact (congrArg (D '' ·) (range_const (ι := Fin 1) (c := bottomPole))).trans
      (image_singleton.trans (congrArg singleton hb))
  · have aux : ∀ M M' : MarkedPoint r (BordismB.ClosedOrientedManifold.sphere 2), M = M' →
        (⟨D M.pt, differential (𝓡 2) (𝓡 2) D M.pt (if M.positive then M.vec else -M.vec)⟩ :
          TangentBundle (𝓡 2) (UnitSphere 2)) =
          ⟨D M'.pt, differential (𝓡 2) (𝓡 2) D M'.pt
            (if M'.positive then M'.vec else -M'.vec)⟩ := by
      rintro M _ rfl
      rfl
    exact (hpt _).trans (aux _ _ (hm p).symm)
  · rw [hm]
    exact hend _
  · rw [hm]
    exact hdeg _

end Links5

end
