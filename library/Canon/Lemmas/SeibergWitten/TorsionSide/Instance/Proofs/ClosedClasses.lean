/-
Every structure of a manifold with a closed model has a half Chern class.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Winding
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.Model
import Canon.Lemmas.SeibergWitten.HalfClassFibre.SmoothLift
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.ClassExists
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedChamber
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ClosedFields

/-!
# The classes of a closed piece

On a closed piece with a datum every Euler structure has a smooth field, and a field has the
class given by its degrees against the coordinate maps.  A centre is even, since the class zero
is the class of a field, so every degree is an integer and every structure of a manifold
diffeomorphic to the piece has a half Chern class.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.IsCentre.exists_add_self_eq`: centres are even.
* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_isHalfChernClass_of_isCentre`: classes.
-/

universe u

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module AlgebraicTopology SingularHomology
open FloerAnalysis.SpinClass

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}
  {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {Φ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M}

/-- **A centre of a closed piece is even**, as the class zero is the class of a field. -/
theorem IsCentre.exists_add_self_eq {m : P.H} (hm : P.IsCentre m) (hP : P.numEnds = 0)
    (d : P.Data b) (hΦ : P.orientation.Preserves o Φ) : ∃ m₀ : P.H, m₀ + m₀ = m := by
  have := P.compactSpace_of_numEnds_eq_zero hP
  obtain ⟨e, he, w, hw⟩ := exists_isTuraevClass o (singularHomologyCongr ℤ Φ.toHomeomorph 1 0)
  obtain ⟨e', he', u, -, hΦe, hu, -, -⟩ := exists_pullback_of_diffeomorph he Φ w 0
  have h := (isTuraevClass_iff_of_diffeomorph (he := he) (he' := he') hΦ hΦe hu 0).2 hw
  choose k hk using hm b d u (d.isEndField_of_numEnds_eq_zero hP h.2.2.2.1 h.2.2.2.2.1)
  refine ⟨∑ j, -k j • b j, b.ext_elem fun i => ?_⟩
  have hi : (b.coord i m : ℝ) / 2 + k i = 0 :=
    (hk i).symm.trans ((degree_eq_of_isTuraevClass d.isFrame d.orientation_eq h
      (d.contMDiff_circleMap i) (d.isWindingHom_circleMap i)).trans (by simp))
  have hi' : b.coord i m = -k i + -k i := by
    have h2 : (b.coord i m : ℝ) = -(k i : ℝ) + -(k i : ℝ) := by linarith
    exact_mod_cast h2
  simpa [Basis.coord_apply, Finsupp.single_apply] using hi'.symm

namespace Data

variable (d : P.Data b)

/-- The class of a field is given by its degrees against the coordinate maps. -/
theorem isTuraevClass_of_degree_eq [CompactSpace P.carrier] [ConnectedSpace P.carrier]
    {v : P.Field} (hv : IsEndField d.isFrame d.endField v) (g : integralH1 P.carrier)
    (h : ∀ j, d.degree v j = (b.coord j (P.classMap g) : ℝ)) :
    IsTuraevClass P.orientation d.isFrame v g := by
  refine ⟨inferInstance, inferInstance, d.orientation_eq, hv.contMDiff, hv.ne_zero,
      fun θ α hθ hα => ?_⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  have : PathConnectedSpace P.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose g₀ hg₀ using fun j => P.surjective_classMap (b j)
  have hsum : ∀ z, α z = ∑ j, α (g₀ j) * b.coord j (P.classMap z) := by
    intro z
    have h0 : P.classMap (z - ∑ j, b.coord j (P.classMap z) • g₀ j) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero]
      simp only [map_zsmul, hg₀]
      exact (b.sum_repr _).symm
    have h1 := (α.isOfFinAddOrder ((QuotientAddGroup.eq_zero_iff _).1 h0)).eq_zero'
    rw [map_sub, sub_eq_zero, map_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun j _ => by rw [map_zsmul, smul_eq_mul, mul_comm])
  have hsum' : (∑ j, α (g₀ j) • (b.coord j).toAddMonoidHom.comp P.classMap) = α :=
    AddMonoidHom.ext fun z => by
      refine Eq.trans ?_ (hsum z).symm
      simp
  rw [degree_eq_sum P.orientation d.isFrame d.orientation_eq d.isFrame hv.contMDiff hv.ne_zero
    isCompact_univ (fun x hx => absurd (mem_univ x) hx) d.contMDiff_circleMap
    d.isWindingHom_circleMap hθ (fun j => α (g₀ j)) (hsum'.symm ▸ hα), hsum g]
  push_cast
  exact Finset.sum_congr rfl fun j _ => congrArg _ (h j)

include d in
/-- **Every structure has a half Chern class.** -/
theorem exists_isHalfChernClass_of_isCentre (hP : P.numEnds = 0)
    (hΦ : P.orientation.Preserves o Φ) {m : P.H} (hm : P.IsCentre m)
    (S : SmoothEulerStructure (𝓡∂ 3) M) : ∃ c, IsHalfChernClass o S c := by
  have := P.compactSpace_of_numEnds_eq_zero hP
  have : ConnectedSpace P.carrier :=
    Φ.symm.toHomeomorph.surjective.connectedSpace Φ.symm.toHomeomorph.continuous
  obtain ⟨m₀, rfl⟩ := hm.exists_add_self_eq hP d hΦ
  obtain ⟨Ψ, hΨ⟩ := SmoothEulerStructure.exists_pullbackEquiv Φ
  obtain ⟨v, hv, hvf, hS⟩ := d.exists_isEndField_mk_eq hP (Ψ S)
  obtain ⟨g, hg⟩ := P.surjective_classMap (d.fieldClass (m₀ + m₀) v + m₀)
  have hvg : IsTuraevClass P.orientation d.isFrame v g :=
    d.isTuraevClass_of_degree_eq hvf g fun j => by
      rw [hg, map_add, Int.cast_add, hm.coord_fieldClass d hvf, map_add, Int.cast_add]
      ring
  let w : (x : M) → TangentSpace (𝓡∂ 3) x := pushFrame Φ (fun _ : Fin 1 => v) 0
  have hvw : ∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (v x) = w (Φ x) := fun x =>
    (pushFrame_apply Φ (fun _ : Fin 1 => v) 0 x).symm
  have hF : ∀ x i, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (d.frame i x) = pushFrame Φ d.frame i (Φ x) :=
    fun x i => (pushFrame_apply Φ d.frame i x).symm
  obtain ⟨hws, hw0⟩ :=
    (contMDiff_ne_zero_iff_of_diffeomorph hF hvw).1 ⟨hvf.contMDiff, hvf.ne_zero⟩
  have hw : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) w :=
    ⟨hws.continuous, hw0, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩
  have hSw : S = SmoothEulerStructure.mk w hw := by
    refine Ψ.injective (hS.symm.trans ?_)
    rw [hΨ w hw]
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun x => ?_))
    have h : (v (Φ.symm (Φ x)) : EuclideanSpace ℝ (Fin 3)) = v x :=
      congrArg (fun z => (v z : EuclideanSpace ℝ (Fin 3))) (Φ.symm_apply_apply x)
    exact ((field_symm_of_diffeomorph hF hvw (Φ x)).trans h).symm
  exact ⟨_, hSw ▸ isHalfChernClass_of_isTuraevClass (isLocalFrameOn_pushFrame Φ d.isFrame) hΦ hF
    hvw hw hvg⟩

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
