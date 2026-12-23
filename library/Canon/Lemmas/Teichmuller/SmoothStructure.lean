/-
The smooth structure of a surface uniformised by a Fuchsian group.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Teichmuller.HyperboloidCoordinates
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Lemmas.Teichmuller.PlaneOrientation
import Canon.Teichmuller.Uniformization

/-!
# The smooth structure of a quotient of the hyperbolic plane

The quotient of the upper half-plane by a Fuchsian group acting freely is a Hausdorff space and an
orientable smooth surface, and the projection is a local diffeomorphism.

* `Teichmuller.IsUniformization.t2Space`: the quotient is Hausdorff.
* `Teichmuller.IsUniformization.exists_isLocalDiffeomorph`: the smooth structure.
-/

open UpperHalfPlane Topology Filter
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Teichmuller

attribute [local instance] isManifold_real

/-- A Möbius transformation of the upper half-plane is smooth over the real numbers. -/
theorem contMDiff_sl2_smul (g : SL(2, ℝ)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℍ => g • z := by
  intro z
  refine contMDiffAt_iff_target.2 ⟨(continuous_const_smul g).continuousAt, ?_⟩
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => (((g 0 0 : ℝ) : ℂ) * w + ((g 0 1 : ℝ) : ℂ)) *
      (((g 1 0 : ℝ) : ℂ) * w + ((g 1 1 : ℝ) : ℂ))⁻¹) z :=
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).mul
      (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).inv (sl2_denom_ne_zero g z))
  exact (h.contMDiffAt.comp z contMDiffAt_extChartAt).congr_of_eventuallyEq
    (.of_forall fun w => sl2_smul_coe g w)

/-- The upper half-plane is orientable. -/
theorem isOrientableB_upperHalfPlane : Manifold.IsOrientableB 𝓘(ℝ, ℂ) ℍ :=
  ⟨{ toFun := fun _ => (Module.finBasis ℝ ℂ).orientation
     locally_const := fun x₀ => .of_forall fun x => ⟨LinearEquiv.refl ℝ ℂ, fun v =>
        (tangentCoordChange_self (I := 𝓘(ℝ, ℂ)) (x := x₀) (z := x) (v := v) (by simp)).symm,
        DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := ℂ) _) _⟩ }⟩

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}

/-- A space uniformised by a Fuchsian group is Hausdorff. -/
theorem IsUniformization.t2Space (hp : IsUniformization Δ p) : T2Space S := by
  obtain ⟨hΔ, hquot, hloc, hfib⟩ := hp
  have : IsClosed (Δ : Set SL(2, ℝ)) := Subgroup.isClosed_of_discrete
  have hmk : {q : ℍ × ℍ | p q.1 = p q.2} = (fun q : ℍ × ℍ =>
      ((⟦q.1⟧, ⟦q.2⟧) : Quotient (MulAction.orbitRel Δ ℍ) × Quotient (MulAction.orbitRel Δ ℍ))) ⁻¹'
        Set.diagonal _ := by
    ext ⟨z, w⟩
    change p z = p w ↔ (⟦z⟧ : Quotient (MulAction.orbitRel Δ ℍ)) = ⟦w⟧
    rw [eq_comm, hfib, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩, fun ⟨g, h⟩ => ⟨g, g.2, h⟩⟩
  rw [t2Space_iff_of_isOpenQuotientMap
    ⟨hquot.surjective, hquot.continuous, hloc.isOpenMap⟩, hmk]
  exact isClosed_diagonal.preimage
    ((continuous_quotient_mk'.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp continuous_snd))

/-- A space uniformised by a Fuchsian group is an orientable smooth surface, for which the
projection is a local diffeomorphism. -/
theorem IsUniformization.exists_isLocalDiffeomorph (hp : IsUniformization Δ p) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p ∧ Manifold.IsOrientableB (𝓡 2) S := by
  obtain ⟨-, hquot, hloc, hfib⟩ := hp
  set q : EuclideanSpace ℝ (Fin 2) → S := p ∘ planeCoord.symm with hq
  have hql : IsLocalHomeomorph q := hloc.comp planeCoord.symm.toHomeomorph.isLocalHomeomorph
  have hqs : Function.Surjective q := hquot.surjective.comp planeCoord.symm.surjective
  have hqp : ∀ z, q (planeCoord z) = p z := fun z => congrArg p (planeCoord.symm_apply_apply z)
  have htr : Manifold.HasContMDiffTransitions (𝓡 2) ∞ q := fun x y hxy => by
    obtain ⟨g, hg, hgx⟩ := (hfib _ _).1 hxy
    refine ⟨fun u => planeCoord (g • planeCoord.symm u), (planeCoord.contMDiff.comp
      ((contMDiff_sl2_smul g).comp planeCoord.symm.contMDiff)).contMDiffAt,
      (congrArg planeCoord hgx).trans (planeCoord.apply_symm_apply y), .of_forall fun u => ?_⟩
    rw [hqp]
    exact ((hfib _ _).2 ⟨g, hg, rfl⟩).symm
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S := hql.chartedSpace hqs
  have hM : IsManifold (𝓡 2) ∞ S := Manifold.isManifold_chartedSpace hql hqs htr
  have hpd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p := fun z => by
    have h := (planeCoord.isLocalDiffeomorph z).comp (𝓡 2) S
      (Manifold.isLocalDiffeomorph_chartedSpace hql hqs htr (planeCoord z))
    rwa [show q ∘ planeCoord = p from funext hqp] at h
  obtain ⟨o⟩ := isOrientableB_upperHalfPlane
  obtain ⟨o', -, -⟩ := o.existsUnique_preserves_of_isLocalDiffeomorph (by simp) hpd
    hquot.surjective fun z w h => by
      obtain ⟨g, hg, hgw⟩ := (hfib z w).1 h
      exact ⟨fun u => g • u, hgw, .of_forall fun u => ((hfib _ _).2 ⟨g, hg, rfl⟩).symm,
        (hasMFDerivAt_smul g z).mdifferentiableAt, preservesAt_smul o (by simp) z⟩
  exact ⟨_, hM, hpd, ⟨o'⟩⟩

end Teichmuller
