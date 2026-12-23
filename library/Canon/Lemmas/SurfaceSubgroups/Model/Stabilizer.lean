import Canon.Lemmas.SurfaceSubgroups.Model.Cover
import Canon.Lemmas.SurfaceSubgroups.Model.Discrete
import Canon.Lemmas.SurfaceSubgroups.PlaneSurfaceGroup

/-!
# The stabiliser of a foot is a surface group

The model group permutes the finitely many feet, so the stabiliser of a foot has finite index. It
acts faithfully and discretely on the plane, and since the translates of a segment about a half
cuff cover the plane it does so cocompactly: without torsion it is a surface group.

## Main results

* `SurfaceSubgroups.GluedPants.finiteIndex_footStabilizer`: the finite index.
* `SurfaceSubgroups.GluedPants.isSurfaceGroup_footStabilizer`: the surface group.
-/

open scoped MatrixGroups
open Matrix UpperHalfPlane

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (realTranslation)

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)} (S : GluedPants Γ) (R : ℝ)

/-- The elements of the model group that keep a foot. -/
def footStabilizer (x : S.Foot) : Subgroup (Moves S.Foot) :=
  S.modelGroup R ⊓ (MulAction.stabilizer (Equiv.Perm S.Foot) x).comap
    (SemidirectProduct.rightHom.comp (MonoidHom.snd _ _))

theorem mem_footStabilizer {x : S.Foot} {δ : Moves S.Foot} :
    δ ∈ S.footStabilizer R x ↔ δ ∈ S.modelGroup R ∧ δ.next x = x := by
  refine and_congr_right fun _ => ?_
  show δ.2.right x = x ↔ δ.2.right⁻¹ x = x
  rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]

/-- The stabiliser of a foot has finite index. -/
theorem finiteIndex_footStabilizer (x : S.Foot) :
    ((S.footStabilizer R x).subgroupOf (S.modelGroup R)).FiniteIndex := by
  let φ : S.modelGroup R →* Equiv.Perm S.Foot :=
    (SemidirectProduct.rightHom.comp (MonoidHom.snd _ _)).comp (S.modelGroup R).subtype
  refine Subgroup.finiteIndex_of_le (H := φ.ker) fun δ hδ => ?_
  refine ⟨δ.2, ?_⟩
  show φ δ x = x
  rw [MonoidHom.mem_ker.1 hδ, Equiv.Perm.one_apply]

/-- The moves of the plane have their classes in the plane part of the model group. -/
theorem toPSL_mem_map_fst {M : SL(2, ℝ)}
    (hM : M ∈ Subgroup.closure ({seamMove R, realTranslation R, gluingMove, -1} : Set SL(2, ℝ))) :
    toPSL M ∈ (S.modelGroup R).map (MonoidHom.fst _ _) := by
  refine (Subgroup.closure_le (K := ((S.modelGroup R).map (MonoidHom.fst _ _)).comap
    (QuotientGroup.mk' _))).2 ?_ hM
  rintro g (rfl | rfl | rfl | rfl)
  · exact ⟨S.across R, Subgroup.subset_closure (by simp), rfl⟩
  · exact ⟨S.half R, Subgroup.subset_closure (by simp), rfl⟩
  · exact ⟨S.glue, Subgroup.subset_closure (by simp), rfl⟩
  · show toPSL (-1 : SL(2, ℝ)) ∈ (S.modelGroup R).map (MonoidHom.fst _ _)
    rw [toPSL_neg]
    exact one_mem _

/-- The band about a half cuff is compact. -/
theorem isCompact_band :
    IsCompact ((fun p : ℝ × ℝ => (realTranslation p.1 * normalMove p.2) • UpperHalfPlane.I) ''
      Set.Icc (-R) 0 ×ˢ Set.Icc (-1) 1) := by
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  have hc : ∀ {f : ℝ → SL(2, ℝ)}, (∀ i j, Continuous fun t => f t i j) → Continuous f :=
    fun h => continuous_induced_rng.2 (continuous_matrix h)
  have hM : Continuous fun p : ℝ × ℝ => realTranslation p.1 * normalMove p.2 := by
    have hT : Continuous realTranslation := hc fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    have hN : Continuous normalMove := hc fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    exact (hT.comp continuous_fst).mul (hN.comp continuous_snd)
  fun_prop

variable {R}

/-- The stabiliser of a foot, if without torsion, is a surface group. -/
theorem isSurfaceGroup_footStabilizer (hR : 20 ≤ R) (hhex : S.ClosesUp) (x : S.Foot)
    (htf : ∀ g : S.footStabilizer R x, IsOfFinOrder g → g = 1) :
    IsSurfaceGroup (S.footStabilizer R x) := by
  let ρ : S.footStabilizer R x →* PSL(2, ℝ) :=
    (MonoidHom.fst _ _).comp (S.footStabilizer R x).subtype
  let ψ : S.modelGroup R →* PSL(2, ℝ) := (MonoidHom.fst _ _).comp (S.modelGroup R).subtype
  have hρ : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun g hg =>
    Subtype.ext (S.eq_one_of_fst_eq_one hR hhex g.2.1 hg)
  have hd : DiscreteTopology ρ.range := by
    have := S.discreteTopology_map_fst hR hhex
    exact DiscreteTopology.of_subset this fun q ⟨g, hg⟩ => ⟨g, g.2.1, hg⟩
  let : MulAction (S.modelGroup R) ℍ :=
    MulAction.compHom ℍ (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp ψ)
  have hsmul : ∀ (g : S.modelGroup R) (M : SL(2, ℝ)) (w : ℍ),
      (M : PSL(2, ℝ)) = ψ g → g • w = M • w := fun g M w hM => by
    show Matrix.ProjectiveSpecialLinearGroup.toPGL (ψ g) • w = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ w
  have : ContinuousConstSMul (S.modelGroup R) ℍ := ⟨fun g => by
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ψ g)
    simpa only [hsmul g M _ hM] using continuous_const_smul M⟩
  have := S.finiteIndex_footStabilizer R x
  obtain ⟨L, hL, hLG⟩ := exists_isCompact_smul_mem_of_finiteIndex
    ((S.footStabilizer R x).subgroupOf (S.modelGroup R)) (isCompact_band R) fun z => by
      obtain ⟨M, hM, s, hs, t, ht, rfl⟩ := exists_moves_eq hR z
      obtain ⟨δ, hδ, hδM⟩ := S.toPSL_mem_map_fst R (inv_mem hM)
      refine ⟨⟨δ, hδ⟩, (s, t), ⟨hs, abs_le.1 ht⟩, ?_⟩
      rw [hsmul ⟨δ, hδ⟩ M⁻¹ _ hδM.symm, ← mul_smul, ← mul_assoc, inv_mul_cancel_left]
  refine isSurfaceGroup_of_fuchsian ρ hρ hd htf hL fun z => ?_
  obtain ⟨h, hh, hz⟩ := hLG z
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ψ h)
  exact ⟨⟨h, hh⟩, M, hM, hsmul h M z hM ▸ hz⟩

end GluedPants

end SurfaceSubgroups
