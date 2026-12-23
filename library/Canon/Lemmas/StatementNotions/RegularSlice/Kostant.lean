/-
A Kostant slice meets every regular coadjoint orbit transversally in one point.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Legs
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Section
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Transversal
import Canon.Lemmas.StatementNotions.RegularSlice.RegularConjugate
import Canon.StatementNotions.RegularSlice

/-!
# Kostant slices are slices of the regular orbits

The Killing form carries the coadjoint orbits to the adjoint ones, and the centraliser of the
element that represents a linear form has the codimension of the orbit.

## Main results

* `StatementNotions.isRegularSlice_of_isKostantSlice`: Kostant slices meet every regular coadjoint
  orbit transversally in exactly one point.
-/

noncomputable section

open ComplexAlgebraicGroup FurtherTheory.GinzburgKazhdan HopfAlgebra LieAlgebra Module WithConv

namespace StatementNotions

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]

/-- The element that represents a form moved by a point of the group. -/
theorem killingVector_comp_adjoint (ν : Dual ℂ G.LieAlg) (g : G.Point) :
    killingVector (ν ∘ₗ PointDerivation.adjoint g) =
      lieAdjointRepresentation ℂ G.functions (toConv g)⁻¹ (killingVector ν) := by
  refine killingVector.symm.injective (LinearMap.ext fun x ↦ ?_)
  refine (killingForm_killingVector _ x).trans ((killingForm_killingVector ν _).symm.trans ?_)
  refine Eq.trans ?_ (killingForm_adjoint_apply _ _ x).symm
  rw [inv_inv, lieAdjointRepresentation_apply, ofConv_toConv]

/-- The element that represents a tangent vector of a coadjoint orbit. -/
theorem killingVector_comp_ad (ν : Dual ℂ G.LieAlg) (x : G.LieAlg) :
    killingVector (ν ∘ₗ (ad ℂ G.LieAlg x : G.LieAlg →ₗ[ℂ] G.LieAlg)) = ⁅killingVector ν, x⁆ := by
  refine killingVector.symm.injective (LinearMap.ext fun y ↦ ?_)
  refine (killingForm_killingVector _ y).trans ((killingForm_killingVector ν _).symm.trans ?_)
  exact (LieModule.traceForm_apply_lie_apply ℂ _ _ _ x y).symm

/-- The dimension of a coadjoint orbit is the codimension of the centraliser. -/
theorem finrank_orbitTangent_add (ν : Dual ℂ G.LieAlg) :
    finrank ℂ (orbitTangent ν) + finrank ℂ (LinearMap.ker (ad ℂ G.LieAlg (killingVector ν))) =
      finrank ℂ G.LieAlg := by
  let T := (ad ℂ G.LieAlg : G.LieAlg →ₗ[ℂ] Module.End ℂ G.LieAlg).compr₂ ν
  have hT : LinearMap.ker (ad ℂ G.LieAlg (killingVector ν)) = LinearMap.ker T := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.ext_iff]
    exact forall_lie_eq_zero_iff.symm
  rw [hT]
  exact T.finrank_range_add_finrank_ker

omit [IsSemisimple ℂ G.LieAlg] in
/-- **Kostant slices are slices of the regular coadjoint orbits.** -/
theorem isRegularSlice_of_isKostantSlice [ConnectedSpace (PrimeSpectrum G.functions)]
    {S : AffineSubspace ℂ (Dual ℂ G.LieAlg)} (hS : @IsKostantSlice G S) :
    IsRegularSlice S := by
  obtain ⟨_, e, h, f, hehf, hSe⟩ := hS
  intro ν hν
  have hmem {σ : Dual ℂ G.LieAlg} : σ ∈ S ↔ ∃ v, ⁅f, v⁆ = 0 ∧ killingVector σ = e + v := by
    rw [← SetLike.mem_coe, hSe, GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ killingVector.eq_symm_apply
  have hreg : finrank ℂ (LinearMap.ker (ad ℂ G.LieAlg (killingVector ν))) ≤ rank ℂ G.LieAlg := by
    have h1 := finrank_orbitTangent_add (killingVector.symm e)
    have h2 := finrank_orbitTangent_add ν
    have h3 := hν (killingVector.symm e)
    rw [LinearEquiv.apply_symm_apply, hehf.2] at h1
    omega
  obtain ⟨g, v, hv, hg⟩ := exists_adjoint_eq_add hehf.1 hehf.2 hreg
  obtain ⟨σ, hσ⟩ := killingVector.surjective (e + v)
  refine ⟨σ, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hmem.2 ⟨v, hv, hσ⟩, (g⁻¹).ofConv, ?_⟩, ?_⟩, ?_⟩
  · refine killingVector.injective ?_
    rw [killingVector_comp_adjoint, toConv_ofConv, inv_inv, hg, hσ]
  · rintro _ ⟨hσ', g', rfl⟩
    obtain ⟨v', hv', h'⟩ := hmem.1 hσ'
    refine killingVector.injective ?_
    rw [h', hσ, FurtherTheory.KostantSection.eq_of_adjoint_eq hehf.1 hehf.2 hv hv'
      (g := (toConv g')⁻¹ * g⁻¹) (by
        rw [← hg, map_mul, Module.End.mul_apply, Representation.inv_self_apply,
          ← killingVector_comp_adjoint, h'])]
  · refine Submodule.codisjoint_iff_exists_add_eq.2 fun η ↦ ?_
    obtain ⟨a, x, ha, hax⟩ := exists_add_lie_lie ℂ hehf.1 hv (killingVector η)
    obtain ⟨α, rfl⟩ := killingVector.surjective a
    obtain ⟨ε, rfl⟩ := killingVector.surjective e
    have h1 := S.vsub_mem_direction (hmem.2 ⟨_, ha, map_add killingVector ε α⟩)
      (hmem.2 ⟨0, lie_zero f, (add_zero _).symm⟩)
    rw [vsub_eq_sub, add_sub_cancel_left] at h1
    refine ⟨α, _, h1, ⟨⁅f, x⁆, rfl⟩, killingVector.injective ?_⟩
    rw [map_add, hax, ← hσ]
    exact congrArg _ (killingVector_comp_ad σ ⁅f, x⁆)

end StatementNotions
