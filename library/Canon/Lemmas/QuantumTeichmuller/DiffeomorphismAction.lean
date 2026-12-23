/-
The action of a homeomorphism on the quantum Teichmüller space does not depend on its lift.
-/
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MappingClassProduct
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.QuantumTeichmuller.MappingClassAction

/-!
# The action of a homeomorphism of the surface on its quantum Teichmüller space

An orientation-preserving homeomorphism of a surface has many lifts to the universal cover, which
differ by deck transformations.  All of them act on the quantum Teichmüller space by the same
automorphism.

## Main results

* `FareySet.isMappingClassAction_iff_of_isSymmetryOver`: two lifts have the same action.
* `FareySet.existsUnique_isMappingClassAction_of_preserves`: the action of a homeomorphism.
-/

namespace FareySet

open IdealTriangulation

section

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ}

/-- Each symmetry of the Farey set has one action. -/
private theorem isMappingClassAction_iff {Φ : orderNormalizer G C}
    {Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ} :
    IsMappingClassAction κ Φ Ψ ↔ Ψ = symmAction κ Φ := by
  constructor
  · rintro ⟨A, hA, hΨ⟩
    exact eq_symmAction Φ fun x T =>
      (hΨ x T).trans (DFunLike.congr_fun (eq_innerFractionSymmEquiv Φ T (hA T)) _)
  · rintro rfl
    exact ⟨fun T => innerFractionSymmEquiv κ Φ T,
      fun T i hi hi' => innerFractionSymmEquiv_innerFractionGen Φ T i hi hi',
      fun x T => symmAction_apply_smul Φ x T⟩

/-- Two lifts of one homeomorphism of the surface have the same action on its quantum Teichmüller
space. -/
theorem isMappingClassAction_iff_of_isSymmetryOver (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    {Φ Φ' : orderNormalizer G C} (h : IsSymmetryOver p cusp φ Φ) (h' : IsSymmetryOver p cusp φ Φ')
    {Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ} :
    IsMappingClassAction κ Φ Ψ ↔ IsMappingClassAction κ Φ' Ψ := by
  obtain ⟨g, hg⟩ := T.exists_smul_of_isSymmetryOver h h'
  have := T.isFareyAction
  have e : Φ' = smulPerm g * Φ := Subtype.ext (Equiv.ext hg)
  rw [isMappingClassAction_iff, isMappingClassAction_iff, e, symmAction_mul,
    symmAction_eq_refl_of_smul_eq (smulPerm g) (smulPerm_smul g T)]
  exact Iff.rfl

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold (modelWithCornersSelf ℝ ℂ) 1 S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R]

/-- **The action of a homeomorphism.** An orientation-preserving homeomorphism of the surface has
exactly one action on the quantum Teichmüller space, the action of all its lifts. -/
theorem existsUnique_isMappingClassAction_of_preserves
    (o : Manifold.Orientation (modelWithCornersSelf ℝ ℂ) S) (T : IdealTriangulation G p cusp ι)
    (ho : InducesOrientation o p cusp) (κ : Rˣ) (φ : S ≃ₜ S) (hφ : o.Preserves o φ) :
    ∃! Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ,
      ∀ Φ : orderNormalizer G C, IsSymmetryOver p cusp φ Φ → IsMappingClassAction κ Φ Ψ := by
  obtain ⟨Φ₀, h₀⟩ := T.exists_isSymmetryOver ho hφ
  exact ⟨symmAction κ Φ₀, fun Φ h =>
    (isMappingClassAction_iff_of_isSymmetryOver T h₀ h).1 (isMappingClassAction_iff.2 rfl),
    fun Ψ hΨ => isMappingClassAction_iff.1 (hΨ Φ₀ h₀)⟩

end FareySet
