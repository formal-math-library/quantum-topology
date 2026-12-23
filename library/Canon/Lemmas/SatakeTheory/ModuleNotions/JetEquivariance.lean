import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.LanglandsStatement.Satake.JetSpaceSmooth
import Canon.Lemmas.SatakeTheory.ModuleNotions.EquivariantStructure
import Canon.Lemmas.SatakeTheory.ModuleNotions.JetAction
import Canon.Lemmas.SatakeTheory.ModuleNotions.TranslationInvariant

/-!
# Invariance under the jets of a group is equivariance

Invariance along two maps does not change under an isomorphism of their source. So invariance along
the maps from the ambient over the jets is invariance along the action of the group of jets and the
projection.

## Main results

* `SatakeTheory.isInvariantAlong_iso_comp_iff`
* `SatakeTheory.JetGroup.isInvariantAlong_ambientAction_iff`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsStatement.MatrixRealisation MonObj MonoidalCategory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

section Isomorphism

variable {X Z Z' : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom] [Smooth Z'.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Invariance along two maps does not change under an isomorphism of their source. -/
theorem isInvariantAlong_iso_comp_iff (hM : isQuasicoherentDModule X M) {a p : Z ⟶ X}
    (e : Z' ≅ Z) : IsInvariantAlong (e.hom ≫ a) (e.hom ≫ p) M ↔ IsInvariantAlong a p M := by
  refine ⟨fun h => ?_, fun h => isInvariantAlong_comp hM h e.hom⟩
  simpa using isInvariantAlong_comp hM h e.inv

end Isomorphism

namespace JetGroup

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

omit [CharZero k] in
/-- The scheme of jets of a smooth group is smooth. -/
theorem smooth_affineJetScheme (m : ℕ) : Smooth (affineJetScheme k H m).hom := by
  have := JetAlgebra.smooth k H m
  exact (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 (RingHom.smooth_algebraMap.2 this)

omit [Algebra.Smooth k H] in
/-- The scheme of jets of a connected smooth group is connected. -/
theorem connectedSpace_affineJetScheme [IsAlgClosed k] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (m : ℕ) :
    ConnectedSpace (affineJetScheme k H m).left := by
  have := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H m
  exact inferInstanceAs (ConnectedSpace (PrimeSpectrum (JetAlgebra k H m)))

/-- **Invariance under the jets**: along the two maps from the ambient over the jets it is
invariance along the action of the group of jets and the projection. -/
theorem isInvariantAlong_ambientAction_iff (ρ : MatrixRealisation k H) (N : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule _ M) :
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M ↔
      IsInvariantAlong γ[affineJetScheme k H (2 * N), ρ.latticeAmbient N k] (snd _ _) M := by
  have := ρ.smooth_latticeAmbient N k
  have := ρ.smooth_latticeAmbient_jets N
  have := smooth_affineJetScheme (k := k) (H := H) (2 * N)
  have : Smooth (affineJetScheme k H (2 * N) ⊗ ρ.latticeAmbient N k).hom := smooth_tensor_hom
  rw [← isInvariantAlong_iso_comp_iff hM (jetAmbientIso ρ N), jetAmbientIso_hom_snd]
  exact iff_of_eq (congrArg (fun f => IsInvariantAlong f _ M)
    ((jetAmbientIso ρ N).hom_inv_id_assoc (ρ.ambientAction N)).symm)

end JetGroup

end SatakeTheory

end
