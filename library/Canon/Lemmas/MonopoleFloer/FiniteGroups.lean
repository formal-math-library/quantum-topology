/-
Finitely generated monopole Floer groups.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Homology

/-!
# Finitely generated monopole Floer groups

A spin-c structure whose first Chern class is not torsion has finitely many solutions up to gauge
for a generic perturbation, all of them irreducible, so its monopole Floer group is finitely
generated.  Completing such a group in the direction of negative degrees changes nothing.

## Main results

* `MonopoleFloer.IsCheckHomology.finite`: the groups with a Chern class that is not torsion.
* `Sutured.SuturedManifold.Closure.isMonopoleHomology_iff_finite`: those in the sutured monopole
  homology of a closure.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open FurtherProofs.MonopoleKnot

namespace MonopoleFloer

/-- A quotient of a submodule of a finitely generated abelian group is finitely generated. -/
theorem finite_quotient {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [IsNoetherian ℤ M] (Z : Submodule A M) (B : Submodule A Z) : Module.Finite ℤ (Z ⧸ B) :=
  have : Module.Finite ℤ Z :=
    .of_injective Z.subtype.toAddMonoidHom.toIntLinearMap Subtype.coe_injective
  .of_surjective B.mkQ.toAddMonoidHom.toIntLinearMap B.mkQ_surjective

/-- The homology of a matrix with finitely many rows is finitely generated. -/
theorem finite_matrixModuleHomology {G : Type} [Finite G] (k v : G → G → ℤ) :
    Module.Finite ℤ (matrixModuleHomology k v) :=
  have : IsNoetherian ℤ (Module.AEval' (matrixEndomorphism v)) :=
    isNoetherian_of_linearEquiv
      (Module.AEval'.of (matrixEndomorphism v)).toAddEquiv.toIntLinearEquiv
  finite_quotient _ _

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ : Y → ℂ} {k : ℤ}

/-- **The monopole Floer group is finitely generated** if the first Chern class is not torsion. -/
theorem IsCheckHomology.finite {V : ModuleCat.{0} ℤ[X]} (hV : IsCheckHomology o s V) (hk : k ≠ 0)
    (hθ : HasChernValue o s θ k) : Module.Finite ℤ V := by
  have := hV.1
  obtain ⟨e, he, N, m, -, -, -, ⟨f⟩⟩ := exists_floerData hk hθ hV
  have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
  have := finite_matrixModuleHomology N.count m
  exact Module.Finite.equiv f.toAddEquiv.toIntLinearEquiv

end MonopoleFloer

namespace Sutured.SuturedManifold.Closure

open MonopoleFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ}

/-- **The sutured monopole homology of a closure is a sum of finitely generated groups**, one for
each spin-c structure whose first Chern class has the value `2g - 2` on `R̄`.  These groups are
complete, so the sum is also that of the completed groups. -/
theorem isMonopoleHomology_iff_finite (C : γ.Closure oY n) (V : ModuleCat.{0} ℤ) :
    C.IsMonopoleHomology V ↔ IsConnected C.fibreSurface.carrier ∧ 1 < C.fibreSurface.genus ∧
      ∃ A : C.spincStructures → ModuleCat.{0} ℤ[X],
        (∀ s, IsCheckHomology oY s.1 (A s) ∧ Module.Finite ℤ (A s)) ∧
          Nonempty ((⨁ s, A s) ≃ₗ[ℤ] V) :=
  and_congr_right fun _ => and_congr_right fun hg => exists_congr fun _ => and_congr_left fun _ =>
    forall_congr' fun s => (and_iff_left_of_imp fun hA => hA.finite (by omega) s.2).symm

end Sutured.SuturedManifold.Closure
