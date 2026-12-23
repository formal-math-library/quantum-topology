import Canon.Other.Proofs.Lemmas.Manifold.CollaredDomain

/-!
# Inclusions of collared domains

A collared domain inside another one includes into it smoothly, with injective differentials and
preserving the orientation of space.

## Main definitions

* `Canon.Manifold.CollaredDomain.incl`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Manifold.CollaredDomain

variable {d : ℕ} {T T' : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin d)) T]
  [IsManifold (𝓡 d) ∞ T] [TopologicalSpace T'] [ChartedSpace (EuclideanSpace ℝ (Fin d)) T']
  [IsManifold (𝓡 d) ∞ T'] [Nonempty T'] {D : CollaredDomain d T} {D' : CollaredDomain d T'}
  (h : D.carrier ⊆ D'.carrier)

/-- A domain inside a larger one. -/
def incl (_h : D.carrier ⊆ D'.carrier) (z : D.Space) : D'.Space := D'.retract (D.val z)

omit [IsManifold (𝓡 d) ∞ T] [IsManifold (𝓡 d) ∞ T'] in
theorem val_incl (z : D.Space) : D'.val (incl h z) = D.val z :=
  D'.val_retract (h (D.val_mem z))

omit [IsManifold (𝓡 d) ∞ T] [IsManifold (𝓡 d) ∞ T'] in
theorem injective_incl : Injective (incl h) := fun z w e ↦
  D.val_injective ((val_incl h z).symm.trans ((congrArg D'.val e).trans (val_incl h w)))

omit [IsManifold (𝓡 d) ∞ T] [IsManifold (𝓡 d) ∞ T'] in
theorem range_incl : range (incl h) = D'.val ⁻¹' D.carrier := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    show D'.val (incl h z) ∈ D.carrier
    rw [val_incl h z]
    exact D.val_mem z
  · intro hw
    obtain ⟨z, hz⟩ := D.range_val.ge hw
    exact ⟨z, D'.val_injective ((val_incl h z).trans hz)⟩

theorem contMDiff_incl :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (incl h) :=
  D'.contMDiffOn_retract.comp_contMDiff D.contMDiff_val fun z ↦ h (D.val_mem z)

theorem differential_val_incl (z : D.Space)
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) D'.val (incl h z)
        (differential ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (incl h) z v) =
      differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) D.val z v := by
  have e := mfderiv_comp z ((D'.contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_incl h z).mdifferentiableAt (by simp))
  rw [show D'.val ∘ incl h = D.val from funext (val_incl h)] at e
  exact (DFunLike.congr_fun e v).symm

theorem injective_differential_incl (z : D.Space) :
    Injective (differential ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (incl h) z) := by
  intro u v e
  refine (D.bijective_differential_val z).1 ?_
  rw [← differential_val_incl h, ← differential_val_incl h, e]

theorem isOrientationPreserving_incl :
    IsOrientationPreserving D.orientation D'.orientation (incl h) := fun z ↦
  PreservesOrientationAt.of_comp_left (g := D'.val) (o'' := standardOrientation (d + 1))
    (D'.isOrientationPreserving_val _)
    ((show D.val = D'.val ∘ incl h from funext fun z ↦ (val_incl h z).symm) ▸
      D.isOrientationPreserving_val z)
    ((D'.contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_incl h z).mdifferentiableAt (by simp))

end Canon.Manifold.CollaredDomain

end
