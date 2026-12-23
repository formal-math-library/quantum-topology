/-
Averages of functions and of rows on a torsor.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Rows
import Canon.Lemmas.InvariantTheory.Comodule.Algebra

/-!
# Averages on a torsor

For a linearly reductive group the functions on a torsor have an average on the base, and the rows
of functions have one in the associated bundle.

## Main definitions

* `HopfAlgebra.AffineTorsor.average`: the average of a function.
* `HopfAlgebra.AffineTorsor.rowAverage`: the average of a row.
-/

noncomputable section

open TensorProduct

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n : ℕ} {c : Fin n → Fin n → H} {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ) (P : AffineTorsor k H B)

/-- The average of a function on a torsor, a function on the base. -/
def average : P →ₗ[B] B :=
  (LinearEquiv.ofInjective (Algebra.linearMap B P) P.algebraMap_injective).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _
      { toFun := P.coaction.reynolds μ
        map_add' := map_add _
        map_smul' b f := by
          rw [Algebra.smul_def, P.isAlgebraCoaction.reynolds_mul μ (P.isTorsor.isInvariantOver b),
            RingHom.id_apply, Algebra.smul_def] }
      fun f ↦ P.isTorsor.mem_range_algebraMap (P.coaction.reynolds_mem_invariants hμ f)

/-- The average as a function on the torsor. -/
theorem algebraMap_average (f : P) :
    algebraMap B P (P.average hμ f) = P.coaction.reynolds μ f :=
  LinearEquiv.ofInjective_symm_apply (f := Algebra.linearMap B P) (h := P.algebraMap_injective) _

/-- The average of a function on the base. -/
@[simp]
theorem average_algebraMap (b : B) : P.average hμ (algebraMap B P b) = b :=
  P.algebraMap_injective ((P.algebraMap_average hμ _).trans
    (P.coaction.reynolds_of_mem hμ (P.isTorsor.isInvariantOver b)))

variable {P} in
/-- Maps of torsors keep averages. -/
theorem Hom.average_apply {φ : B →ₐ[k] B'} {P' : AffineTorsor k H B'} (g : Hom φ P P') (f : P) :
    P'.average hμ (g.toAlgHom f) = φ (P.average hμ f) := by
  refine P'.algebraMap_injective ?_
  rw [algebraMap_average, ← g.map_algebraMap, algebraMap_average]
  exact (g.isEquivariant.reynolds_apply μ f).symm

variable (hc : FDComod.IsComatrix (k := k) c)

/-- The sections of an associated bundle form a basis of the rows of functions. -/
def rowsEquiv : P ⊗[B] P.rows c ≃ₗ[P] Fin n → P :=
  .ofBijective _ (P.isTorsor.bijective_rowsMap hc)

/-- Multiples of sections as rows. -/
theorem rowsEquiv_tmul (f : P) (v : P.rows c) : P.rowsEquiv hc (f ⊗ₜ v) = f • (v : Fin n → P) :=
  P.isTorsor.rowsMap_tmul f v

include hc in
/-- An additive property of rows of functions holds if it does for multiples of sections. -/
theorem rows_induction {motive : (Fin n → P) → Prop} (zero : motive 0)
    (add : ∀ v w, motive v → motive w → motive (v + w))
    (smul : ∀ (f : P) (v : P.rows c), motive (f • (v : Fin n → P))) (w : Fin n → P) :
    motive w := by
  obtain ⟨z, rfl⟩ := (P.rowsEquiv hc).surjective w
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul f v => rw [rowsEquiv_tmul]; exact smul f v

/-- The average of a row of functions, a section of the associated bundle. -/
def rowAverage : (Fin n → P) →ₗ[B] P.rows c :=
  (TensorProduct.lid B (P.rows c)).toLinearMap ∘ₗ (P.average hμ).rTensor (P.rows c) ∘ₗ
    ((P.rowsEquiv hc).restrictScalars B).symm.toLinearMap

/-- The average of a multiple of a section. -/
theorem rowAverage_smul (f : P) (v : P.rows c) :
    P.rowAverage hμ hc (f • (v : Fin n → P)) = P.average hμ f • v := by
  have h : ((P.rowsEquiv hc).restrictScalars B).symm (f • (v : Fin n → P)) = f ⊗ₜ v :=
    (LinearEquiv.symm_apply_eq _).2 (P.rowsEquiv_tmul hc f v).symm
  simp [rowAverage, h]

variable {P} in
/-- Maps of torsors keep averages of rows. -/
theorem Hom.rowAverage_apply {φ : B →ₐ[k] B'} {P' : AffineTorsor k H B'} (g : Hom φ P P')
    (w : Fin n → P) : P'.rowAverage hμ hc (g.toAlgHom ∘ w) = g.mapRows (P.rowAverage hμ hc w) := by
  induction w using P.rows_induction hc with
  | zero =>
    rw [map_zero, map_zero, ← map_zero (P'.rowAverage hμ hc)]
    exact congrArg _ (funext fun _ ↦ map_zero _)
  | add v w hv hw =>
    rw [map_add, map_add, ← hv, ← hw, ← map_add]
    exact congrArg _ (funext fun _ ↦ map_add _ _ _)
  | smul f v =>
    rw [rowAverage_smul, g.mapRows_smul, ← g.average_apply, ← rowAverage_smul]
    exact congrArg _ (funext fun _ ↦ map_mul _ _ _)

end HopfAlgebra.AffineTorsor
