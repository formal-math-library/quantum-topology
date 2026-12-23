import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve

/-!
# Torsors on a curve over an affine base, on two charts

For a two-chart curve `C` over `k` and `G = Spec H` a family over `R` of `G`-torsors on the curve
is a torsor algebra over each of the rings `R ⊗ A₀`, `R ⊗ A₁`, `R ⊗ A`, with equivariant
restriction maps; these are then base changes. A comatrix `c` of `H` gives the vector bundle with
rows `v`, `ρ (v j) = ∑ v i ⊗ c i j`, and a twist `m` its Čech complex `(p, q) ↦ p - tᵐ q`. A
frame of the twisted bundle is a family of global sections through which every one is written
uniquely.

* `HopfAlgebra.AffineTorsor.rows`: the bundle of a comatrix of an affine torsor.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B']

variable {n : ℕ} (c : Fin n → Fin n → H)

/-- The sections of the bundle associated with a comatrix. -/
def rows (P : AffineTorsor k H B) : Submodule B (Fin n → P) :=
  P.isAlgebraCoaction.equivariantRows c P.isTorsor.isInvariantOver

variable {c}

/-- A map of torsors carries sections to sections. -/
theorem Hom.comp_mem_rows {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom φ P P') {v : Fin n → P} (hv : v ∈ P.rows c) : f.toAlgHom ∘ v ∈ P'.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have h := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j
  rw [Function.comp_apply, ← AlgHom.toLinearMap_apply, ← f.isEquivariant.apply, h, map_sum]
  simp

/-- The map of sections of the associated bundles induced by a map of torsors. -/
def Hom.mapRows {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom φ P P') : P.rows c →ₗ[k] P'.rows c where
  toFun v := ⟨f.toAlgHom ∘ v, f.comp_mem_rows v.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add f.toAlgHom _ _)
  map_smul' r _ := Subtype.ext (funext fun _ ↦ _root_.map_smul f.toAlgHom r _)

/-- The map of sections is semilinear. -/
theorem Hom.mapRows_smul {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom φ P P') (b : B) (v : P.rows c) : f.mapRows (b • v) = φ b • f.mapRows v :=
  Subtype.ext (funext fun j ↦ by simp [mapRows, Algebra.smul_def, f.map_algebraMap])

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor
