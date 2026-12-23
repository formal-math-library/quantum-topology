import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction

/-!
# Torus weights in the Lie algebra

For `φ : H → k[X]` the Lie algebra of the torus is the space of the vectors `torusLie φ l`.  The
weight space of a character `α` in `Lie G`, read on points, is the joint eigenspace of the brackets
with these vectors for the eigenvalues `l α`, and these spaces span.

## Main results

* `HopfAlgebra.torusLieHom`: `l ↦ torusLie φ l` as a linear map.
* `HopfAlgebra.range_torusLieHom`: the Lie algebra of the torus.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace SatakeTheory.RankOne.HopfAlgebra

open _root_.HopfAlgebra

section General

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- The vectors of the additive maps `X → k`, as a linear map. -/
def torusLieHom : (X →+ k) →ₗ[k] PointDerivation k H where
  toFun := torusLie φ
  map_add' l m := PointDerivation.ext fun a => by
    rw [map_add, LinearMap.add_apply, toForm_torusLie, toForm_torusLie, toForm_torusLie]
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]; ring
    | single x c => simp [characterForm_single, mul_add]
  map_smul' r l := PointDerivation.ext fun a => by
    rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, toForm_torusLie, toForm_torusLie]
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg, smul_add]
    | single x c => simp [characterForm_single, mul_left_comm]

/-- The value of `torusLieHom`. -/
theorem torusLieHom_apply (l : X →+ k) : torusLieHom φ l = torusLie φ l :=
  rfl

/-- The vectors `torusLie φ l` form the Lie algebra of the torus. -/
theorem range_torusLieHom :
    LinearMap.range (torusLieHom φ) = LinearMap.range (PointDerivation.map φ).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨l, rfl⟩
    exact ⟨PointDerivation.mk (characterForm l) fun f g => characterForm_mul l f g,
      PointDerivation.ext fun _ => rfl⟩
  · rintro _ ⟨x, rfl⟩
    let l : X →+ k := AddMonoidHom.mk'
      (fun χ => PointDerivation.toForm k _ x (AddMonoidAlgebra.single χ 1)) fun χ ψ => by
        rw [← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, PointDerivation.toForm_mul]
        simp [add_comm]
    refine ⟨l, PointDerivation.ext fun a => ?_⟩
    rw [torusLieHom_apply, toForm_torusLie]
    change _ = PointDerivation.toForm k _ x (φ a)
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single χ c =>
      rw [characterForm_single, show AddMonoidAlgebra.single χ c =
        c • AddMonoidAlgebra.single χ (1 : k) by simp, map_smul]
      rfl

end General

end SatakeTheory.RankOne.HopfAlgebra
