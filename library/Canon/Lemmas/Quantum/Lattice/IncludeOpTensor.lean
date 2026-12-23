/-
The operators of a volume among those of a larger one: tensoring with the identity.
-/
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The inclusion of volumes is the tensor product with the identity

## Main results

* `Quantum.Lattice.opMatrix_includeOp_eq_kronecker`: an operator `A` of the volume `X` acts on a
  larger volume as the tensor product of `A` with the identity of the other sites.
* `Quantum.Lattice.norm_includeOp`: this identification is isometric.
-/

open scoped Kronecker

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The matrix of the included operator is the Kronecker product `A ⊗ 1` with the identity matrix of
the sites outside `X`, a configuration of `Λ` being a pair of configurations of `X` and of its
complement. -/
theorem opMatrix_includeOp_eq_kronecker {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X) :
    opMatrix (includeOp h A) =
      (opMatrix A ⊗ₖ (1 : Matrix (∀ i : {i : Λ // (i : V) ∉ X}, Fin (d i.1))
        (∀ i : {i : Λ // (i : V) ∉ X}, Fin (d i.1)) ℂ)).submatrix
          (fun u => (fun i => u ⟨i, h i.2⟩, fun i => u i)) fun u =>
            (fun i => u ⟨i, h i.2⟩, fun i => u i) := by
  ext u v
  rw [opMatrix_includeOp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  exact if_congr ⟨fun H => funext fun i => H i i.2, fun H i hi => congrFun H ⟨i, hi⟩⟩ rfl rfl

/-- Different operators of a volume act differently on a larger volume. -/
theorem includeOp_injective (hd : ∀ x, 0 < d x) {X Λ : Finset V} (h : X ⊆ Λ) :
    Function.Injective (includeOp (d := d) h) := by
  refine fun A B hAB => opMatrix_injective (Matrix.ext fun a b => ?_)
  let c : (∀ x : X, Fin (d x)) → ∀ x : Λ, Fin (d x) :=
    fun a x => if hx : (x : V) ∈ X then a ⟨x, hx⟩ else ⟨0, hd x⟩
  have hc : ∀ a, (fun i : X => c a ⟨i, h i.2⟩) = a := fun a => funext fun i => dif_pos i.2
  have hab : ∀ i : Λ, (i : V) ∉ X → c a i = c b i := fun i hi => by simp only [c, dif_neg hi]
  have := congrFun₂ (congrArg opMatrix hAB) (c a) (c b)
  rwa [opMatrix_includeOp, opMatrix_includeOp, if_pos hab, if_pos hab, hc, hc] at this

/-- **The operators of a volume are identified isometrically** with operators of every larger one
when no site is trivial. -/
theorem norm_includeOp (hd : ∀ x, 0 < d x) {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X) :
    ‖includeOp h A‖ = ‖A‖ := by
  rw [← includeHom_apply]
  refine NonUnitalStarAlgHom.norm_map (includeHom h) (fun a b hab => ?_) A
  exact includeOp_injective hd h (by simpa only [includeHom_apply] using hab)

end Quantum.Lattice
