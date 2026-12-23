/-
The torsion of a complex whose scalars are extended in two steps.
-/
import Canon.Lemmas.Algebra.ExtendScalarsComp
import Canon.Lemmas.Torsion.MatrixComplex

/-!
# Torsion and extension of scalars in two steps

Let `C` be a complex of modules over a ring `S`, `ψ : S → Λ` a ring homomorphism to a commutative
ring and `κ : Λ → K` one to a field.  `ExtendScalars.acyclicTorsion_complex_comp`: the torsion of
`K ⊗_{κ ∘ ψ} C` for bases `1 ⊗ x` is the torsion of the complex `K ⊗_κ (Λ ⊗_ψ C)` obtained from
the complex `Λ ⊗_ψ C` of free `Λ`-modules with the bases `1 ⊗ x`.  This reduces torsions with
coefficients in a field to the study of a based complex over an intermediate ring, for instance
a ring of Laurent polynomials inside its field of fractions.
-/

open CategoryTheory

universe u v w

namespace ExtendScalars

variable {S : Type w} [Ring S] {Λ : Type u} [CommRing Λ] (ψ : S →+* Λ) {K : Type u} [Field K]
  (κ : Λ →+* K) (C : ChainComplex (ModuleCat.{v} S) ℕ)

/-- **The torsion of a two-step extension of scalars.**  Let `C` be a complex of modules over a
ring `S`, `ψ : S → Λ` a ring homomorphism to a commutative ring and `κ : Λ → K` one to a field.
If the vectors `1 ⊗ x i j`, for chains `x i j` of `C`, form bases `d` of `Λ ⊗_ψ C` over `Λ` and
bases `c` of `K ⊗_{κ ∘ ψ} C` over `K`, then the torsion of `K ⊗_{κ ∘ ψ} C` for the bases `c` is
the torsion of the complex `K ⊗_κ (Λ ⊗_ψ C)` for the bases `1 ⊗ d i j` induced by the bases `d`
of the complex `Λ ⊗_ψ C` of free `Λ`-modules. -/
theorem acyclicTorsion_complex_comp {n : ℕ → ℕ}
    (d : ∀ i, Module.Basis (Fin (n i)) Λ ((complex ψ C).X i))
    (c : ∀ i, Module.Basis (Fin (n i)) K ((complex (κ.comp ψ) C).X i))
    (x : ∀ i, Fin (n i) → C.X i) (hd : ∀ i j, d i j = mk ψ (x i j))
    (hc : ∀ i j, c i j = mk (κ.comp ψ) (x i j)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    Torsion.acyclicTorsion (complex (κ.comp ψ) C) c =
      Torsion.acyclicTorsion (complex κ (complex ψ C)) (fun i => basis κ (d i)) := by
  have h := Torsion.acyclicTorsion_eq_of_linearEquiv (C := complex (κ.comp ψ) C)
    (C' := complex κ (complex ψ C)) (fun i => basis κ (d i))
    (fun i => compEquiv ψ κ (C.X i)) (fun i y => compEquiv_d ψ κ C (i + 1) i y) m hm
  rw [h]
  congr 1
  funext i
  refine Module.Basis.eq_of_apply_eq fun j => ?_
  refine (hc i j).trans (Eq.symm ?_)
  refine (Module.Basis.map_apply (basis κ (d i)) (compEquiv ψ κ (C.X i)) j).trans ?_
  refine (congrArg (compEquiv ψ κ (C.X i)) (basis_apply κ (d i) j)).trans ?_
  exact (congrArg (fun z => compEquiv ψ κ (C.X i) (mk κ z)) (hd i j)).trans
    (compEquiv_mk_mk ψ κ (C.X i) (x i j))

end ExtendScalars
