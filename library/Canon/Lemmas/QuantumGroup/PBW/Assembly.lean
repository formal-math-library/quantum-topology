/-
From spanning independent families of the positive and negative parts to bases of a quantum group.
-/
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.PBW.TriangularBasis

/-!
# Bases of a quantum group from families spanning its positive and negative parts

Let `U = U_q(𝔤)` be a quantum group over a field `k`.  A basis of the negative part `U⁻` and a
basis of the positive part `U⁺` give the basis `x_n K_μ y_m` of `U`
(`Uq.exists_basis_mul_K_mul`).  This file states this for families given in `U` that are
linearly independent and span the two parts, and for the ordered monomials in the root vectors
of a word: the last, formal step of the Poincaré-Birkhoff-Witt theorem.

## Main results

* `QuantumGroup.Uq.exists_basis_of_span_eq`: the three bases, for arbitrary families.
* `QuantumGroup.Uq.exists_basis_pbwMonomial`: the three bases of ordered monomials.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- A linearly independent family that spans a subalgebra is a basis of the subalgebra. -/
theorem exists_basis_subalgebra {A : Type*} [Ring A] [Algebra k A] (S : Subalgebra k A)
    {ι : Type*} (v : ι → A) (hv : LinearIndependent k v)
    (hs : Submodule.span k (Set.range v) = Subalgebra.toSubmodule S) :
    ∃ b : Module.Basis ι k S, ∀ i, (b i : A) = v i := by
  refine ⟨((Module.Basis.span hv).map (LinearEquiv.ofEq _ _ hs)).map S.toSubmoduleEquiv,
    fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

/-- Bases of the negative part, of the positive part and of the quantum group, from a linearly
independent family `f` spanning the negative part and a linearly independent family `e`
spanning the positive part: the products `f n * K μ * e m` form a basis of the quantum group,
by the triangular decomposition. -/
theorem exists_basis_of_span_eq {ι κ : Type*} (e : ι → Uq k q R) (f : κ → Uq k q R)
    (he : LinearIndependent k e)
    (hes : Submodule.span k (Set.range e) = Subalgebra.toSubmodule (posPart k q R))
    (hf : LinearIndependent k f)
    (hfs : Submodule.span k (Set.range f) = Subalgebra.toSubmodule (negPart k q R)) :
    (∃ b : Module.Basis κ k (negPart k q R), ∀ n, (b n : Uq k q R) = f n) ∧
    (∃ b : Module.Basis ι k (posPart k q R), ∀ m, (b m : Uq k q R) = e m) ∧
    ∃ b : Module.Basis (κ × Λ × ι) k (Uq k q R),
      ∀ n μ m, b (n, μ, m) = f n * K k q R μ * e m := by
  obtain ⟨bF, hbF⟩ := exists_basis_subalgebra k (negPart k q R) f hf hfs
  obtain ⟨bE, hbE⟩ := exists_basis_subalgebra k (posPart k q R) e he hes
  obtain ⟨b, hb⟩ := exists_basis_mul_K_mul k q R bF bE
  exact ⟨⟨bF, hbF⟩, ⟨bE, hbE⟩, b, fun n μ m => by rw [hb, hbF, hbE]⟩

/-- Bases of ordered monomials: if the ordered monomials in the root vectors `e_r` of a word
are linearly independent and span the positive part, and likewise the ordered monomials in the
root vectors `f_r` for the negative part, then they are bases of the two parts and the products
`f^n * K μ * e^m` form a basis of the quantum group. -/
theorem exists_basis_pbwMonomial [DecidableEq I] (C : CartanDatum I) (w : List I)
    (he : LinearIndependent k (pbwMonomialE q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w))
    (hes : Submodule.span k (Set.range (pbwMonomialE q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) =
      Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)))
    (hf : LinearIndependent k (pbwMonomialF q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w))
    (hfs : Submodule.span k (Set.range (pbwMonomialF q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) =
      Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C))) :
    (∃ b : Module.Basis (Fin w.length → ℕ) k (negPart k q (RootDatum.rootLattice C)),
      ∀ n : Fin w.length → ℕ, (b n : Uq k q (RootDatum.rootLattice C)) =
        pbwMonomialF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n) ∧
    (∃ b : Module.Basis (Fin w.length → ℕ) k (posPart k q (RootDatum.rootLattice C)),
      ∀ m : Fin w.length → ℕ, (b m : Uq k q (RootDatum.rootLattice C)) =
        pbwMonomialE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m) ∧
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
        (Uq k q (RootDatum.rootLattice C)),
      ∀ (n : Fin w.length → ℕ) (j : I →₀ ℤ) (m : Fin w.length → ℕ), b (n, j, m) =
        pbwMonomialF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n *
        K k q (RootDatum.rootLattice C) j *
        pbwMonomialE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m :=
  exists_basis_of_span_eq k q (RootDatum.rootLattice C) _ _ he hes hf hfs

end Uq

end QuantumGroup
