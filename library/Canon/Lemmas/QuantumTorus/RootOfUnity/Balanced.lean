/-
The balanced Chekhov–Fock algebra at a root of unity: rank over the centre and irreducible
representations.
-/
import Canon.Lemmas.QuantumTorus.RootOfUnity.Irrep
import Canon.Lemmas.MatrixRep.Kernel
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Unicity.AlmostAzumaya
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The balanced Chekhov–Fock algebra at a root of unity

Let finitely many triangles have their sides labelled by finitely many edges through
`side : F → Fin 3 → E`, and let `ξ` be a root of unity in an algebraically closed field `k`.  The
balanced Chekhov–Fock algebra `Skein.ChekhovFock.balanced ξ side` is the quantum torus of the
lattice of balanced exponents with the restricted edge form (`Skein.ChekhovFock.balancedEquiv`).
The results on quantum tori at a root of unity therefore give:

* `Skein.ChekhovFock.rankOverCenter_balanced`: its rank over its centre is the index, in the
  lattice of balanced exponents, of the exponents whose monomial is central;
* `Skein.ChekhovFock.nonempty_irrep_balanced`: it has irreducible representations;
* `Skein.ChekhovFock.irrep_balanced_dim_sq`, `Skein.ChekhovFock.irrep_balanced_dim_eq_piDegree`:
  every irreducible representation has dimension `d` with `d ^ 2` the rank over the centre, that
  is, its dimension is the PI-degree.
-/

namespace Skein

namespace ChekhovFock

universe u v w

variable {F : Type w} {E : Type v} [Fintype F]

omit [Fintype F] in
/-- For finitely many edges, the lattice of balanced exponents is finitely generated. -/
theorem fg_balancedExponents [Finite E] (side : F → Fin 3 → E) :
    AddGroup.FG (Surface.balancedExponents side) := by
  have h : Module.Finite ℤ (AddSubgroup.toIntSubmodule (Surface.balancedExponents side)) :=
    inferInstance
  exact Module.Finite.iff_addGroup_fg.1 h

section Ring

variable {R : Type u} [CommRing R]

/-- **Rank of the balanced Chekhov–Fock algebra over its centre.**  Over a domain, at a root of
unity and for finitely many edges, the rank of the balanced Chekhov–Fock algebra over its centre
is the index, in the lattice of balanced exponents, of the subgroup of the exponents `a` with
`ξ ^ (σ a b - σ b a) = 1` for every balanced `b`, where `σ` is the edge form. -/
theorem rankOverCenter_balanced [IsDomain R] [Finite E] (ξ : Rˣ) (hξ : IsOfFinOrder ξ)
    (side : F → Fin 3 → E) :
    Ring.rankOverCenterB (balanced ξ side) =
      (((QuantumTorus.centralExponents ξ (balancedForm side)).index : ℕ) : Cardinal) := by
  have := fg_balancedExponents side
  have hfin : Finite (Surface.balancedExponents side ⧸
      QuantumTorus.centralExponents ξ (balancedForm side)) :=
    QuantumTorus.finite_quotient_centralExponents hξ
  rw [← Ring.rankOverCenter_congr (balancedEquiv ξ side).toRingEquiv]
  exact QuantumTorus.rankOverCenter_eq_index

end Ring

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Irreducible representations of the balanced Chekhov–Fock algebra exist.**  Over an
algebraically closed field, at a root of unity and for finitely many edges, the balanced
Chekhov–Fock algebra has a finite-dimensional irreducible representation. -/
theorem nonempty_irrep_balanced [Finite E] (ξ : kˣ) (hξ : IsOfFinOrder ξ)
    (side : F → Fin 3 → E) : Nonempty (MatrixRep.Irrep k (balanced ξ side)) := by
  have := fg_balancedExponents side
  obtain ⟨y⟩ := QuantumTorus.nonempty_irrep_of_isOfFinOrder (k := k) (ω := balancedForm side) hξ
  obtain ⟨n, ρ, h, -⟩ := MatrixRep.Irrep.exists_mk_eq y
  let φ : balanced ξ side →ₐ[k] QuantumTorus k ξ (balancedForm side) :=
    (balancedEquiv ξ side).symm.toAlgHom
  have hφ : Function.Surjective φ := (balancedEquiv ξ side).symm.surjective
  exact ⟨MatrixRep.Irrep.mk (ρ.comp φ)
    ((MatrixRep.isIrreducible_comp_iff_of_surjective ρ φ hφ).2 h)⟩

/-- Over an algebraically closed field, at a root of unity and for finitely many edges, the
square of the dimension of every irreducible representation of the balanced Chekhov–Fock algebra
is the index of the central exponents in the lattice of balanced exponents. -/
theorem irrep_balanced_dim_sq_eq_index [Finite E] (ξ : kˣ) (hξ : IsOfFinOrder ξ)
    (side : F → Fin 3 → E) (x : MatrixRep.Irrep k (balanced ξ side)) :
    x.dim ^ 2 = (QuantumTorus.centralExponents ξ (balancedForm side)).index := by
  have := fg_balancedExponents side
  have hfin : Finite (Surface.balancedExponents side ⧸
      QuantumTorus.centralExponents ξ (balancedForm side)) :=
    QuantumTorus.finite_quotient_centralExponents hξ
  obtain ⟨n, ρ, h, rfl⟩ := MatrixRep.Irrep.exists_mk_eq x
  let φ : QuantumTorus k ξ (balancedForm side) →ₐ[k] balanced ξ side :=
    (balancedEquiv ξ side).toAlgHom
  have hφ : Function.Surjective φ := (balancedEquiv ξ side).surjective
  have h' : MatrixRep.IsIrreducible (ρ.comp φ) :=
    (MatrixRep.isIrreducible_comp_iff_of_surjective ρ φ hφ).2 h
  rw [MatrixRep.Irrep.dim_mk]
  exact QuantumTorus.sq_eq_index_of_isIrreducible (ρ.comp φ) h'

/-- **Dimension of the irreducible representations of the balanced Chekhov–Fock algebra.**  Over
an algebraically closed field, at a root of unity and for finitely many edges, the square of the
dimension of every irreducible representation of the balanced Chekhov–Fock algebra is the rank of
the algebra over its centre. -/
theorem irrep_balanced_dim_sq [Finite E] (ξ : kˣ) (hξ : IsOfFinOrder ξ)
    (side : F → Fin 3 → E) (x : MatrixRep.Irrep k (balanced ξ side)) :
    Ring.rankOverCenterB (balanced ξ side) = ((x.dim ^ 2 : ℕ) : Cardinal) := by
  rw [rankOverCenter_balanced ξ hξ side, irrep_balanced_dim_sq_eq_index ξ hξ side x]

/-- Over an algebraically closed field, at a root of unity and for finitely many edges, every
irreducible representation of the balanced Chekhov–Fock algebra has dimension the PI-degree of
the algebra. -/
theorem irrep_balanced_dim_eq_piDegree [Finite E] (ξ : kˣ) (hξ : IsOfFinOrder ξ)
    (side : F → Fin 3 → E) (x : MatrixRep.Irrep k (balanced ξ side)) :
    x.dim = Ring.piDegreeB (balanced ξ side) :=
  (Unicity.piDegree_eq_of_rankOverCenter_eq (irrep_balanced_dim_sq ξ hξ side x)).symm

end ChekhovFock

end Skein
