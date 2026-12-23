import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCap
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Lattice

/-!
# The plain core and the caps for a monomial family

Without weights the lattices of the weight zero are the whole lattices of a leg. For a family
whose two lattices are closed under products and receive `K_{wt L} S(e_L)`, these lattices contain
the values of the caps on the braided core.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 7.1 and 7.10.

## Main results

* `Canon.FormalQuantumGroup.weightSpan_zero`, `weightLattice_zero`: the plain lattices.
* `Canon.FormalQuantumGroup.capValue_mem_weightSpan`, `capValue_mem_weightLattice`: the values
  of the caps.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

section Zero

variable {I : Type*} {a : I → I → ℤ} {d : I → ℂˣ} {ι : Type*}
  (e : ι → FormalQuantumGroup a d) (s : ι → PowerSeries ℂ)

/-- Without weights the part of weight zero is the integral lattice. -/
theorem weightSpan_zero :
    weightSpan e (0 : ι → I →₀ ℤ) 0 = parameterSpan fun J ↦ rootLeg a d (0 : Fin 1) (e J) := by
  refine congrArg (Submodule.span _) (Set.ext fun x ↦ ?_)
  exact ⟨fun ⟨J, hJ⟩ ↦ ⟨J.1, hJ⟩, fun ⟨J, hJ⟩ ↦ ⟨⟨J, rfl⟩, hJ⟩⟩

/-- Without weights the part of weight zero is the lattice. -/
theorem weightLattice_zero :
    weightLattice e (0 : ι → I →₀ ℤ) s 0 = dilatation (fun J ↦ rootLeg a d (0 : Fin 1)
      (e J)) s := by
  refine congrArg (Submodule.span _) (Set.ext fun x ↦ ?_)
  exact ⟨fun ⟨J, hJ⟩ ↦ ⟨J.1, hJ⟩, fun ⟨J, hJ⟩ ↦ ⟨⟨J, rfl⟩, hJ⟩⟩

end Zero

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w) {e : PBWIndex w → FormalQuantumGroup D.a d}
  (wt : PBWIndex w → I →₀ ℤ)
  (h1 : ∀ J K, e J * e K ∈ integralSpan D d e)
  (hS1 : ∀ L, K D.a d (wt L) *
    (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) (e L)).unop ∈ integralSpan D d e)

omit [DecidableEq I] in
include h1 hS1 in
/-- The values of the caps lie in the integral lattice. -/
theorem capValue_mem_weightSpan (J L : PBWIndex w) :
    rootLeg D.a d 0 (capValue h e wt J L) ∈ weightSpan e (0 : PBWIndex w → I →₀ ℤ) 0 := by
  rw [weightSpan_zero]
  refine rootLeg_mem_parameterSpan (f := e) ?_
  rw [capValue, mul_assoc]
  have hy := hS1 L
  generalize K D.a d (wt L) * _ = y at hy ⊢
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨M, rfl⟩ := hz; exact h1 J M
  | zero => simp
  | add z z' _ _ hz hz' => rw [mul_add]; exact add_mem hz hz'
  | smul c z _ hz =>
    rw [Subring.smul_def, mul_smul_comm, ← Subring.smul_def]
    exact Submodule.smul_mem _ c hz

variable (he : LinearIndependent (PowerSeries ℂ) fun J ↦ rootLeg D.a d (0 : Fin 1) (e J))
  (h2 : ∀ J K, formalParameterHom (pbwScale D J * pbwScale D K) • (e J * e K) ∈ scaledSpan D d e)
  (hS2 : ∀ L, formalParameterHom (pbwScale D L) • (K D.a d (wt L) *
    (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) (e L)).unop) ∈ scaledSpan D d e)

omit [DecidableEq I] in
include h1 hS1 he h2 hS2 in
/-- The scaled values of the caps lie in the lattice. -/
theorem capValue_mem_weightLattice (J L : PBWIndex w) :
    (pbwScaleRoot D J * pbwScaleRoot D L) • rootLeg D.a d 0 (capValue h e wt J L) ∈
      weightLattice e (0 : PBWIndex w → I →₀ ℤ) (pbwScaleRoot D) 0 := by
  rw [weightLattice_zero, capValue, mul_assoc, map_mul, ← smul_mul_smul_comm]
  exact legLattice_mul_mem he h1 h2 (smul_mem_dilatation _ _ J)
    (smul_rootLeg_mem_legLattice he (pbwScaleRoot_sq D L) (hS1 L) (hS2 L))

end Canon.FormalQuantumGroup

end
