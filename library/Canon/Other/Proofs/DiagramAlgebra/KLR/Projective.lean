import Canon.Other.Proofs.Category.GradedProjective.Pairing
import Canon.Other.Proofs.DiagramAlgebra.KLR.ConcatGrading
import Canon.Other.Proofs.DiagramAlgebra.KLR.DividedPower
import Mathlib.Algebra.DirectSum.Module

/-!
# Projective modules of KLR algebras and their Grothendieck group

`K₀(R)` is the direct sum over weights `ν` of the Grothendieck groups of finitely generated graded
projective `R(ν)`-modules. Modules are induced along juxtaposition, and a sequence of divided
powers `i₁^(a₁) ⋯ iᵣ^(aᵣ)` gives a projective module.

## Main definitions

* `Canon.KLR.Proj P ν`: finitely generated graded projective `R(ν)`-modules.
* `Canon.KLR.K0 P`: the Grothendieck group `K₀(R)`.
* `Canon.KLR.indObj P M N`: the induced module `Ind (M ⊗ N)`.
* `Canon.KLR.seqModule P w`: the projective module of a sequence of divided powers.
-/

noncomputable section

namespace Canon.KLR

universe u v

open GradedProjective (pairObj)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

/-- The category of finitely generated graded projective left `R(ν)`-modules. -/
abbrev Proj (ν : I →₀ ℕ) : Type (max 1 u v) := GradedProjective (degreePiece P ν)

/-- The Grothendieck group `K₀(R) = ⊕_ν K₀(R(ν))` of finitely generated graded projective modules,
over all weights `ν`, as a `ℤ[q, q⁻¹]`-module in which `q` is the grading shift up by one.


-/
abbrev K0 : Type (max 1 u v) :=
  DirectSum (I →₀ ℕ) fun ν => GradedProjective.K0 (degreePiece P ν)

open scoped Classical in
/-- The class `[M]` in `K₀(R)` of a finitely generated graded projective `R(ν)`-module `M`, in the
summand of weight `ν`.


-/
def K0.of {ν : I →₀ ℕ} (M : Proj P ν) : K0 P :=
  DirectSum.lof (LaurentPolynomial ℤ) _ _ ν (GradedProjective.K0.of M)

/-- The induced module `Ind_{ν,ν'} (M ⊗ N)` over `R(ν + ν')` of two projectives: on presentations,
shifts add and idempotent matrices are juxtaposed entrywise. -/
def indObj {ν ν' : I →₀ ℕ} (M : Proj P ν) (N : Proj P ν') : Proj P (ν + ν') :=
  pairObj (juxtapose P ν ν') (juxtapose_mem_degreePiece P ν ν') M N

/-- The free module of rank one over `R(0)`, in degree `0`, whose class is the unit of `K₀(R)`: it
is one dimensional, as `R(0)` is the ground ring.

-/
def unitModule : Proj P 0 :=
  GradedProjective.ofIdempotent 0 1 (SetLike.GradedOne.one_mem (A := degreePiece P 0)) (mul_one 1)

/-- The weight `a₁ i₁ + ⋯ + aᵣ iᵣ` of a sequence `i₁^(a₁) ⋯ iᵣ^(aᵣ)` of divided powers.


-/
def seqWeight : List (I × ℕ) → (I →₀ ℕ)
  | [] => 0
  | p :: w => Finsupp.single p.1 p.2 + seqWeight w

/-- The reflection `ψ(1_i)` of the idempotent `1_i` of a sequence of divided powers: the
juxtaposition, in the order of the sequence, of the reflected idempotents `ψ(e_{i,m})` of its
terms. -/
def reflectedSeqIdempotent : (w : List (I × ℕ)) → KLRAlgebra P (seqWeight w)
  | [] => 1
  | p :: w => juxtapose P _ _ (dividedPowerIdempotent P p.1 p.2 ⊗ₜ reflectedSeqIdempotent w)

lemma reflectedSeqIdempotent_mem_degreePiece (w : List (I × ℕ)) :
    reflectedSeqIdempotent P w ∈ degreePiece P (seqWeight w) 0 := by
  induction w with
  | nil => exact SetLike.GradedOne.one_mem (A := degreePiece P (seqWeight []))
  | cons p w ih =>
    exact add_zero (0 : ℤ) ▸
      juxtapose_mem_degreePiece P _ _ (dividedPowerIdempotent_mem_degreePiece P p.1 p.2) ih

lemma juxtapose_isIdempotentElem {ν ν' : I →₀ ℕ} {a : KLRAlgebra P ν} {b : KLRAlgebra P ν'}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    IsIdempotentElem (juxtapose P ν ν' (a ⊗ₜ b)) := by
  rw [IsIdempotentElem, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ha.eq, hb.eq]

lemma reflectedSeqIdempotent_mul_self (w : List (I × ℕ)) :
    reflectedSeqIdempotent P w * reflectedSeqIdempotent P w = reflectedSeqIdempotent P w := by
  induction w with
  | nil => exact mul_one 1
  | cons p w ih =>
    exact juxtapose_isIdempotentElem P (dividedPowerIdempotent_mul_self P p.1 p.2) ih

variable (D) in
/-- The shift `⟨i⟩ = Σ d_i * a (a - 1) / 2` of a sequence of divided powers. -/
def seqShift : List (I × ℕ) → ℤ
  | [] => 0
  | p :: w => D.d p.1 * p.2.choose 2 + seqShift w

/-- The projective module `P_i = R(ν) ψ(1_i) {-⟨i⟩}` of a sequence `i = i₁^(a₁) ⋯ iᵣ^(aᵣ)` of
divided powers.


-/
def seqModule (w : List (I × ℕ)) : Proj P (seqWeight w) :=
  GradedProjective.ofIdempotent (-seqShift D w) (reflectedSeqIdempotent P w)
    (reflectedSeqIdempotent_mem_degreePiece P w) (reflectedSeqIdempotent_mul_self P w)

end Canon.KLR
