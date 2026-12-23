/-
The quasi-R-matrix of a reductive group with one leg in the quantum group at a root of unity.
-/
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix

/-!
# The quasi-R-matrix with one leg in the De Concini–Kac form

Let `(lower n, e n)` and `(raise n, f n)` be dual bases of the halves of Lusztig's form and of `U`.
The sums `∑ lower n ⊗ e n` and `∑ raise n ⊗ f n` are the quasi-R-matrix and its flip, and their
laws, height by height, are those of the quasi-R-matrix.

* `HalfRMatrix.lowerPart`, `HalfRMatrix.upperPart`: the components of the two sums;
* `HalfRMatrix.IsQuasi`: the laws.
-/

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace HalfRMatrix

variable (P : HalfRMatrix G q)

/-- The component of degree `s` of `∑ lower n ⊗ e n`. -/
def lowerPart (s : Multiset I) : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
    Uq.latticeSpecialization ℂ G.weightDatum q :=
  ∑ᶠ n : {n // (P.deg n).toMultiset = s}, P.lower n ⊗ₜ P.e n

/-- The component of degree `s` of `∑ raise n ⊗ f n`. -/
def upperPart (s : Multiset I) : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
    Uq.latticeSpecialization ℂ G.weightDatum q :=
  ∑ᶠ n : {n // (P.deg n).toMultiset = s}, P.raise n ⊗ₜ P.f n

/-- The component of degree `s` of `∑ lower n ⊗ e n`, with its first leg on `V`. -/
def lowerOn (V : FreeLusztigRep G ℂ q) (s : Multiset I) :
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (P.lowerPart s)

/-- The component of degree `s` of `∑ raise n ⊗ f n`, with its first leg on `V`. -/
def upperOn (V : FreeLusztigRep G ℂ q) (s : Multiset I) :
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (P.upperPart s)

end HalfRMatrix

/-- An algebra map with the values of the coproduct of `U` on the generators. -/
structure IsComul (Δ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
    Uq.latticeSpecialization ℂ G.weightDatum q ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q) :
    Prop where
  map_E : ∀ i, Δ (Uq.latticeSpecialization.E ℂ _ q i) =
    Uq.latticeSpecialization.E ℂ _ q i ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (G.root i) +
      1 ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i
  map_F : ∀ i, Δ (Uq.latticeSpecialization.F ℂ _ q i) =
    Uq.latticeSpecialization.F ℂ _ q i ⊗ₜ 1 +
      Uq.latticeSpecialization.K ℂ _ q (-G.root i) ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i

open Finset in
/-- **The laws of the quasi-R-matrix** with one leg in `U`, height by height. -/
structure HalfRMatrix.IsQuasi (P : HalfRMatrix G q) : Prop where
  lower_zero : P.lowerPart 0 = 1
  upper_zero : P.upperPart 0 = 1
  lower_E : ∀ i m,
    (RestrictedUq.E _ ℂ q i 1 ⊗ₜ 1) * ∑ s ∈ Words.level I (m + 1), P.lowerPart s +
      (RestrictedUq.K _ ℂ q (Finsupp.single i 1) ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i) *
        ∑ s ∈ Words.level I m, P.lowerPart s =
    (∑ s ∈ Words.level I (m + 1), P.lowerPart s) * (RestrictedUq.E _ ℂ q i 1 ⊗ₜ 1) +
      (∑ s ∈ Words.level I m, P.lowerPart s) *
        (RestrictedUq.K _ ℂ q (-Finsupp.single i 1) ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i)
  lower_F : ∀ i m,
    (1 ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i) * ∑ s ∈ Words.level I (m + 1), P.lowerPart s +
      (RestrictedUq.F _ ℂ q i 1 ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (-G.root i)) *
        ∑ s ∈ Words.level I m, P.lowerPart s =
    (∑ s ∈ Words.level I (m + 1), P.lowerPart s) * (1 ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i) +
      (∑ s ∈ Words.level I m, P.lowerPart s) *
        (RestrictedUq.F _ ℂ q i 1 ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (G.root i))
  upper_E : ∀ i m,
    (1 ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i) * ∑ s ∈ Words.level I (m + 1), P.upperPart s +
      (RestrictedUq.E _ ℂ q i 1 ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (G.root i)) *
        ∑ s ∈ Words.level I m, P.upperPart s =
    (∑ s ∈ Words.level I (m + 1), P.upperPart s) * (1 ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i) +
      (∑ s ∈ Words.level I m, P.upperPart s) *
        (RestrictedUq.E _ ℂ q i 1 ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (-G.root i))
  upper_F : ∀ i m,
    (RestrictedUq.F _ ℂ q i 1 ⊗ₜ 1) * ∑ s ∈ Words.level I (m + 1), P.upperPart s +
      (RestrictedUq.K _ ℂ q (-Finsupp.single i 1) ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i) *
        ∑ s ∈ Words.level I m, P.upperPart s =
    (∑ s ∈ Words.level I (m + 1), P.upperPart s) * (RestrictedUq.F _ ℂ q i 1 ⊗ₜ 1) +
      (∑ s ∈ Words.level I m, P.upperPart s) *
        (RestrictedUq.K _ ℂ q (Finsupp.single i 1) ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i)
  /-- `(Δ ⊗ 1) Θ = Σ (Θ₁₃)_p (K_(-s))₁ (Θ₂₃)_s`. -/
  lower_tensor : ∀ (V W : FreeLusztigRep G ℂ q) (m : ℕ),
    ∑ s ∈ Words.level I m, P.lowerOn (V ⊗ W) s = ∑ p ∈ antidiagonal m,
      (∑ s ∈ Words.level I p.1, leftFactor W.obj.V (P.lowerOn V s)) *
        ∑ s ∈ Words.level I p.2, leftFactor W.obj.V (Slot.sc _
            (rootRep V.obj (RestrictedUq.K _ ℂ q (-Uq.multisetRoot G.cartan s)))) *
          rightFactor V.obj.V (P.lowerOn W s)
  /-- `(1 ⊗ Δ) Θ = Σ (Θ₁₃)_p (K_s)₃ (Θ₁₂)_s`. -/
  upper_tensor : ∀ (V W : FreeLusztigRep G ℂ q) (m : ℕ),
    ∑ s ∈ Words.level I m, P.upperOn (V ⊗ W) s = ∑ p ∈ antidiagonal m,
      (∑ s ∈ Words.level I p.1, rightFactor V.obj.V (P.upperOn W s)) *
        ∑ s ∈ Words.level I p.2, rightFactor V.obj.V (Slot.sc _
            (rootRep W.obj (RestrictedUq.K _ ℂ q (Uq.multisetRoot G.cartan s)))) *
          leftFactor W.obj.V (P.upperOn V s)
  /-- `(1 ⊗ Δ) Θ = Σ (Θ₁₃)_p (K_s)₃ (Θ₁₂)_s`, with the last two legs in `U`. -/
  lower_comul : ∀ {Δ}, IsComul (G := G) (q := q) Δ → ∀ m : ℕ,
    Algebra.TensorProduct.map (AlgHom.id ℂ _) Δ (∑ s ∈ Words.level I m, P.lowerPart s) =
      ∑ p ∈ antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.map (AlgHom.id ℂ _)
          Algebra.TensorProduct.includeRight (P.lowerPart s)) *
        ∑ s ∈ Words.level I p.2,
          (1 ⊗ₜ (1 ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (s.map G.root).sum)) *
            Algebra.TensorProduct.map (AlgHom.id ℂ _)
              Algebra.TensorProduct.includeLeft (P.lowerPart s)
  /-- `(Δ ⊗ 1) Θ = Σ (Θ₁₃)_p (K_(-s))₁ (Θ₂₃)_s`, with the first two legs in `U`. -/
  upper_comul : ∀ {Δ}, IsComul (G := G) (q := q) Δ → ∀ m : ℕ,
    Algebra.TensorProduct.map (AlgHom.id ℂ _) Δ (∑ s ∈ Words.level I m, P.upperPart s) =
      ∑ p ∈ antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.map (AlgHom.id ℂ _)
          Algebra.TensorProduct.includeLeft (P.upperPart s)) *
        ∑ s ∈ Words.level I p.2,
          (1 ⊗ₜ (Uq.latticeSpecialization.K ℂ _ q (-(s.map G.root).sum) ⊗ₜ 1)) *
            Algebra.TensorProduct.map (AlgHom.id ℂ _)
              Algebra.TensorProduct.includeRight (P.upperPart s)
  /-- With its leg in `U` on an object, `Σ lower n ⊗ e n` is the quasi-R-matrix of `Rep_q(G)`. -/
  lower_act : ∀ (V : FreeLusztigRep G ℂ q)
    (π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] Module.End ℂ V.obj.V),
    (∀ i, π (Uq.latticeSpecialization.E ℂ _ q i) = V.obj.ρ (RestrictedUq.E _ ℂ q i 1)) →
    ∀ s, Algebra.TensorProduct.map (AlgHom.id ℂ _) π (P.lowerPart s) =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) (rootRep V.obj)
        (quasiFamily G q (Uq.multisetRoot G.cartan s))
  /-- With its leg in `U` on an object, `Σ raise n ⊗ f n` is the flip of the quasi-R-matrix. -/
  upper_act : ∀ (V : FreeLusztigRep G ℂ q)
    (π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] Module.End ℂ V.obj.V),
    (∀ i, π (Uq.latticeSpecialization.F ℂ _ q i) = V.obj.ρ (RestrictedUq.F _ ℂ q i 1)) →
    ∀ s, Algebra.TensorProduct.map (AlgHom.id ℂ _) π (P.upperPart s) =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) (rootRep V.obj)
        (Algebra.TensorProduct.comm ℂ _ _ (quasiFamily G q (Uq.multisetRoot G.cartan s)))

end StatementNotions.GenusOne

end
