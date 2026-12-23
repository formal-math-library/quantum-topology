import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorPower.Basic

open scoped TensorProduct DirectSum

universe u v w

namespace Module

variable (R : Type u) (L : Type v) (Y : Type w) [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup Y] [Module R Y]

/-- The twist `Y(n) = Y ⊗ L^{⊗ n}` of a module `Y` by the `n`-th tensor power of a line `L`, with
`L^{⊗ n} = L^{⊗ n⁺} ⊗ (L^∨)^{⊗ n⁻}` (so `Y(0) ≅ Y`, and `Y(n)` for `n < 0` uses the dual line).
See more: Deligne, La conjecture de Weil II, §1.6.14, unnumbered, p. 169.
Catalogue: rt-not-notation-y-formal-twist-vector-space-one-dimensional-space. -/
abbrev LineTwist (n : ℤ) : Type _ :=
  Y ⊗[R] (⨂[R]^n.toNat L ⊗[R] ⨂[R]^(-n).toNat (Module.Dual R L))

/-- For `i : ℕ`, the twist `Y(i)` is `Y ⊗ L^{⊗ i}` (the empty dual factor is contracted).
See more: Deligne, La conjecture de Weil II, §1.6.14, unnumbered, p. 169.
Catalogue: rt-not-notation-y-formal-twist-vector-space-one-dimensional-space. -/
noncomputable def twistNatEquiv (i : ℕ) : LineTwist R L Y i ≃ₗ[R] Y ⊗[R] ⨂[R]^i L :=
  TensorProduct.congr (LinearEquiv.refl R Y)
    (TensorProduct.congr (PiTensorProduct.reindex R _ (finCongr (by omega : (i : ℤ).toNat = i)))
        (PiTensorProduct.reindex R _
            (finCongr (by omega : (-(i : ℤ)).toNat = 0)) ≪≫ₗ
          PiTensorProduct.isEmptyEquiv (Fin 0)) ≪≫ₗ
      TensorProduct.rid R _)

end Module

namespace Module.End

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- The choice-independent form of `N^i`: for an action `ρ` of a line `𝔫` (a one-dimensional Lie
algebra acting nilpotently) on `V`, the canonical map `V(i) → V`, `v ⊗ n₁ ⊗ ⋯ ⊗ nᵢ ↦
ρ(n₁) ⋯ ρ(nᵢ) v`; it is `a ⊗ N^{⊗ i}` for any generator `N`, and it does not depend on `N`.
See more: Deligne, La conjecture de Weil II, §1.6.14, unnumbered, p. 169.
Catalogue: rt-con-choice-independent-form-monodromy-filtration-isomorphisms. -/
noncomputable def twistedPow {L : Type w} [AddCommGroup L] [Module R L]
    (ρ : L →ₗ[R] Module.End R V) (i : ℕ) : LineTwist R L V i →ₗ[R] V :=
  TensorProduct.lift (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebraFin R i (Module.End R V)).compLinearMap fun _ => ρ)).flip ∘ₗ
    (twistNatEquiv R L V i).toLinearMap

end Module.End

namespace LinearMap

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- `f` induces an isomorphism of subquotients `A / B ≅ A' / B'`: `B ≤ A`, `B' ≤ A'`, `f` maps `A`
into `A'` and `B` into `B'`, and the induced map is injective (`x ∈ A`, `f x ∈ B'` give `x ∈ B`)
and surjective (`A' ⊆ f(A) + B'`).
See more: Deligne, La conjecture de Weil II, §1.9.1, unnumbered (condition L), p. 180.
Catalogue: rt-def-condition-l. -/
structure InducesSubquotientIso (f : V →ₗ[R] V) (A B A' B' : Submodule R V) : Prop where
  /-- `B ≤ A`. -/
  le : B ≤ A
  /-- `B' ≤ A'`. -/
  le' : B' ≤ A'
  /-- `f A ⊆ A'`. -/
  mapsTo : A ≤ A'.comap f
  /-- `f B ⊆ B'`. -/
  mapsTo_sub : B ≤ B'.comap f
  /-- The induced map is injective. -/
  injective : A ⊓ B'.comap f ≤ B
  /-- The induced map is surjective. -/
  surjective : A' ≤ A.map f ⊔ B'

end LinearMap

namespace Module.End

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- Condition `L(W', W'', (N_α)_{α ∈ A})`: `W'`, `W''` are finite increasing filtrations, each
`N_α` stabilises `W'` and maps `W''_k` into `W''_{k-2}`, and for all rationals `c_α > 0` and
`N = ∑ c_α N_α`, `N^k` induces `Gr^{W''}_{j+k} Gr^{W'}_j ≅ Gr^{W''}_{j-k} Gr^{W'}_j` (`k ≥ 0`).
See more: Deligne, La conjecture de Weil II, §1.9.1, unnumbered (condition L), p. 180.
Catalogue: rt-def-condition-l. -/
structure ConditionL [Algebra ℚ R] {A : Type w} [Fintype A] (W' W'' : ℤ → Submodule R V)
    (N : A → Module.End R V) : Prop where
  /-- `W'` is increasing. -/
  monotone_left : Monotone W'
  /-- `W''` is increasing. -/
  monotone_right : Monotone W''
  /-- `W'` is finite. -/
  finite_left : ∃ a b, W' a = ⊥ ∧ W' b = ⊤
  /-- `W''` is finite. -/
  finite_right : ∃ a b, W'' a = ⊥ ∧ W'' b = ⊤
  /-- Each `N_α` stabilises `W'`. -/
  mapsTo_left : ∀ α j, W' j ≤ (W' j).comap (N α)
  /-- `N_α W''_k ⊆ W''_{k-2}`. -/
  mapsTo_right : ∀ α k, W'' k ≤ (W'' (k - 2)).comap (N α)
  /-- The isomorphism condition for every positive rational combination. -/
  iso : ∀ c : A → ℚ, (∀ α, 0 < c α) → ∀ (j : ℤ) (k : ℕ),
    LinearMap.InducesSubquotientIso ((∑ α, algebraMap ℚ R (c α) • N α) ^ k)
      (W'' (j + k) ⊓ W' j) (W'' (j + k - 1) ⊓ W' j ⊔ W'' (j + k) ⊓ W' (j - 1))
      (W'' (j - k) ⊓ W' j) (W'' (j - k - 1) ⊓ W' j ⊔ W'' (j - k) ⊓ W' (j - 1))

variable (M : ℤ → Submodule R V)

/-- The graded piece `Gr_i^M V = M_i / M_{i-1}` of an increasing filtration.
See more: Deligne, La conjecture de Weil II, §1.6.10, unnumbered, p. 167.
Catalogue: rt-con-canonical-sl-representation-associated-graded-monodromy-filt. -/
abbrev GradedPiece (i : ℤ) : Type v :=
  M i ⧸ (M (i - 1)).comap (M i).subtype

/-- The associated graded `Gr^M V = ⨁ᵢ Gr_i^M V`.
See more: Deligne, La conjecture de Weil II, §1.6.10, unnumbered, p. 167.
Catalogue: rt-con-canonical-sl-representation-associated-graded-monodromy-filt. -/
abbrev Graded : Type v := ⨁ i, GradedPiece M i

variable {M} (N : Module.End R V) (hN : ∀ i, M i ≤ (M (i - 2)).comap N)

/-- The map `N : Gr_i^M V → Gr_{i-2}^M V` induced by `N` when `N M_i ⊆ M_{i-2}`.
See more: Deligne, La conjecture de Weil II, §1.6.10, unnumbered, p. 167.
Catalogue: rt-con-canonical-sl-representation-associated-graded-monodromy-filt. -/
noncomputable def gradedMap (i : ℤ) : GradedPiece M i →ₗ[R] GradedPiece M (i - 2) :=
  Submodule.mapQ _ _ (N.restrict fun _ hx => hN i hx) fun x hx => by
    have h := hN (i - 1) (show (x : V) ∈ M (i - 1) from hx)
    rw [show i - 1 - 2 = i - 2 - 1 by omega] at h
    exact h

variable (M) in
/-- The weight operator `H` on `Gr^M V`: multiplication by `i` on `Gr_i^M V` (the derivative of
`diag(x, x⁻¹) ↦ x^i`).
See more: Deligne, La conjecture de Weil II, §1.6.10, unnumbered, p. 167.
Catalogue: rt-con-canonical-sl-representation-associated-graded-monodromy-filt. -/
noncomputable def gradedWeight : Module.End R (Graded M) :=
  DirectSum.toModule R ℤ _ fun i => (i : R) • DirectSum.lof R ℤ (GradedPiece M) i

/-- The endomorphism `N̄` of `Gr^M V` induced by `N` (degree `-2`).
See more: Deligne, La conjecture de Weil II, §1.6.10, unnumbered, p. 167.
Catalogue: rt-con-canonical-sl-representation-associated-graded-monodromy-filt. -/
noncomputable def gradedNilp : Module.End R (Graded M) :=
  DirectSum.toModule R ℤ _ fun i => DirectSum.lof R ℤ (GradedPiece M) (i - 2) ∘ₗ gradedMap N hN i

/-- `X` is the raising operator of an `sl₂`-representation `ν` on `Gr^M V` with weight operator
`H` (`i` on `Gr_i`) and lowering operator `N̄`: `HX = XH + 2X` and `XN̄ = N̄X + H`.
See more: Deligne, La conjecture de Weil II, §1.6.10, unnumbered, p. 167.
Catalogue: rt-con-canonical-sl-representation-associated-graded-monodromy-filt. -/
structure IsMonodromySl2 (X : Module.End R (Graded M)) : Prop where
  /-- `[H, X] = 2X`. -/
  weight_raising : gradedWeight M * X = X * gradedWeight M + 2 • X
  /-- `[X, N̄] = H`. -/
  raising_lowering : X * gradedNilp N hN = gradedNilp N hN * X + gradedWeight M

/-- The canonical `sl₂`-representation `ν` on `Gr^M V`, given by its raising operator: the
(unique, when it exists) `X` with `IsMonodromySl2 N hN X`.
See more: Deligne, La conjecture de Weil II, §1.6.10, unnumbered, p. 167.
Catalogue: rt-con-canonical-sl-representation-associated-graded-monodromy-filt. -/
noncomputable def monodromySl2 : Module.End R (Graded M) :=
  Classical.epsilon (IsMonodromySl2 N hN)

/-- The primitive (multiplicity) space `P_i = Ker(N̄ : Gr_i^M V → Gr_{i-2}^M V) ⊆ Gr_i^M V`, the
lowest-weight vectors of weight `i`; `Gr^M V ≅ ⨁_{j ≥ 0} S_j ⊗ P_{-j}` with `P_{-j} ↪ Gr_{-j}`.
See more: Deligne, La conjecture de Weil II, §1.6.11, unnumbered, p. 167.
Catalogue: rt-con-primitive-multiplicity-spaces-p-i-sl-decomposition-gr-m. -/
noncomputable def primitivePart (i : ℤ) : Submodule R (GradedPiece M i) :=
  LinearMap.ker (gradedMap N hN i)

end Module.End
