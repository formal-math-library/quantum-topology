/-
The value of a relative cohomology class on a chain whose boundary lies in the subset.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Values of relative classes on relative cycles

An integral singular chain `z` of `X` whose boundary is carried by a subset `S` is a relative
cycle of `(X, S)`, and a relative cohomology class of `(X, S)` has a value on it: the value of
any relative cocycle of the class.

* `AlgebraicTopology.relativeCohomology.evalChain`: the value of a relative class on a chain
  whose boundary is carried by the subset.
* `AlgebraicTopology.linearCombination_eq_of_coboundaryTo_eq_sub`: two cochains that differ by
  the coboundary of a cochain vanishing on `S` and on `T` take the same value on a chain whose
  boundary is the sum of a chain carried by `S` and a chain carried by `T`.
* `AlgebraicTopology.exists_relativeCocycles_union_linearCombination_eq`: for `S` and `T` open
  in `S ∪ T`, the cup product of a relative cocycle of `(X, S)` and a relative cocycle of
  `(X, T)` differs by such a coboundary from a relative cocycle of `(X, S ∪ T)` with the same
  value on such a chain.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The value of a singular cochain on an integral chain, as a linear map on cochains. -/
noncomputable def cochainEval {n : ℕ} (z : singularChain X n) : singularCochain X A n →ₗ[R] A where
  toFun φ := Finsupp.linearCombination ℤ φ z
  map_add' φ φ' := linearCombination_add_cochain φ φ' z
  map_smul' r φ := linearCombination_smul_cochain r φ z

variable {A} in
theorem cochainEval_apply {n : ℕ} (z : singularChain X n) (φ : singularCochain X A n) :
    cochainEval R A z φ = Finsupp.linearCombination ℤ φ z :=
  rfl

/-- The **value of a relative class on a relative cycle**: for an integral chain `z` of `X` whose
boundary is carried by `S`, the homomorphism `H^n(X, S; A) → A` sending the class of a relative
cocycle `φ` to the value of `φ` on `z`. -/
noncomputable def relativeCohomology.evalChain {S : Set X} {n : ℕ} (z : singularChain X n)
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1)) :
    relativeCohomology R X A S n →ₗ[R] A :=
  Submodule.liftQ _ ((cochainEval R A z).comp (Submodule.subtype _)) <| by
    rintro ⟨φ, hφ⟩ hb
    obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_iff.1
      (show φ ∈ relativeCoboundaries R X A S n from hb)
    change Finsupp.linearCombination ℤ (singularCoboundaryTo R X A n η) z = 0
    rw [linearCombination_singularCoboundaryTo]
    exact linearCombination_eq_zero_of_mem_relativeCochains hη hz

variable {R A}

/-- The value of the class of a relative cocycle on a relative cycle is the value of the
cocycle. -/
theorem relativeCohomology.evalChain_mk {S : Set X} {n : ℕ} (z : singularChain X n)
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (φ : relativeCocycles R X A S n) :
    relativeCohomology.evalChain R A z hz (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (φ : singularCochain X A n) z :=
  rfl

/-- A cochain vanishing on `S` and on `T` takes the value zero on the sum of a chain carried by
`S` and a chain carried by `T`. -/
theorem linearCombination_eq_zero_of_mem_sup {S T : Set X} {k : ℕ} {θ : singularCochain X A k}
    (hθ : θ ∈ relativeCochains R X A S k ⊓ relativeCochains R X A T k) {c : singularChain X k}
    (hc : c ∈ singularChainsIn X S k ⊔ singularChainsIn X T k) :
    Finsupp.linearCombination ℤ θ c = 0 := by
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add, linearCombination_eq_zero_of_mem_relativeCochains hθ.1 h₁,
    linearCombination_eq_zero_of_mem_relativeCochains hθ.2 h₂, add_zero]

/-- Two cochains that differ by the coboundary of a cochain vanishing on `S` and on `T` take the
same value on a chain whose boundary is the sum of a chain carried by `S` and a chain carried by
`T`. -/
theorem linearCombination_eq_of_coboundaryTo_eq_sub {S T : Set X} {n : ℕ}
    {χ ξ : singularCochain X A n} {θ : singularCochain X A (n - 1)}
    (hθ : θ ∈ relativeCochains R X A S (n - 1) ⊓ relativeCochains R X A T (n - 1))
    (h : singularCoboundaryTo R X A n θ = χ - ξ) {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈
      singularChainsIn X S (n - 1) ⊔ singularChainsIn X T (n - 1)) :
    Finsupp.linearCombination ℤ χ z = Finsupp.linearCombination ℤ ξ z := by
  have h0 : Finsupp.linearCombination ℤ (χ - ξ) z = 0 := by
    rw [← h, linearCombination_singularCoboundaryTo]
    exact linearCombination_eq_zero_of_mem_sup hθ hz
  rw [linearCombination_sub_cochain, sub_eq_zero] at h0
  exact h0

/-- A chain that is the sum of a chain carried by `S` and a chain carried by `T` is carried by
`S ∪ T`. -/
theorem singularChainsIn_sup_le_union (S T : Set X) (k : ℕ) :
    singularChainsIn X S k ⊔ singularChainsIn X T k ≤ singularChainsIn X (S ∪ T) k := by
  refine sup_le ?_ ?_ <;> intro c hc <;> rw [mem_singularChainsIn_iff] at hc ⊢
  · exact fun σ hσ t => Or.inl (hc σ hσ t)
  · exact fun σ hσ t => Or.inr (hc σ hσ t)

variable {B C : Type v} [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Let `S` and `T` be open in the subspace `S ∪ T`.  The cup product of a relative cocycle of
`(X, S)` and a relative cocycle of `(X, T)` differs, by the coboundary of a cochain vanishing on
`S` and on `T`, from a relative cocycle of `(X, S ∪ T)`, and the two take the same value on
every chain whose boundary is the sum of a chain carried by `S` and a chain carried by `T`. -/
theorem exists_relativeCocycles_union_linearCombination_eq (m : A →ₗ[R] B →ₗ[R] C)
    {S T : Set X} (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {p q : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCocycles R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCocycles R X B T q) :
    ∃ χ ∈ relativeCocycles R X C (S ∪ T) (p + q),
      (∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
        singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ ψ) ∧
      ∀ z : singularChain X (p + q),
        singularChainBoundary X (p + q) z ∈
          singularChainsIn X S (p + q - 1) ⊔ singularChainsIn X T (p + q - 1) →
        Finsupp.linearCombination ℤ χ z =
          Finsupp.linearCombination ℤ (cochainCup m p q φ ψ) z := by
  obtain ⟨χ, hχ, θ, hθ, h⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo hS hT
    (cochainCup_mem_relativeCochains_inf m hφ.1 hψ.1)
    (cochainCup_mem_singularCocycles m hφ.2 hψ.2)
  exact ⟨χ, hχ, ⟨θ, hθ, h⟩, fun z hz => linearCombination_eq_of_coboundaryTo_eq_sub hθ h hz⟩

end AlgebraicTopology
