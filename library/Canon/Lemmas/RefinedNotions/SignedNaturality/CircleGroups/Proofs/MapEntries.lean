/-
The entries of maps of signed complexes by cycles in a corner of triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerMaps

/-!
# Entries of maps by cycles in a corner

The entries of the map by a chain in a corner are sums over the points of the chain.  If the entries
of a map of class complexes correspond to those of a second one up to the signs of the points and up
to one sign for every two classes, then the morphisms of the two maps commute with those that carry
the complexes.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.hom_comp_eq_of_entries`: commutative
  squares.
* `RefinedNotions.SignedNaturality.SignRule.upperMap_single_apply`,
  `RefinedNotions.SignedNaturality.SignRule.lowerMap_single_apply`: the entries.
-/

open CategoryTheory Set Function Finsupp HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace ClassComplex

variable {A A' B B' : ClassComplex} {ι : A.basis → A'.basis} {κ : B.basis → B'.basis}
  {ε : A.basis → ℤˣ} {η : B.basis → ℤˣ} {f : (A.basis →₀ ℤ) →ₗ[ℤ] (B.basis →₀ ℤ)}
  {f' : (A'.basis →₀ ℤ) →ₗ[ℤ] (B'.basis →₀ ℤ)}

/-- **Commutative squares** of maps whose matrices correspond up to the signs of the basis vectors
and one sign for every two classes. -/
theorem IsCarriedBy.hom_comp_eq_of_entries (h : A.IsCarriedBy A' ι ε) (h' : B.IsCarriedBy B' κ η)
    (hf : A.IsMap B f) (hf' : A'.IsMap B' f')
    (hc : ∀ x₀ v₀, ∃ μ : ℤˣ, ∀ x v, A.classes x₀ x → B.classes v₀ v →
      f' (single (ι x) 1) (κ v) = μ * (ε x * η v) * f (single x 1) v)
    (hr : ∀ x v, f' (single (ι x) 1) v ≠ 0 → ∃ y, κ y = v) :
    hom f hf ≫ hom _ h'.isMap = hom _ h.isMap ≫ hom f' hf' := by
  have key : ∀ x₀, ∃ μ : ℤˣ, ∀ x v, A.classes x₀ x →
      f' (single (ι x) 1) (κ v) = μ * (ε x * η v) * f (single x 1) v := fun x₀ => by
    by_cases hex : ∃ x₁ v₁, A.classes x₀ x₁ ∧ f (single x₁ 1) v₁ ≠ 0
    · obtain ⟨x₁, v₁, hx₁, hv₁⟩ := hex
      obtain ⟨μ, hμ⟩ := hc x₀ v₁
      refine ⟨μ, fun x v hx => ?_⟩
      by_cases hv : f (single x 1) v = 0
      · obtain ⟨μ', hμ'⟩ := hc x₀ v
        rw [hμ' x v hx (B.classes.refl v), hv, mul_zero, mul_zero]
      · exact hμ x v hx (hf.classes (A.classes.trans (A.classes.symm hx₁) hx) hv₁ hv)
    · push Not at hex
      refine ⟨1, fun x v hx => ?_⟩
      obtain ⟨μ', hμ'⟩ := hc x₀ v
      rw [hμ' x v hx (B.classes.refl v), hex x v hx, mul_zero, mul_zero]
  choose μ hμ using key
  have hout : ∀ x, A.classes (Quotient.mk A.classes x).out x := fun x => Quotient.mk_out x
  refine h.hom_comp_eq h' hf hf' (μ := fun x => μ (Quotient.mk A.classes x).out)
    (fun x y hxy => congrArg (fun q => μ (Quotient.out q)) (Quotient.sound hxy)) fun s _ => ?_
  rw [apply_signedChains h'.injective (fun x v => hμ _ x v (hout x)) hr, sub_self]
  exact zero_mem _

end ClassComplex

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N} {K : D.FamilyOn}

/-- The entries of the map of a chain in the second corner. -/
theorem SignRule.upperMap_single_apply [Finite (D.Generator j l)] [Finite (D.Generator i l)]
    (σ : SignRule D.Surface D.d) {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (θ : torsionGenerators D m j l →₀ ℤ) (x : S₁) (v : S₃) :
    σ.upperMap m K S₁ S₃ θ (single x 1) v = ∑ᶠ y, θ y * σ.triangles m K x.1 y.1 v.1 := by
  rw [upperMap, LinearMap.flip_apply, product, productMap_single, one_smul, matrixMap_apply]

/-- The entries of the map of a chain in the first corner. -/
theorem SignRule.lowerMap_single_apply [Finite (D.Generator i j)] [Finite (D.Generator i l)]
    (σ : SignRule D.Surface D.d) {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)} (n : ℕ)
    (θ : torsionGenerators D m i j →₀ ℤ) (y : S₂) (v : S₃) :
    σ.lowerMap m K S₂ S₃ n θ (single y 1) v =
      ∑ᶠ x, θ x * ((-1) ^ (n * σ.parity _ _ y.1).val * σ.triangles m K x.1 y.1 v.1) := by
  rw [lowerMap, LinearMap.comp_apply, involution_pow_single, product, productMap_apply]
  exact finsum_congr fun x => by rw [matrixMap_single_apply, one_mul]

/-- Sums over carried points. -/
theorem finsum_eq_mul_of_bijective {X X' : Type*} {ι : X → X'} (hι : Bijective ι)
    {f : X → ℤ} {f' : X' → ℤ} {μ : ℤ} (h : ∀ x, f' (ι x) = μ * f x) :
    ∑ᶠ x', f' x' = μ * ∑ᶠ x, f x := by
  rw [mul_finsum]
  exact (finsum_eq_of_bijective ι hι fun x => (h x).symm).symm

end RefinedNotions.SignedNaturality
