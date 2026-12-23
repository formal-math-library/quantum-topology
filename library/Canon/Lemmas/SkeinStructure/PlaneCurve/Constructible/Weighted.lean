/-
Euler characteristics of piecewise trivial families.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Rational

/-!
# Piecewise trivial families

A point has Euler characteristic one.  A family that is trivial over finitely many disjoint
constructible pieces, with a fibre of its own over each, has as Euler characteristic the sum of
the products of those of the pieces and of their fibres.

## Main results

* `SkeinStructure.Constructible.chi_singleton`
* `SkeinStructure.Constructible.chi_eq_sum_mul_of_trivialisations`
-/

open Set AlgebraicTopology MvPolynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {σ υ ι : Type} [Fintype σ] [Fintype υ]

omit [Fintype υ] in
/-- A point is algebraic. -/
theorem isAlgebraic_singleton (x : σ → ℝ) : IsAlgebraic ({x} : Set (σ → ℝ)) := by
  refine ⟨∑ i, (MvPolynomial.X i - C (x i)) ^ 2, ?_⟩
  ext y
  simp only [mem_singleton_iff, mem_ofPred_eq, map_sum, map_pow, map_sub, eval_X, eval_C]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _, funext_iff]
  simp [sub_eq_zero]

omit [Fintype υ] in
/-- A point has Euler characteristic `1`. -/
theorem chi_singleton (x : σ → ℝ) : chi ({x} : Set (σ → ℝ)) = 1 := by
  rw [chi_eq_eulerCharacteristic (isAlgebraic_singleton x) isCompact_singleton]
  have : Unique ({x} : Set (σ → ℝ)) := uniqueSingleton x
  have : ContractibleSpace ({x} : Set (σ → ℝ)) :=
    (Homeomorph.homeomorphOfUnique _ Unit).contractibleSpace
  exact PlaneCurve.eulerCharacteristic_eq_one _

variable {τ : ι → Type} [∀ i, Fintype (τ i)] {E : Set (υ → ℝ)} (hE : IsConstructible E)
  {p : (υ → ℝ) → σ → ℝ} (hp : IsRegularOn p E) (J : Finset ι) {B : ι → Set (σ → ℝ)}
  (hB : ∀ i ∈ J, IsConstructible (B i)) (hd : (J : Set ι).PairwiseDisjoint B)
  (hcover : MapsTo p E (⋃ i ∈ J, B i)) {T : ∀ i, Set (τ i → ℝ)}
  (hT : ∀ i ∈ J, IsConstructible (T i))
  (f : ∀ i, (υ → ℝ) → σ ⊕ τ i → ℝ) (g : ∀ i, (σ ⊕ τ i → ℝ) → υ → ℝ)
  (hf : ∀ i ∈ J, IsRegularOn (f i) (E ∩ p ⁻¹' B i))
  (hg : ∀ i ∈ J, IsRegularOn (g i) (coordProd (B i) (T i)))
  (hfg : ∀ i ∈ J, InvOn (g i) (f i) (E ∩ p ⁻¹' B i) (coordProd (B i) (T i)))
  (hfm : ∀ i ∈ J, MapsTo (f i) (E ∩ p ⁻¹' B i) (coordProd (B i) (T i)))
  (hgm : ∀ i ∈ J, MapsTo (g i) (coordProd (B i) (T i)) (E ∩ p ⁻¹' B i))

include hE hp hB hd hcover hT hf hg hfg hfm hgm

/-- **Piecewise trivial families with varying fibres.** If `E` lies over finitely many disjoint
constructible pieces and over the piece `i` is in regular bijection with `B i × T i`, then
`χ E = ∑ χ(B i) χ(T i)`. -/
theorem chi_eq_sum_mul_of_trivialisations :
    chi E = ∑ i ∈ J, chi (B i) * chi (T i) := by
  have hEi : ∀ i ∈ J, IsConstructible (E ∩ p ⁻¹' B i) := fun i hi =>
    hp.isConstructible_preimage hE (hB i hi)
  have hdE : (J : Set ι).PairwiseDisjoint fun i => E ∩ p ⁻¹' B i := fun i hi j hj hij =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (hd hi hj hij) hx.2 hx'.2
  have hsum : E = ⋃ i ∈ J, E ∩ p ⁻¹' B i := by
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun i _ => inter_subset_left)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcover hx)
    exact mem_iUnion₂.2 ⟨i, hi, hx, hxi⟩
  conv_lhs => rw [hsum]
  rw [chi_iUnion_finset J hEi hdE]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [chi_eq_of_bijOn (hEi i hi) ((hB i hi).coordProd (hT i hi)) (f i) (g i) (hf i hi) (hg i hi)
    (hfg i hi) (hfm i hi) (hgm i hi), chi_coordProd (hB i hi) (hT i hi)]

end SkeinStructure.Constructible

end
