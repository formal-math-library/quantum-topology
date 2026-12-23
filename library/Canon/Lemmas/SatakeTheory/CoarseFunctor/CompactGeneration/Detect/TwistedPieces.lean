import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.FormExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.TwistedMonoidAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.SymmetricParts

/-!
# Exactness of forms with values in a localised twisted monoid algebra

Let `P` be a finite sum of copies of a flat connection `E`.  The monoid algebra with coefficients in
the symmetric algebra of `P` is a sum of twisted tensor powers of `E`.

## Main results

* `SatakeTheory.CoarseFunctor.Detect.TwistedMonoidAlgebra.exists_pieces`
* `SatakeTheory.CoarseFunctor.Detect.TwistedMonoidAlgebra.isFormExact_of_isLocalization`
-/

universe u v

open ClassicalLanglands Polynomial SymmetricAlgebra
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule
  SymmetricAlgebra.lieRingModule

namespace SatakeTheory.CoarseFunctor.Detect

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

section Twist

variable {M M' : Type u} [AddCommGroup M] [Module A M] [LieRingModule L M] [IsFlatConnection A L M]
  [AddCommGroup M'] [Module A M'] [LieRingModule L M'] [IsFlatConnection A L M']

/-- A linear map as one of twisted modules. -/
def twistMap (χ : closedForms A L) (f : M →ₗ[A] M') : Twist χ M →ₗ[A] Twist χ M' := f

theorem twistMap_lie (χ : closedForms A L) {f : M →ₗ[A] M'} (hf : ∀ (x : L) m, f ⁅x, m⁆ = ⁅x, f m⁆)
    (x : L) (m : Twist χ M) : twistMap χ f ⁅x, m⁆ = ⁅x, twistMap χ f m⁆ := by
  obtain ⟨m, rfl⟩ := (toTwist χ M).surjective m
  change f (⁅x, m⁆ + χ.1 x • m) = ⁅x, f m⁆ + χ.1 x • f m
  rw [map_add, map_smul, hf]

end Twist

namespace TwistedMonoidAlgebra

variable {M : Type} [AddCommMonoid M] (χ : M →+ closedForms A L) {P : Type u} [AddCommGroup P]
  [Module A P]

variable [Algebra ℚ A] {E : Type u} [AddCommGroup E] [Module A E] [LieRingModule L E]
  [IsFlatConnection A L E] [LieRingModule L P] [IsFlatConnection A L P]

/-- **The monoid algebra with coefficients in the symmetric algebra of a finite sum of copies of a
flat connection is a sum of twisted tensor powers.** -/
theorem exists_pieces {κ : Type} [Fintype κ] {inc : κ → E →ₗ[A] P} {proj : κ → P →ₗ[A] E}
    (hinc : ∀ a (x : L) e, inc a ⁅x, e⁆ = ⁅x, inc a e⁆)
    (hproj : ∀ a (x : L) p, proj a ⁅x, p⁆ = ⁅x, proj a p⁆) (h : ∀ p, ∑ a, inc a (proj a p) = p) :
    ∃ (J : Type) (m : J → M) (n : J → ℕ)
      (ι : ∀ j, Twist (χ (m j)) (TensorPower A L E (n j)) →ₗ[A]
        TwistedMonoidAlgebra χ (SymmetricAlgebra A P))
      (π : ∀ j, TwistedMonoidAlgebra χ (SymmetricAlgebra A P) →ₗ[A]
        Twist (χ (m j)) (TensorPower A L E (n j))),
      (∀ j (x : L) t, ι j ⁅x, t⁆ = ⁅x, ι j t⁆) ∧ (∀ j (x : L) f, π j ⁅x, f⁆ = ⁅x, π j f⁆) ∧
      (∀ j t, ∃ s, parts A P s = monomial (n j) s ∧
        ι j t = single χ (m j) (toTwist (χ (m j)) _ s)) ∧
      (∀ m₀ n₀, ∃ F : Finset J, (∀ j ∈ F, m j = m₀ ∧ n j = n₀) ∧
        ∀ s, parts A P s = monomial n₀ s → ∑ j ∈ F, ι j (π j (single χ m₀ (toTwist _ _ s))) =
          single χ m₀ (toTwist _ _ s)) ∧
      ∀ f, ∀ᶠ F : Finset J in Filter.atTop, ∑ j ∈ F, ι j (π j f) = f := by
  choose W hW i p hi hp hdeg hsum using Detection.exists_parts hinc hproj h
  have hpart (n : ℕ) (s : SymmetricAlgebra A P) : part A P n (part A P n s) = part A P n s := by
    rw [← hsum n s, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [part_apply, hdeg, coeff_monomial_same]
  have hpiece (m : M) (n : ℕ) (s : SymmetricAlgebra A P) :
      ∑ w, single χ m (twistMap (χ m) (i n w) (twistMap (χ m) (p n w ∘ₗ part A P n)
        (coeff χ m (single χ m (toTwist (χ m) _ s))))) =
        single χ m (toTwist (χ m) _ (part A P n s)) := by
    refine (map_sum (single χ m) _ _).symm.trans (congrArg (single χ m) ?_)
    rw [coeff_single_self]
    exact (hsum n (part A P n s)).trans (hpart n s)
  refine ⟨Σ j : M × ℕ, W j.2, fun j ↦ j.1.1, fun j ↦ j.1.2,
    fun j ↦ single χ j.1.1 ∘ₗ twistMap (χ j.1.1) (i j.1.2 j.2),
    fun j ↦ twistMap (χ j.1.1) (p j.1.2 j.2 ∘ₗ part A P j.1.2) ∘ₗ coeff χ j.1.1,
    fun j x t ↦ ?_, fun j x f ↦ ?_, fun j t ↦ ?_, fun m₀ n₀ ↦ ?_, fun f ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, twistMap_lie _ (hi _ _), lie_single]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, coeff_lie, twistMap_lie]
    intro x f
    rw [LinearMap.comp_apply, LinearMap.comp_apply, part_lie, hp]
  · exact ⟨i j.1.2 j.2 t, hdeg _ _ _, rfl⟩
  · refine ⟨Finset.univ.map (Function.Embedding.sigmaMk (m₀, n₀)), fun j hj ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hj
      exact ⟨rfl, rfl⟩
    · rw [Finset.sum_map]
      refine (hpiece m₀ n₀ s).trans ?_
      rw [part_apply, hs, coeff_monomial_same]
  · induction f using induction with
    | single m r =>
      obtain ⟨s, rfl⟩ := (toTwist (χ m) _).surjective r
      let N := (parts A P s).natDegree + 1
      refine Filter.eventually_atTop.2 ⟨((Finset.range N).map
        ⟨fun n ↦ (m, n), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩).sigma fun _ ↦ Finset.univ,
        fun F hF ↦ ?_⟩
      rw [← Finset.sum_subset hF fun j _ hj ↦ ?_]
      · rw [Finset.sum_sigma, Finset.sum_map]
        refine (Finset.sum_congr rfl fun n _ ↦ hpiece m n s).trans ?_
        rw [← map_sum, ← map_sum]
        congr 2
        conv_rhs => rw [← sum_part s, eval_eq_sum_range]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [part_apply, one_pow, mul_one]
      · obtain ⟨⟨m', n⟩, w⟩ := j
        by_cases h : m' = m
        · subst h
          have hn : N ≤ n := by
            by_contra hn
            exact hj (Finset.mem_sigma.2 ⟨Finset.mem_map.2 ⟨n, Finset.mem_range.2 (not_le.1 hn),
              rfl⟩, Finset.mem_univ _⟩)
          have h₀ : part A P n s = 0 := coeff_eq_zero_of_natDegree_lt hn
          rw [LinearMap.comp_apply, LinearMap.comp_apply, coeff_single_self]
          refine (congrArg (single χ m') ?_).trans (map_zero _)
          change i n w (p n w (part A P n s)) = 0
          rw [h₀, map_zero, map_zero]
        · rw [LinearMap.comp_apply, LinearMap.comp_apply, coeff_single_of_ne h, map_zero, map_zero]
          exact map_zero _
    | add f g hf hg =>
      refine (hf.and hg).mono fun F hF ↦ ?_
      simp only [map_add, Finset.sum_add_distrib, hF.1, hF.2]

omit [LieRinehartRing A L] [IsFlatConnection A L P] [LieRingModule L P] [Algebra ℚ A] in
variable {χ} in
/-- Products with powers of multiples of elements of the monoid. -/
theorem single_pow_mul_single {R : Type u} [CommRing R] [Algebra A R] (m₀ m : M) (s r : R) (n : ℕ) :
    single χ m₀ (toTwist (χ m₀) R s) ^ n * single χ m (toTwist (χ m) R r) =
      single χ (m + n • m₀) (toTwist (χ (m + n • m₀)) R (s ^ n * r)) := by
  have h : single χ m₀ (toTwist (χ m₀) R s) ^ n =
      single χ (n • m₀) (toTwist (χ (n • m₀)) R (s ^ n)) := AddMonoidAlgebra.single_pow m₀ s n
  rw [h, single_mul_single, add_comm m]

variable {χ} {K : Type u} [AddCommGroup K] [Module A K] [LieRingModule L K] [IsFlatConnection A L K]
  {δ : Module.End A K} [Module.Finite A L] [Module.Projective A L]

/-- **Exactness on a localised twisted monoid algebra**: let the product of a homogeneous element
`s` of the symmetric algebra and an element `m₀` of the monoid be horizontal.  If some power of it
carries each twisted tensor power into one with exact forms, then forms are exact after inverting
it. -/
theorem isFormExact_of_isLocalization {κ : Type} [Fintype κ] {inc : κ → E →ₗ[A] P}
    {proj : κ → P →ₗ[A] E} (hinc : ∀ a (x : L) e, inc a ⁅x, e⁆ = ⁅x, inc a e⁆)
    (hproj : ∀ a (x : L) p, proj a ⁅x, p⁆ = ⁅x, proj a p⁆) (h : ∀ p, ∑ a, inc a (proj a p) = p)
    {D : ℕ} {s : SymmetricAlgebra A P} (hs : parts A P s = monomial D s) {m₀ : M}
    (hlie : ∀ x : L, ⁅x, toTwist (χ m₀) _ s⁆ = 0) {C : Type u} [CommRing C] [Algebra A C]
    [Algebra (TwistedMonoidAlgebra χ (SymmetricAlgebra A P)) C]
    [IsScalarTower A (TwistedMonoidAlgebra χ (SymmetricAlgebra A P)) C] [LieRingModule L C]
    [IsFlatConnection A L C] [IsLocalization.Away (single χ m₀ (toTwist (χ m₀) _ s)) C]
    (hC : ∀ (x : L) (f g : C), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆)
    (hmap : ∀ (x : L) f, algebraMap (TwistedMonoidAlgebra χ (SymmetricAlgebra A P)) C ⁅x, f⁆ =
      ⁅x, algebraMap _ C f⁆)
    (hex : ∀ m n, ∃ N : ℕ,
      IsFormExact L (δ.lTensor (Twist (χ (m + N • m₀)) (TensorPower A L E (n + N * D))))) :
    IsFormExact L (δ.lTensor C) := by
  obtain ⟨J, m, n, ι, π, hι, hπ, hdeg, hF, hsum⟩ := exists_pieces χ hinc hproj h
  have hσ (x : L) : ⁅x, single χ m₀ (toTwist (χ m₀) _ s)⁆ = 0 := by
    rw [lie_single, hlie, map_zero]
  refine isFormExact_of_pieces (single χ m₀ (toTwist (χ m₀) _ s)) (fun x q ↦ ?_) (fun x q ↦ ?_) hmap
    hι hπ hsum fun j ↦ ?_
  · rw [lie_mul (fun x r r' ↦ by rw [SymmetricAlgebra.lie_mul, add_comm, mul_comm r']), hσ,
      zero_mul, zero_add]
  · rw [hC, ← hmap, hσ, map_zero, zero_mul, zero_add]
  · obtain ⟨N, hN⟩ := hex (m j) (n j)
    obtain ⟨F, hF, hF'⟩ := hF (m j + N • m₀) (n j + N * D)
    refine ⟨N, F, fun t ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨r, hr, h⟩ := hdeg j t
      rw [h, single_pow_mul_single]
      exact hF' _ (by rw [map_mul, map_pow, hs, hr, monomial_pow, monomial_mul_monomial, add_comm,
        mul_comm D])
    · obtain ⟨h, h'⟩ := hF i hi
      rw [h, h']
      exact hN

end TwistedMonoidAlgebra

end SatakeTheory.CoarseFunctor.Detect
