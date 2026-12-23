/-
Pairs sorted by a degree and the sums of their weights.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Pairs sorted by a degree

Pairs with a common index, sorted by the degree of the first part, are given by values that know the
index and the parts, and the sum of the products of the weights of their parts is a convolution.

## Main results

* `RefinedNotions.injective_sorted`: the values.
* `RefinedNotions.finsum_sorted_eq_convolve`: the sum.
-/

open FloerAnalysis

namespace RefinedNotions

/-- Pairs over a set of indices, sorted by a degree, are given by two values when the first value
gives the index and the degree, and both values together the pair. -/
theorem injective_sorted {G U V : Type*} {C : Set G} {X Y : G → Type*} {f : ∀ v, X v → U}
    {g : ∀ v, Y v → V} {P : ∀ v, X v → ℤ → Prop} {Q : ∀ v, Y v → ℤ → Prop} {n : ℤ}
    (hf : ∀ {v v'} {t : X v} {t' : X v'}, f v t = f v' t' → (⟨v, t⟩ : Σ v, X v) = ⟨v', t'⟩)
    (hg : ∀ {v} {s s' : Y v}, g v s = g v s' → s = s')
    (hP : ∀ {v} {t : X v} {k k'}, P v t k → P v t k' → k = k') :
    Function.Injective fun t : Σ (v : C) (k : ↥(Finset.Icc (0 : ℤ) n)),
      {t : X v.1 // P v.1 t k.1} × {s : Y v.1 // Q v.1 s (n - k.1)} =>
        (f t.1 t.2.2.1.1, g t.1 t.2.2.2.1) := by
  rintro ⟨⟨v, hv⟩, ⟨k, hk⟩, ⟨t, ht⟩, s, hs⟩ ⟨⟨v', hv'⟩, ⟨k', hk'⟩, ⟨t', ht'⟩, s', hs'⟩ e
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (hf h₁)
  obtain rfl := eq_of_heq h
  obtain rfl := hg h₂
  obtain rfl := hP ht ht'
  rfl

/-- The sum of the products of two weights over finitely many pairs. -/
theorem finsum_mul_eq_of_finite {X Y R : Type*} [CommRing R] [Finite (X × Y)] (f : X → R)
    (g : Y → R) : ∑ᶠ t : X × Y, f t.1 * g t.2 = (∑ᶠ a, f a) * ∑ᶠ b, g b := by
  rcases isEmpty_or_nonempty X with h | hX
  · rw [finsum_of_isEmpty, finsum_of_isEmpty f, zero_mul]
  rcases isEmpty_or_nonempty Y with h | hY
  · rw [finsum_of_isEmpty, finsum_of_isEmpty g, mul_zero]
  have := @Fintype.ofFinite X (Finite.prod_left Y)
  have := @Fintype.ofFinite Y (Finite.prod_right X)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- Sums of products over pairs sorted by an index and a degree are convolutions. -/
theorem finsum_sorted_eq_convolve {G G' G'' R : Type*} [CommRing R] {C : Set G} [Finite C]
    {X Y : G → Type*} {P : ∀ v, X v → ℤ → Prop} {Q : ∀ v, Y v → ℤ → Prop} {n : ℤ}
    [Finite (Σ (v : C) (k : ↥(Finset.Icc (0 : ℤ) n)),
      {t : X v.1 // P v.1 t k.1} × {s : Y v.1 // Q v.1 s (n - k.1)})]
    (f : ∀ v, X v → R) (g : ∀ v, Y v → R) (x : G') (z : G'') :
    ∑ᶠ t : Σ (v : C) (k : ↥(Finset.Icc (0 : ℤ) n)),
        {t : X v.1 // P v.1 t k.1} × {s : Y v.1 // Q v.1 s (n - k.1)},
      f t.1 t.2.2.1.1 * g t.1 t.2.2.2.1 =
    FlavourLevels.convolve (fun (_ : G') (v : C) k => ∑ᶠ t : {t : X v.1 // P v.1 t k}, f v t.1)
      (fun (v : C) (_ : G'') k => ∑ᶠ s : {s : Y v.1 // Q v.1 s k}, g v s.1) x z n := by
  have := Fintype.ofFinite C
  have h₁ := fun v : C => Finite.of_injective (Sigma.mk (β := fun v : C =>
    Σ k : ↥(Finset.Icc (0 : ℤ) n), {t : X v.1 // P v.1 t k.1} × {s : Y v.1 // Q v.1 s (n - k.1)}) v)
    sigma_mk_injective
  have h₂ := fun (v : C) (k : ↥(Finset.Icc (0 : ℤ) n)) => Finite.of_injective (Sigma.mk
    (β := fun k : ↥(Finset.Icc (0 : ℤ) n) => {t : X v.1 // P v.1 t k.1} ×
      {s : Y v.1 // Q v.1 s (n - k.1)}) k) sigma_mk_injective
  have := fun (v : C) (k : ↥(Finset.Icc (0 : ℤ) n)) =>
    Fintype.ofFinite ({t : X v.1 // P v.1 t k.1} × {s : Y v.1 // Q v.1 s (n - k.1)})
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma, FlavourLevels.convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc (0 : ℤ) n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_mul_eq_of_finite (fun t : {t : X v.1 // P v.1 t k.1} => f v t.1)
    fun s : {s : Y v.1 // Q v.1 s (n - k.1)} => g v s.1

end RefinedNotions
