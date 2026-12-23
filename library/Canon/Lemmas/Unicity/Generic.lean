import Canon.Lemmas.MatrixRep.Assembly
import Canon.Lemmas.RingTheory.RankOverCenter
import Canon.Lemmas.Unicity.Density
import Canon.Lemmas.Unicity.DimBound
import Canon.Lemmas.Unicity.Existence
import Canon.Lemmas.Unicity.PrimeSimple
import Canon.Lemmas.Unicity.SimpleFibre
import Canon.RingTheory.CharacterZariski
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The unicity theorem in module form

Let `R` be a prime algebra over an algebraically closed field `k`, finitely generated as an
algebra and finite as a module over its centre `Z`. There are a nonzero `c` in `Z` and a positive
natural number `N` such that `N ^ 2` is the dimension of `Frac(Z) ⊗[Z] R` over `Frac(Z)` and,
for every character `τ : Z →ₐ[k] k` with `τ c ≠ 0`, the fibre `R ⧸ (ker τ) R` is a simple ring
of dimension `N ^ 2`. Consequently, over such a `τ`, the simple modules with central character `τ`
all have dimension `N` and are isomorphic to each other, and every module with central character
`τ` is semisimple.

The file has six parts: the localisation of a prime algebra at the nonzero elements of its
centre, the generic structure of a prime algebra that is finite over its centre, its generic
fibres, the consequences for modules, the Azumaya property after inverting one nonzero central
element, and the consequences for classes of irreducible matrix representations.

## Main results

* `Unicity.exists_generic_fibres`
* `Unicity.finrank_eq_of_simple_fibre`
* `Unicity.nonempty_linearEquiv_of_simple_fibre`
* `Unicity.isSemisimpleModule_of_simple_fibre`
* `Unicity.exists_isAzumaya_localizationAway`
* `Unicity.exists_irrep_unicity`
-/

/-!
## The localisation of a prime algebra at the nonzero elements of its centre

Let `R` be an algebra over a commutative domain `Z` on which `Z` acts faithfully, prime in the
bare form `∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`. Then `R` has no `Z`-torsion, embeds in
`Frac(Z) ⊗[Z] R`, every element of the latter is a fraction `x / s` with `x` in `R`, the ring
`Frac(Z) ⊗[Z] R` is again prime, and if `Z` is the whole centre of `R` then `Frac(Z)` is the
whole centre of `Frac(Z) ⊗[Z] R`. This is the elementary part of Posner's theorem.

### Main results

* `Unicity.smul_eq_zero_of_prime`
* `Unicity.exists_smul_eq_one_tmul`
* `Unicity.one_tmul_injective`
* `Unicity.fracTensor_prime`
* `Unicity.fracTensor_isCentral`
-/

open scoped TensorProduct nonZeroDivisors

namespace Unicity

variable {Z R : Type*} [CommRing Z] [IsDomain Z] [Ring R] [Algebra Z R]

omit [IsDomain Z] in
/-- A prime algebra over a domain that acts faithfully is torsion-free. -/
theorem smul_eq_zero_of_prime (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) {z : Z} {x : R}
    (h : z • x = 0) : z = 0 ∨ x = 0 := by
  rcases hprime (algebraMap Z R z) x (fun r => by
    rw [Algebra.commutes, mul_assoc, ← Algebra.smul_def, h, mul_zero]) with h1 | h1
  · left; exact hinj (by rw [h1, map_zero])
  · right; exact h1

/-- The localisation `Frac(Z) ⊗ R` of an algebra over a domain at the nonzero scalars. -/
abbrev FracTensor (Z R : Type*) [CommRing Z] [Ring R] [Algebra Z R] : Type _ :=
  FractionRing Z ⊗[Z] R

/-- Every element of `Frac(Z) ⊗ R` is a fraction `x / s`. -/
theorem exists_smul_eq_one_tmul (α : FracTensor Z R) :
    ∃ (s : Z) (x : R), s ≠ 0 ∧ s • α = (1 : FractionRing Z) ⊗ₜ[Z] x := by
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj Z⁰ (TensorProduct.mk Z (FractionRing Z) R 1) α
  exact ⟨s, x, nonZeroDivisors.ne_zero s.2, h⟩

/-- A torsion-free algebra embeds in its localisation `Frac(Z) ⊗ R`. -/
theorem one_tmul_injective (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    Function.Injective (fun x : R => (1 : FractionRing Z) ⊗ₜ[Z] x) := by
  intro x y hxy
  have h : TensorProduct.mk Z (FractionRing Z) R 1 (x - y) = 0 := by
    simp only [TensorProduct.mk_apply, TensorProduct.tmul_sub]
    exact sub_eq_zero.mpr hxy
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff Z⁰ _).mp h
  rcases smul_eq_zero_of_prime hinj hprime (z := (s : Z)) (x := x - y) hs with h1 | h1
  · exact absurd h1 (nonZeroDivisors.ne_zero s.2)
  · exact sub_eq_zero.mp h1

/-- A nonzero element of `Z` acts injectively on `Frac(Z) ⊗ R`. -/
theorem smul_fracTensor_eq_zero {s : Z} (hs : s ≠ 0) {α : FracTensor Z R} (h : s • α = 0) :
    α = 0 := by
  have h1 : (algebraMap Z (FractionRing Z) s) • α = 0 := by
    rw [algebraMap_smul]; exact h
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact absurd ((map_eq_zero_iff _ (IsFractionRing.injective Z (FractionRing Z))).mp h2) hs
  · exact h2

/-- The localisation `Frac(Z) ⊗ R` of a prime algebra is prime. -/
theorem fracTensor_prime (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (α β : FracTensor Z R) (h : ∀ γ, α * γ * β = 0) : α = 0 ∨ β = 0 := by
  obtain ⟨s, a, hs, ha⟩ := exists_smul_eq_one_tmul α
  obtain ⟨t, b, ht, hb⟩ := exists_smul_eq_one_tmul β
  have key : ∀ r : R, a * r * b = 0 := by
    intro r
    apply one_tmul_injective hinj hprime
    show (1 : FractionRing Z) ⊗ₜ[Z] (a * r * b) = (1 : FractionRing Z) ⊗ₜ[Z] (0 : R)
    have : (1 : FractionRing Z) ⊗ₜ[Z] (a * r * b) =
        ((1 : FractionRing Z) ⊗ₜ[Z] a) * ((1 : FractionRing Z) ⊗ₜ[Z] r) *
          ((1 : FractionRing Z) ⊗ₜ[Z] b) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [this, ← ha, ← hb, TensorProduct.tmul_zero]
    simp only [smul_mul_assoc, mul_smul_comm, h, smul_zero]
  rcases hprime a b key with h1 | h1
  · left
    rw [h1, TensorProduct.tmul_zero] at ha
    exact smul_fracTensor_eq_zero hs ha
  · right
    rw [h1, TensorProduct.tmul_zero] at hb
    exact smul_fracTensor_eq_zero ht hb

/-- If `Z` is the whole centre of a prime algebra `R`, then `Frac(Z)` is the whole centre of
`Frac(Z) ⊗ R`. -/
theorem fracTensor_isCentral (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcentral : ∀ x : R, (∀ y, y * x = x * y) → x ∈ Set.range (algebraMap Z R)) :
    Algebra.IsCentral (FractionRing Z) (FracTensor Z R) := by
  refine ⟨fun α hα => ?_⟩
  rw [Subalgebra.mem_center_iff] at hα
  obtain ⟨s, a, hs, ha⟩ := exists_smul_eq_one_tmul α
  have hac : ∀ y, y * a = a * y := by
    intro y
    apply one_tmul_injective hinj hprime
    show (1 : FractionRing Z) ⊗ₜ[Z] (y * a) = (1 : FractionRing Z) ⊗ₜ[Z] (a * y)
    have h1 : (1 : FractionRing Z) ⊗ₜ[Z] (y * a) =
        ((1 : FractionRing Z) ⊗ₜ[Z] y) * ((1 : FractionRing Z) ⊗ₜ[Z] a) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have h2 : (1 : FractionRing Z) ⊗ₜ[Z] (a * y) =
        ((1 : FractionRing Z) ⊗ₜ[Z] a) * ((1 : FractionRing Z) ⊗ₜ[Z] y) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [h1, h2, ← ha]
    simp only [smul_mul_assoc, mul_smul_comm, hα]
  obtain ⟨z, hz⟩ := hcentral a hac
  rw [Algebra.mem_bot]
  refine ⟨algebraMap Z (FractionRing Z) z / algebraMap Z (FractionRing Z) s, ?_⟩
  have hs' : algebraMap Z (FractionRing Z) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Z (FractionRing Z))).mpr hs
  have h3 : s • (α - algebraMap (FractionRing Z) (FracTensor Z R)
      (algebraMap Z (FractionRing Z) z / algebraMap Z (FractionRing Z) s)) = 0 := by
    rw [smul_sub, ha, ← hz, sub_eq_zero]
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [TensorProduct.smul_tmul', Algebra.smul_def s, mul_div_cancel₀ _ hs']
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  exact (sub_eq_zero.mp (smul_fracTensor_eq_zero hs h3)).symm

end Unicity

/-!
## Generic structure of a prime algebra that is finite over its centre

Let `R` be a prime algebra, finite as a module over its centre `Z`, and let `n` be the dimension
of `Frac(Z) ⊗[Z] R` over `Frac(Z)`. There are `b 0, …, b (n - 1)` in `R`, linearly independent
over `Z`, a nonzero `c` in `Z` and coordinates `ℓ x j` in `Z` with `c • x = ∑ j, ℓ x j • b j` for
every `x`, such that every matrix unit `x ↦ ℓ x j • b i` is a finite sum of maps `x ↦ u * x * v`
with `u`, `v` in `R`. In other words, after inverting `c` the algebra is free over its centre and
the sandwich map onto the endomorphisms is onto. The proof localises at the nonzero elements of
`Z`, where the algebra is central simple, and clears denominators.

### Main results

* `Unicity.exists_basis_one_tmul`
* `Unicity.exists_generic_data`
* `Unicity.exists_generic_data_center`
-/

open scoped TensorProduct nonZeroDivisors

namespace Unicity

section General

variable {Z R : Type*} [CommRing Z] [IsDomain Z] [Ring R] [Algebra Z R]

/-- A finite sum of sandwich maps indexed by a finite set of pairs is a sum indexed by `Fin m`. -/
theorem exists_fin_sum_mul_mul_eq {A : Type*} [Ring A] (S : Finset (A × A)) :
    ∃ (m : ℕ) (u v : Fin m → A), ∀ x, ∑ p ∈ S, p.1 * x * p.2 = ∑ l, u l * x * v l := by
  refine ⟨S.card, fun l => (S.equivFin.symm l).1.1, fun l => (S.equivFin.symm l).1.2, fun x => ?_⟩
  rw [← Finset.sum_coe_sort S (fun p => p.1 * x * p.2)]
  exact (Equiv.sum_comp S.equivFin.symm (fun p : S => p.1.1 * x * p.1.2)).symm

/-- There is a basis of `Frac(Z) ⊗ R` consisting of elements of `R`. -/
theorem exists_basis_one_tmul [Module.Finite Z R] :
    ∃ (b : Fin (Module.finrank (FractionRing Z) (FracTensor Z R)) → R)
      (B : Module.Basis (Fin (Module.finrank (FractionRing Z) (FracTensor Z R)))
        (FractionRing Z) (FracTensor Z R)),
      ∀ i, B i = (1 : FractionRing Z) ⊗ₜ[Z] b i := by
  classical
  have hspan : ⊤ ≤ Submodule.span (FractionRing Z)
      (Set.range (fun x : R => ((1 : FractionRing Z) ⊗ₜ[Z] x : FracTensor Z R))) := by
    intro α _
    obtain ⟨s, x, hs, hx⟩ := exists_smul_eq_one_tmul α
    have hs' : algebraMap Z (FractionRing Z) s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Z (FractionRing Z))).mpr hs
    have : α = (algebraMap Z (FractionRing Z) s)⁻¹ • ((1 : FractionRing Z) ⊗ₜ[Z] x) := by
      rw [← hx, ← algebraMap_smul (FractionRing Z) s α, smul_smul, inv_mul_cancel₀ hs', one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let B₀ := Module.Basis.ofSpan hspan
  let _ := FiniteDimensional.fintypeBasisIndex B₀
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B₀).symm
  let B := B₀.reindex e
  have hB : ∀ i, ∃ x : R, (1 : FractionRing Z) ⊗ₜ[Z] x = B i := by
    intro i
    have : B i ∈ Set.range B₀ := by
      rw [Module.Basis.reindex_apply]; exact Set.mem_range_self _
    exact Module.Basis.ofSpan_subset hspan this
  choose b hb using hB
  exact ⟨b, B, fun i => (hb i).symm⟩


omit [IsDomain Z] in
/-- The generic structure of an algebra `R` over `Z` read off from a localisation `S` of `Z` at
a submonoid `M`: if `S ⊗[Z] R` has a basis over `S` consisting of elements `1 ⊗ b j` of `R`, if
`R` embeds in `S ⊗[Z] R`, and if every `S`-linear endomorphism of `S ⊗[Z] R` is a finite sum
of maps `y ↦ u * y * v`, then there are an element `c` of `M` and coordinates `ℓ x j` in `Z`
with `c • x = ∑ j, ℓ x j • b j`, such that every matrix unit `x ↦ ℓ x j • b i` is a sum of maps
`x ↦ u * x * v` with `u`, `v` in `R`. -/
theorem exists_generic_data_of_isLocalization [Module.Finite Z R] (M : Submonoid Z)
    (S : Type*) [CommRing S] [Algebra Z S] [IsLocalization M S]
    (hS : Function.Injective (algebraMap Z S))
    (hΦ : Function.Injective (TensorProduct.mk Z S R 1))
    {n : ℕ} (b : Fin n → R) (B : Module.Basis (Fin n) S (S ⊗[Z] R))
    (hB : ∀ i, B i = (1 : S) ⊗ₜ[Z] b i)
    (hsw : ∀ f : Module.End S (S ⊗[Z] R),
      ∃ T : Finset ((S ⊗[Z] R) × (S ⊗[Z] R)), ∀ y, f y = ∑ p ∈ T, p.1 * y * p.2) :
    ∃ (c : Z) (ℓ : R → Fin n → Z), c ∈ M ∧ LinearIndependent Z b ∧
      (∀ x, c • x = ∑ j, ℓ x j • b j) ∧
      ∀ i j, ∃ (m : ℕ) (u v : Fin m → R), ∀ x, ∑ l, u l * x * v l = ℓ x j • b i := by
  classical
  let Φ : R →ₐ[Z] S ⊗[Z] R := Algebra.TensorProduct.includeRight
  have hΦ1 : ∀ x, Φ x = (1 : S) ⊗ₜ[Z] x := fun x => rfl
  have hΦinj : Function.Injective Φ := hΦ
  have hB' : ∀ i, B i = Φ (b i) := hB
  -- linear independence of `b` over `Z`
  have hbli : LinearIndependent Z b := by
    apply LinearIndependent.of_comp Φ.toLinearMap
    have h1 : LinearIndependent S (⇑Φ.toLinearMap ∘ b) := by
      have : (⇑Φ.toLinearMap ∘ b) = B := by
        funext i; simp [hB']
      rw [this]; exact B.linearIndependent
    refine h1.restrict_scalars ?_
    intro z w hzw
    apply hS
    simpa [Algebra.smul_def] using hzw
  -- a common denominator `c₀` for the coordinates of the elements of `R`
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := Z) (M := R)
  obtain ⟨c₀, hc₀⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun p : G × Fin n => B.repr (Φ (p.1 : R)) p.2)
  have hint : ∀ x : R, ∀ j, ∃ m : Z,
      algebraMap Z S m = (c₀ : Z) • B.repr (Φ x) j := by
    intro x
    have hx : x ∈ Submodule.span Z (G : Set R) := by rw [hG]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => intro j; exact hc₀ (⟨x, hx⟩, j)
    | zero => intro j; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro j
      obtain ⟨m₁, h₁⟩ := hx j
      obtain ⟨m₂, h₂⟩ := hy j
      exact ⟨m₁ + m₂, by simp [h₁, h₂, smul_add]⟩
    | smul a x _ hx =>
      intro j
      obtain ⟨m, hm⟩ := hx j
      refine ⟨a * m, ?_⟩
      rw [map_mul, hm, map_smul, ← algebraMap_smul S a (Φ x), map_smul,
        Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
      ring
  choose m hm using hint
  have key1 : ∀ x, (c₀ : Z) • x = ∑ j, m x j • b j := by
    intro x
    apply hΦinj
    rw [map_smul, map_sum]
    conv_lhs => rw [← B.sum_repr (Φ x)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hB', ← algebraMap_smul S (m x j), hm, smul_assoc]
  -- the matrix units of `S ⊗ R` are sums of sandwich maps
  have hsw' : ∀ p : Fin n × Fin n,
      ∃ (m : ℕ) (u v : Fin m → S ⊗[Z] R),
        ∀ y, (B.repr y p.2) • B p.1 = ∑ l, u l * y * v l := by
    intro p
    obtain ⟨T, hT⟩ := hsw ((B.coord p.2).smulRight (B p.1))
    obtain ⟨m, u, v, h⟩ := exists_fin_sum_mul_mul_eq T
    exact ⟨m, u, v, fun y => by rw [← h, ← hT]; rfl⟩
  choose ι u v huv using hsw'
  obtain ⟨s, hs⟩ := IsLocalizedModule.exist_integer_multiples_of_finite M
    (TensorProduct.mk Z S R 1)
    (fun x : (Σ p, Fin (ι p)) ⊕ (Σ p, Fin (ι p)) =>
      Sum.elim (fun x : Σ p, Fin (ι p) => u x.1 x.2) (fun x : Σ p, Fin (ι p) => v x.1 x.2) x)
  have hsu : ∀ p l, ∃ a : R, Φ a = (s : Z) • u p l := fun p l => hs (Sum.inl ⟨p, l⟩)
  have hsv : ∀ p l, ∃ a : R, Φ a = (s : Z) • v p l := fun p l => hs (Sum.inr ⟨p, l⟩)
  choose a ha using hsu
  choose a' ha' using hsv
  refine ⟨(s : Z) * s * c₀, fun x j => (s : Z) * s * m x j, ?_, hbli, ?_, ?_⟩
  · exact mul_mem (mul_mem s.2 s.2) c₀.2
  · intro x
    rw [mul_smul, key1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_smul]
  · intro i j
    refine ⟨ι (i, j), fun l => (c₀ : Z) • a (i, j) l, a' (i, j), fun x => ?_⟩
    apply hΦinj
    rw [map_sum, map_smul, ← hB', mul_smul, ← algebraMap_smul S (m x j), hm]
    have h1 : ∀ l, Φ ((c₀ : Z) • a (i, j) l * x * a' (i, j) l) =
        ((s : Z) * s * c₀) • (u (i, j) l * Φ x * v (i, j) l) := by
      intro l
      rw [map_mul, map_mul, map_smul, ha, ha']
      simp only [smul_mul_assoc, mul_smul_comm, mul_smul]
      rw [smul_comm (c₀ : Z)]
    rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.smul_sum, ← huv (i, j) (Φ x)]
    simp only [mul_smul, smul_assoc]

/-- The generic structure of a prime algebra `R`, finite as a module over its centre `Z`:
elements `b j` of `R` forming a basis after inverting a nonzero central `c`, with coordinate
functions `ℓ`, such that every matrix unit `x ↦ ℓ x j • b i` is a sum of maps `x ↦ u * x * v`. -/
theorem exists_generic_data [Module.Finite Z R] [Nontrivial R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcentral : ∀ x : R, (∀ y, y * x = x * y) → x ∈ Set.range (algebraMap Z R)) :
    ∃ (b : Fin (Module.finrank (FractionRing Z) (FracTensor Z R)) → R) (c : Z)
      (ℓ : R → Fin (Module.finrank (FractionRing Z) (FracTensor Z R)) → Z),
      c ≠ 0 ∧ LinearIndependent Z b ∧ (∀ x, c • x = ∑ j, ℓ x j • b j) ∧
      ∀ i j, ∃ (m : ℕ) (u v : Fin m → R), ∀ x, ∑ l, u l * x * v l = ℓ x j • b i := by
  classical
  obtain ⟨b, B, hB⟩ := exists_basis_one_tmul (Z := Z) (R := R)
  have hΦinj : Function.Injective (TensorProduct.mk Z (FractionRing Z) R 1) :=
    one_tmul_injective hinj hprime
  have : Nontrivial (FracTensor Z R) := hΦinj.nontrivial
  have : IsSimpleRing (FracTensor Z R) :=
    isSimpleRing_of_prime_of_finiteDimensional (FractionRing Z) (fracTensor_prime hinj hprime)
  have : Algebra.IsCentral (FractionRing Z) (FracTensor Z R) :=
    fracTensor_isCentral hinj hprime hcentral
  obtain ⟨c, ℓ, hc, hli, h1, h2⟩ := exists_generic_data_of_isLocalization Z⁰ (FractionRing Z)
    (IsFractionRing.injective Z (FractionRing Z)) hΦinj b B hB
    (exists_finset_sum_mul_mul_eq (FractionRing Z) (FracTensor Z R))
  exact ⟨b, c, ℓ, nonZeroDivisors.ne_zero hc, hli, h1, h2⟩

end General

section Centre

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- The centre of an algebra acts on the algebra as an algebra. -/
abbrev centerAlgebra (k R : Type*) [Field k] [Ring R] [Algebra k R] :
    Algebra (Subalgebra.center k R) R :=
  Algebra.ofModule (fun z x y => by simp [Subalgebra.smul_def, mul_assoc])
    (fun z x y => by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, ((Subalgebra.mem_center_iff (R := k)).mp z.2 x)])

/-- The generic structure of a prime algebra that is finite as a module over its centre,
in terms of the centre as a subalgebra. -/
theorem exists_generic_data_center [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subalgebra.center k R) R] :
    ∃ (b : Fin (Module.finrank (FractionRing (Subalgebra.center k R))
        (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R)) → R)
      (c : Subalgebra.center k R)
      (ℓ : R → Fin (Module.finrank (FractionRing (Subalgebra.center k R))
        (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R)) →
          Subalgebra.center k R),
      c ≠ 0 ∧ LinearIndependent (Subalgebra.center k R) b ∧
      (∀ x, (c : R) * x = ∑ j, (ℓ x j : R) * b j) ∧
      ∀ i j, ∃ (m : ℕ) (u v : Fin m → R), ∀ x, ∑ l, u l * x * v l = (ℓ x j : R) * b i := by
  let _ := centerAlgebra k R
  have := center_isDomain_of_prime (k := k) hprime
  have hmap : ∀ z : Subalgebra.center k R, algebraMap (Subalgebra.center k R) R z = (z : R) :=
    fun z => by simp [Algebra.algebraMap_eq_smul_one, Subalgebra.smul_def]
  have hinj : Function.Injective (algebraMap (Subalgebra.center k R) R) := by
    intro z w h; rw [hmap, hmap] at h; exact Subtype.ext h
  have hcentral : ∀ x : R, (∀ y, y * x = x * y) →
      x ∈ Set.range (algebraMap (Subalgebra.center k R) R) := by
    intro x hx
    exact ⟨⟨x, (Subalgebra.mem_center_iff (R := k)).mpr hx⟩, hmap _⟩
  obtain ⟨b, c, ℓ, hc, hli, h1, h2⟩ := exists_generic_data hinj hprime hcentral
  exact ⟨b, c, ℓ, hc, hli, h1, h2⟩

end Centre

end Unicity

/-!
## The generic fibre of a prime algebra that is finite over its centre

Let `R` be a prime algebra over a field `k`, finite as a module over its centre `Z`. For a
character `τ : Z →ₐ[k] k` let `fibreIdeal τ` be the two-sided ideal `(ker τ) R`. There is a
nonzero `c` in `Z` such that for every `τ` with `τ c ≠ 0` the quotient `R ⧸ fibreIdeal τ` is a
simple ring whose dimension over `k` is the dimension of `Frac(Z) ⊗[Z] R` over `Frac(Z)`: on
the open set `τ c ≠ 0` the algebra is Azumaya.

### Main definitions and results

* `Unicity.fibreIdeal`
* `Unicity.smul_eq_zero_of_mem_fibreIdeal`
* `Unicity.isSimpleRing_quotient_fibreIdeal`
* `Unicity.exists_simple_fibres`
-/

open scoped TensorProduct

namespace Unicity

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- The two-sided ideal `(ker τ) R` of `R` generated by the kernel of a character `τ` of the
centre of `R`. -/
def fibreIdeal (τ : Subalgebra.center k R →ₐ[k] k) : Ideal R where
  carrier := ((RingHom.ker (τ : Subalgebra.center k R →+* k)) •
    (⊤ : Submodule (Subalgebra.center k R) R) : Submodule (Subalgebra.center k R) R)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' := fun r x hx => by
    refine Submodule.smul_induction_on (p := fun x => r • x ∈ ((RingHom.ker
      (τ : Subalgebra.center k R →+* k)) • (⊤ : Submodule (Subalgebra.center k R) R) :
        Submodule (Subalgebra.center k R) R)) hx ?_ ?_
    · intro z hz y _
      have : r • z • y = z • (r * y) := by
        simp only [Subalgebra.smul_def, smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc, (Subalgebra.mem_center_iff (R := k)).mp z.2 r]
      rw [this]
      exact Submodule.smul_mem_smul hz Submodule.mem_top
    · intro x y hx hy
      rw [smul_add]; exact Submodule.add_mem _ hx hy

/-- Membership in the fibre ideal, as a submodule over the centre. -/
theorem mem_fibreIdeal {τ : Subalgebra.center k R →ₐ[k] k} {x : R} :
    x ∈ fibreIdeal τ ↔ x ∈ ((RingHom.ker (τ : Subalgebra.center k R →+* k)) •
      (⊤ : Submodule (Subalgebra.center k R) R) : Submodule (Subalgebra.center k R) R) :=
  Iff.rfl

/-- The fibre ideal is two-sided. -/
instance fibreIdeal_isTwoSided (τ : Subalgebra.center k R →ₐ[k] k) :
    (fibreIdeal τ).IsTwoSided := by
  refine ⟨fun {x} r hx => ?_⟩
  rw [mem_fibreIdeal] at hx ⊢
  refine Submodule.smul_induction_on (p := fun x => x * r ∈ ((RingHom.ker
      (τ : Subalgebra.center k R →+* k)) • (⊤ : Submodule (Subalgebra.center k R) R) :
        Submodule (Subalgebra.center k R) R)) hx ?_ ?_
  · intro z hz y _
    have : z • y * r = z • (y * r) := by
      simp only [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    rw [this]
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  · intro x y hx hy
    rw [add_mul]; exact Submodule.add_mem _ hx hy

/-- Modulo the fibre ideal of `τ`, a central element `z` is the scalar `τ z`. -/
theorem center_mul_sub_mem_fibreIdeal (τ : Subalgebra.center k R →ₐ[k] k)
    (z : Subalgebra.center k R) (x : R) : (z : R) * x - τ z • x ∈ fibreIdeal τ := by
  rw [mem_fibreIdeal]
  have h : (z : R) * x - τ z • x = (z - algebraMap k (Subalgebra.center k R) (τ z)) • x := by
    rw [sub_smul, Subalgebra.smul_def, smul_eq_mul, algebraMap_smul]
  rw [h]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [RingHom.mem_ker]
  simp


section Data

variable {n : ℕ} {b : Fin n → R} {c : Subalgebra.center k R}
  {ℓ : R → Fin n → Subalgebra.center k R}

/-- Coordinates with respect to a linearly independent family are unique. -/
theorem coord_unique (hli : LinearIndependent (Subalgebra.center k R) b)
    (h1 : ∀ x, (c : R) * x = ∑ j, (ℓ x j : R) * b j) {x : R}
    {w : Fin n → Subalgebra.center k R} (hw : (c : R) * x = ∑ j, (w j : R) * b j) :
    w = ℓ x := by
  have h : ∑ j, (w j - ℓ x j) • b j = 0 := by
    simp only [sub_smul, Subalgebra.smul_def, smul_eq_mul, Finset.sum_sub_distrib]
    rw [← hw, ← h1, sub_self]
  funext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h j)

/-- The coordinates are additive. -/
theorem coord_add (hli : LinearIndependent (Subalgebra.center k R) b)
    (h1 : ∀ x, (c : R) * x = ∑ j, (ℓ x j : R) * b j) (x y : R) :
    ℓ (x + y) = ℓ x + ℓ y := by
  symm
  apply coord_unique hli h1
  simp only [Pi.add_apply, Subalgebra.coe_add, add_mul, Finset.sum_add_distrib]
  rw [mul_add, h1 x, h1 y]

/-- The coordinates are linear over the centre. -/
theorem coord_smul (hli : LinearIndependent (Subalgebra.center k R) b)
    (h1 : ∀ x, (c : R) * x = ∑ j, (ℓ x j : R) * b j) (z : Subalgebra.center k R) (y : R) :
    ℓ (z • y) = fun j => z * ℓ y j := by
  symm
  apply coord_unique hli h1
  simp only [Subalgebra.coe_mul, mul_assoc]
  rw [← Finset.mul_sum, ← h1 y, Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    (Subalgebra.mem_center_iff (R := k)).mp z.2 c]

/-- The coordinates of an element of the fibre ideal of `τ` lie in the kernel of `τ`. -/
theorem coord_mem_ker (hli : LinearIndependent (Subalgebra.center k R) b)
    (h1 : ∀ x, (c : R) * x = ∑ j, (ℓ x j : R) * b j) (τ : Subalgebra.center k R →ₐ[k] k)
    {x : R} (hx : x ∈ fibreIdeal τ) (j : Fin n) : τ (ℓ x j) = 0 := by
  rw [mem_fibreIdeal] at hx
  refine Submodule.smul_induction_on (p := fun x => τ (ℓ x j) = 0) hx ?_ ?_
  · intro z hz y _
    rw [coord_smul hli h1, map_mul, show τ z = 0 from hz, zero_mul]
  · intro x y hx hy
    rw [coord_add hli h1, Pi.add_apply, map_add, hx, hy, add_zero]

/-- **Generic fibre.** If `τ c ≠ 0`, the quotient of `R` by the fibre ideal of `τ` is a simple
ring whose dimension is the number of basis elements `b j`. -/
theorem isSimpleRing_quotient_fibreIdeal (hn : 0 < n)
    (hli : LinearIndependent (Subalgebra.center k R) b)
    (h1 : ∀ x, (c : R) * x = ∑ j, (ℓ x j : R) * b j)
    (h2 : ∀ i j, ∃ (m : ℕ) (u v : Fin m → R), ∀ x, ∑ l, u l * x * v l = (ℓ x j : R) * b i)
    (τ : Subalgebra.center k R →ₐ[k] k) (hτ : τ c ≠ 0) :
    IsSimpleRing (R ⧸ fibreIdeal τ) ∧ Module.finrank k (R ⧸ fibreIdeal τ) = n := by
  classical
  let π : R →ₐ[k] R ⧸ fibreIdeal τ := Ideal.Quotient.mkₐ k (fibreIdeal τ)
  have hπsurj : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k _
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ fibreIdeal τ := fun x => Ideal.Quotient.eq_zero_iff_mem
  -- central elements act as scalars
  have hcen : ∀ (z : Subalgebra.center k R) (x : R), π ((z : R) * x) = τ z • π x := by
    intro z x
    have := (hπ0 _).mpr (center_mul_sub_mem_fibreIdeal τ z x)
    rw [map_sub, sub_eq_zero] at this
    rw [this, map_smul]
  -- the images of the `b j` span
  have hexp : ∀ x, τ c • π x = ∑ j, τ (ℓ x j) • π (b j) := by
    intro x
    rw [← hcen, h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => hcen _ _
  have hspan : ⊤ ≤ Submodule.span k (Set.range (π ∘ b)) := by
    intro y _
    obtain ⟨x, rfl⟩ := hπsurj y
    have : π x = (τ c)⁻¹ • ∑ j, τ (ℓ x j) • π (b j) := by
      rw [← hexp, smul_smul, inv_mul_cancel₀ hτ, one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨j, rfl⟩
  -- the images of the `b j` are linearly independent
  have hlin : LinearIndependent k (π ∘ b) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hx : ∑ j, g j • b j ∈ fibreIdeal τ := by
      rw [← hπ0, map_sum]
      simpa [map_smul] using hg
    have hw : (fun j => c * algebraMap k (Subalgebra.center k R) (g j)) = ℓ (∑ j, g j • b j) := by
      apply coord_unique hli h1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.coe_mul, mul_assoc, Subalgebra.coe_algebraMap, ← Algebra.smul_def]
    have := coord_mem_ker hli h1 τ hx j
    rw [← hw, map_mul, AlgHom.commutes] at this
    simpa [hτ] using this
  let Bk : Module.Basis (Fin n) k (R ⧸ fibreIdeal τ) := Module.Basis.mk hlin hspan
  have hfin : Module.finrank k (R ⧸ fibreIdeal τ) = n := by
    rw [Module.finrank_eq_card_basis Bk, Fintype.card_fin]
  refine ⟨?_, hfin⟩
  have : Module.Finite k (R ⧸ fibreIdeal τ) := Module.Finite.of_basis Bk
  have hnt : Nontrivial (R ⧸ fibreIdeal τ) :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [hfin]; exact hn)
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨hnt, fun J hJ => ?_⟩
  by_cases hJ0 : J = ⊥
  · exact Or.inl hJ0
  right
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨x, rfl⟩ := hπsurj y
  have hsmulJ : ∀ (α : k) (w : R ⧸ fibreIdeal τ), w ∈ J → α • w ∈ J := by
    intro α w hw
    rw [Algebra.smul_def]
    exact J.mul_mem_left _ hw
  -- some coordinate of `x` survives
  have hj : ∃ j, τ (ℓ x j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hexp x
    simp only [hcon, zero_smul, Finset.sum_const_zero] at this
    rcases smul_eq_zero.mp this with h | h
    · exact hτ h
    · exact hy0 h
  obtain ⟨j, hj⟩ := hj
  -- hence every `π (b i)` lies in `J`
  have hb : ∀ i, π (b i) ∈ J := by
    intro i
    obtain ⟨m, u, v, huv⟩ := h2 i j
    have h3 : τ (ℓ x j) • π (b i) ∈ J := by
      rw [← hcen, ← huv x, map_sum]
      refine J.sum_mem fun l _ => ?_
      rw [map_mul, map_mul]
      exact J.mul_mem_right _ (J.mul_mem_left _ hy)
    have := hsmulJ (τ (ℓ x j))⁻¹ _ h3
    rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at this
  rw [eq_top_iff]
  intro y _
  obtain ⟨x', rfl⟩ := hπsurj y
  have h4 : τ c • π x' ∈ J := by
    rw [hexp]
    exact J.sum_mem fun j _ => hsmulJ _ _ (hb j)
  have := hsmulJ (τ c)⁻¹ _ h4
  rwa [smul_smul, inv_mul_cancel₀ hτ, one_smul] at this

end Data

/-- A module on which the centre acts through the character `τ` is killed by the fibre ideal
of `τ`. -/
theorem smul_eq_zero_of_mem_fibreIdeal {M : Type*} [AddCommGroup M] [Module k M] [Module R M]
    (τ : Subalgebra.center k R →ₐ[k] k)
    (hchar : ∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m)
    {a : R} (ha : a ∈ fibreIdeal τ) (m : M) : a • m = 0 := by
  rw [mem_fibreIdeal] at ha
  refine Submodule.smul_induction_on (p := fun a => a • m = 0) ha ?_ ?_
  · intro z hz y _
    rw [Subalgebra.smul_def, smul_eq_mul, mul_smul, hchar, show τ z = 0 from hz, zero_smul]
  · intro x y hx hy
    rw [add_smul, hx, hy, add_zero]

/-- **Generic Azumaya fibres.** For a prime algebra `R` that is finite as a module over its
centre `Z` there is a nonzero `c` in `Z` such that, for every character `τ` of `Z` with
`τ c ≠ 0`, the fibre `R ⧸ (ker τ) R` is a simple ring of dimension the rank of `R` over `Z`. -/
theorem exists_simple_fibres [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subalgebra.center k R) R] :
    ∃ c : Subalgebra.center k R, c ≠ 0 ∧ ∀ τ : Subalgebra.center k R →ₐ[k] k, τ c ≠ 0 →
      IsSimpleRing (R ⧸ fibreIdeal τ) ∧
      Module.finrank k (R ⧸ fibreIdeal τ) =
        Module.finrank (FractionRing (Subalgebra.center k R))
          (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R) := by
  obtain ⟨b, c, ℓ, hc, hli, h1, h2⟩ := exists_generic_data_center (k := k) hprime
  refine ⟨c, hc, fun τ hτ => isSimpleRing_quotient_fibreIdeal ?_ hli h1 h2 τ hτ⟩
  by_contra h0
  have hn0 : Module.finrank (FractionRing (Subalgebra.center k R))
      (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R) = 0 := by omega
  have h10 := h1 1
  have hsum : ∑ j, (ℓ 1 j : R) * b j = 0 :=
    Finset.sum_eq_zero fun j _ => absurd (lt_of_lt_of_eq j.2 hn0) (Nat.not_lt_zero _)
  rw [hsum, mul_one] at h10
  exact hc (Subtype.ext h10)

end Unicity

/-!
## Consequences for modules
-/

open scoped TensorProduct

namespace Unicity

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- **Generic fibres.** For a prime, finitely generated algebra `R` over an algebraically closed
field that is spanned over its centre `Z` by a finite set, there are a nonzero central `c` and a
positive natural number `N`, with `N ^ 2` the rank of `R` over `Z`, such that every fibre
`R ⧸ (ker τ) R` with `τ c ≠ 0` is a simple ring of dimension `N ^ 2`. -/
theorem exists_generic_fibres [IsAlgClosed k] [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) [Algebra.FiniteType k R]
    (s : Finset R) (hs : Submodule.span (Subalgebra.center k R) (s : Set R) = ⊤) :
    ∃ (c : Subalgebra.center k R) (N : ℕ), c ≠ 0 ∧ 0 < N ∧
      N ^ 2 = Module.finrank (FractionRing (Subalgebra.center k R))
        (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R) ∧
      ∀ τ : Subalgebra.center k R →ₐ[k] k, τ c ≠ 0 →
        IsSimpleRing (R ⧸ fibreIdeal τ) ∧ Module.finrank k (R ⧸ fibreIdeal τ) = N ^ 2 := by
  have : Module.Finite (Subalgebra.center k R) R := ⟨⟨s, hs⟩⟩
  have : IsDomain (Subalgebra.center k R) := center_isDomain_of_prime hprime
  have : Algebra.FiniteType k (Subalgebra.center k R) := finiteType_center_of_span_eq_top k R s hs
  obtain ⟨c, hc, hfib⟩ := exists_simple_fibres (k := k) hprime
  obtain ⟨τ₀, hτ₀⟩ := exists_algHom_apply_ne_zero (k := k) hc
  obtain ⟨M, _, _, _, _, _, _, hchar⟩ := exists_isSimpleModule_character s hs τ₀
  obtain ⟨hsimple, hrank⟩ := hfib τ₀ hτ₀
  have hN : Module.finrank k M ^ 2 = Module.finrank k (R ⧸ fibreIdeal τ₀) :=
    finrank_sq_eq_finrank_quotient_of_isSimpleRing k (fibreIdeal τ₀)
      (fun a ha m => smul_eq_zero_of_mem_fibreIdeal τ₀ hchar ha m)
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  refine ⟨c, Module.finrank k M, hc, Module.finrank_pos, hN.trans hrank, fun τ hτ => ?_⟩
  obtain ⟨h1, h2⟩ := hfib τ hτ
  exact ⟨h1, h2.trans (hN.trans hrank).symm⟩

section Fibre

variable (τ : Subalgebra.center k R →ₐ[k] k) [IsSimpleRing (R ⧸ fibreIdeal τ)]

/-- Over a simple fibre of dimension `N ^ 2`, a finite-dimensional simple module with central
character `τ` has dimension `N`. -/
theorem finrank_eq_of_simple_fibre [IsAlgClosed k] {N : ℕ}
    (hN : Module.finrank k (R ⧸ fibreIdeal τ) = N ^ 2) {M : Type*} [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] [IsSimpleModule R M] [FiniteDimensional k M]
    (hchar : ∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m) :
    Module.finrank k M = N := by
  have h := finrank_sq_eq_finrank_quotient_of_isSimpleRing k (fibreIdeal τ)
    (fun a ha (m : M) => smul_eq_zero_of_mem_fibreIdeal τ hchar ha m)
  rw [hN] at h
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h

/-- Over a simple fibre of finite dimension, any two simple modules with central character `τ`
are isomorphic. -/
theorem nonempty_linearEquiv_of_simple_fibre [Module.Finite k (R ⧸ fibreIdeal τ)]
    {M M' : Type*} [AddCommGroup M] [Module k M] [Module R M] [IsSimpleModule R M]
    [AddCommGroup M'] [Module k M'] [Module R M'] [IsSimpleModule R M']
    (hchar : ∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m)
    (hchar' : ∀ (z : Subalgebra.center k R) (m : M'), (z : R) • m = τ z • m) :
    Nonempty (M ≃ₗ[R] M') :=
  have : IsArtinianRing (R ⧸ fibreIdeal τ) := IsArtinianRing.of_finite k _
  nonempty_linearEquiv_of_isSimpleRing_quotient (fibreIdeal τ)
    (fun _ ha m => smul_eq_zero_of_mem_fibreIdeal τ hchar ha m)
    (fun _ ha m => smul_eq_zero_of_mem_fibreIdeal τ hchar' ha m)

/-- Over a simple fibre of finite dimension, every module with central character `τ` is
semisimple. -/
theorem isSemisimpleModule_of_simple_fibre [Module.Finite k (R ⧸ fibreIdeal τ)]
    {M : Type*} [AddCommGroup M] [Module k M] [Module R M]
    (hchar : ∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m) :
    IsSemisimpleModule R M :=
  have : IsArtinianRing (R ⧸ fibreIdeal τ) := IsArtinianRing.of_finite k _
  isSemisimpleModule_of_isSimpleRing_quotient (fibreIdeal τ)
    (fun _ ha m => smul_eq_zero_of_mem_fibreIdeal τ hchar ha m)

end Fibre

end Unicity

/-!
## Azumaya after inverting a central element

Let `R` be a prime algebra that is a finite module over its centre `Z`. The generic structure
gives a nonzero `c` in `Z` such that, for every nonzero commutative `Z`-algebra `S` in which `c`
is invertible, `S ⊗[Z] R` is an Azumaya algebra over `S`: it is free with basis `1 ⊗ b j`, and
the sandwich map onto its endomorphisms is onto, hence bijective by comparing ranks. For `S` the
localisation of `Z` away from `c` this says that `R` is almost Azumaya.

Conversely, if the localisation of `R` at a prime ideal `p` of `Z` is Azumaya, the generic
structure can be read off from that localisation, with `c` outside `p`. Hence the set of maximal
ideals of `Z` at which `R` is Azumaya is open, and it is dense when `Z` is a Jacobson ring.

### Main results

* `Unicity.isAzumaya_tensor_of_generic_data`
* `Unicity.exists_isAzumaya_tensor`, `Unicity.exists_finrank_fracTensor_eq_sq`
* `Unicity.exists_isAzumaya_localizationAway`
* `Unicity.exists_isAzumaya_tensor_of_isAzumaya_atPrime`
* `Unicity.exists_isAzumaya_localizationAtPrime`
* `Unicity.isOpen_setOf_isAzumaya_atPrime`, `Unicity.dense_setOf_isAzumaya_atPrime`
* `Unicity.isOpen_setOf_isAzumaya_atPrime_center`, `Unicity.dense_setOf_isAzumaya_atPrime_center`
* `Unicity.exists_isAzumaya_tensor_subringCenter`, `Unicity.exists_rankOverCenter_eq_sq`
-/

open scoped TensorProduct

namespace Unicity

section Azumaya

variable {Z R : Type*} [CommRing Z] [Ring R] [Algebra Z R] {n : ℕ} {b : Fin n → R} {c : Z}
  {ℓ : R → Fin n → Z}

/-- Coordinates with respect to a linearly independent family are unique. -/
theorem genericCoord_unique (hli : LinearIndependent Z b)
    (h1 : ∀ x, c • x = ∑ j, ℓ x j • b j) {x : R} {w : Fin n → Z}
    (hw : c • x = ∑ j, w j • b j) : w = ℓ x := by
  have h : ∑ j, (w j - ℓ x j) • b j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hw, ← h1, sub_self]
  funext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h j)

/-- The coordinate functions of the generic structure form a linear map. -/
theorem exists_linearMap_eq_genericCoord (hli : LinearIndependent Z b)
    (h1 : ∀ x, c • x = ∑ j, ℓ x j • b j) :
    ∃ L : R →ₗ[Z] (Fin n → Z), ∀ x, L x = ℓ x := by
  refine ⟨{ toFun := ℓ, map_add' := fun x y => ?_, map_smul' := fun z x => ?_ }, fun x => rfl⟩
  · symm
    apply genericCoord_unique hli h1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [smul_add, h1 x, h1 y]
  · symm
    apply genericCoord_unique hli h1
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [← Finset.smul_sum, ← h1 x, smul_comm]

/-- The coordinates of a member of the family. -/
theorem genericCoord_apply_self (hli : LinearIndependent Z b)
    (h1 : ∀ x, c • x = ∑ j, ℓ x j • b j) (i j : Fin n) :
    ℓ (b i) j = if j = i then c else 0 := by
  classical
  have h : (fun j => if j = i then c else 0) = ℓ (b i) := by
    apply genericCoord_unique hli h1
    simp
  rw [← h]

/-- **Generic freeness.** Given a family `b` in an algebra `R` over `Z` that is linearly
independent over `Z`, with coordinates `ℓ` after multiplication by `c`, the base change of `R`
to a commutative `Z`-algebra `S` in which `c` has an inverse `u` is free over `S` with basis
`1 ⊗ b j`, and the coordinates of `s ⊗ x` are `u * (ℓ x j • s)`. -/
theorem exists_basis_tensor_of_generic_data (hli : LinearIndependent Z b)
    (h1 : ∀ x, c • x = ∑ j, ℓ x j • b j) (S : Type*) [CommRing S] [Algebra Z S] {u : S}
    (hu : algebraMap Z S c * u = 1) :
    ∃ B : Module.Basis (Fin n) S (S ⊗[Z] R), (∀ j, B j = (1 : S) ⊗ₜ[Z] b j) ∧
      ∀ (s : S) (x : R) (j : Fin n), B.repr (s ⊗ₜ[Z] x) j = u * ℓ x j • s := by
  classical
  obtain ⟨L, hL⟩ := exists_linearMap_eq_genericCoord hli h1
  -- coordinate functionals on `S ⊗ R`
  let φ : Fin n → (S ⊗[Z] R →ₗ[S] S) := fun j =>
    (TensorProduct.AlgebraTensorModule.rid Z S S).toLinearMap ∘ₗ
      (((LinearMap.proj j : (Fin n → Z) →ₗ[Z] Z) ∘ₗ L).baseChange S)
  have hφ : ∀ j s x, φ j (s ⊗ₜ[Z] x) = ℓ x j • s := by
    intro j s x
    simp [φ, hL]
  let f : S ⊗[Z] R →ₗ[S] (Fin n → S) := LinearMap.pi φ
  let g : (Fin n → S) →ₗ[S] S ⊗[Z] R :=
    Fintype.linearCombination S (fun j => (1 : S) ⊗ₜ[Z] b j)
  have hgf : ∀ y, g (f y) = c • y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s x =>
      have h : ∀ j, (ℓ x j • s) • ((1 : S) ⊗ₜ[Z] b j) = s ⊗ₜ[Z] (ℓ x j • b j) := by
        intro j
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
      simp only [g, f, Fintype.linearCombination_apply, LinearMap.pi_apply, hφ, h]
      rw [← TensorProduct.tmul_sum, ← h1, TensorProduct.tmul_smul]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
  have hfg : ∀ w, f (g w) = c • w := by
    intro w
    funext i
    simp only [g, f, Fintype.linearCombination_apply, LinearMap.pi_apply, map_sum, map_smul, hφ,
      genericCoord_apply_self hli h1, Pi.smul_apply]
    simp [Algebra.smul_def, apply_ite (algebraMap Z S), mul_comm]
  let e : S ⊗[Z] R ≃ₗ[S] (Fin n → S) :=
    { (u • f) with
      invFun := g
      left_inv := fun y => by
        change g ((u • f) y) = y
        rw [LinearMap.smul_apply, map_smul, hgf, ← algebraMap_smul S c y, smul_smul, mul_comm, hu,
          one_smul]
      right_inv := fun w => by
        change (u • f) (g w) = w
        rw [LinearMap.smul_apply, hfg, ← algebraMap_smul S c w, smul_smul, mul_comm, hu,
          one_smul] }
  refine ⟨Module.Basis.ofEquivFun e, fun j => ?_, fun s x j => ?_⟩
  · rw [Module.Basis.coe_ofEquivFun]
    change g (Pi.single j 1) = _
    simp [g]
  · rw [Module.Basis.ofEquivFun_repr_apply]
    change u * φ j (s ⊗ₜ[Z] x) = _
    rw [hφ]

/-- The rank of the base change of `R` to a nonzero commutative `Z`-algebra in which `c` is
invertible is the number of members of the family `b`. -/
theorem finrank_tensor_of_generic_data (hli : LinearIndependent Z b)
    (h1 : ∀ x, c • x = ∑ j, ℓ x j • b j) (S : Type*) [CommRing S] [Nontrivial S] [Algebra Z S]
    (hc : IsUnit (algebraMap Z S c)) : Module.finrank S (S ⊗[Z] R) = n := by
  obtain ⟨u, hu⟩ := hc.exists_right_inv
  obtain ⟨B, -, -⟩ := exists_basis_tensor_of_generic_data hli h1 S hu
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- **Generic Azumaya property.** Given the generic structure of an algebra `R` over `Z` (a
family `b` that is linearly independent over `Z`, with coordinates `ℓ` after multiplication by
`c`, whose matrix units are sums of sandwich maps), the base change of `R` to any nonzero
commutative `Z`-algebra `S` in which `c` is invertible is an Azumaya algebra over `S`. -/
theorem isAzumaya_tensor_of_generic_data (hn : 0 < n) (hli : LinearIndependent Z b)
    (h1 : ∀ x, c • x = ∑ j, ℓ x j • b j)
    (h2 : ∀ i j, ∃ (m : ℕ) (u v : Fin m → R), ∀ x, ∑ l, u l * x * v l = ℓ x j • b i)
    (S : Type*) [CommRing S] [Nontrivial S] [Algebra Z S] (hc : IsUnit (algebraMap Z S c)) :
    IsAzumaya S (S ⊗[Z] R) := by
  classical
  obtain ⟨u, hu⟩ := hc.exists_right_inv
  obtain ⟨B, hB, hrepr⟩ := exists_basis_tensor_of_generic_data hli h1 S hu
  have : Module.Free S (S ⊗[Z] R) := Module.Free.of_basis B
  have : Module.Finite S (S ⊗[Z] R) := Module.Finite.of_basis B
  have : Nontrivial (S ⊗[Z] R) := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact B.equivFun.toEquiv.nontrivial
  have hsurj : Function.Surjective (AlgHom.mulLeftRight S (S ⊗[Z] R)) := by
    have hE : ∀ i j, ((B.coord j).smulRight (B i) : Module.End S (S ⊗[Z] R)) ∈
        LinearMap.range (AlgHom.mulLeftRight S (S ⊗[Z] R)).toLinearMap := by
      intro i j
      obtain ⟨m, p, q, hpq⟩ := h2 i j
      refine ⟨u • ∑ l, ((1 : S) ⊗ₜ[Z] p l) ⊗ₜ[S] MulOpposite.op ((1 : S) ⊗ₜ[Z] q l), ?_⟩
      rw [map_smul]
      apply TensorProduct.AlgebraTensorModule.ext
      intro s x
      simp only [AlgHom.toLinearMap_apply, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
        AlgHom.mulLeftRight_apply, MulOpposite.unop_op, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, LinearMap.smulRight_apply, Module.Basis.coord_apply, hrepr, hB]
      rw [← TensorProduct.tmul_sum, hpq, TensorProduct.tmul_smul]
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    intro F
    have hF : F = ∑ i, ∑ j, B.repr (F (B j)) i • (B.coord j).smulRight (B i) := by
      apply B.ext
      intro j'
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hsum : ∀ i, ∑ j, B.repr (F (B j)) i • (if j' = j then (1 : S) else 0) • B i =
          B.repr (F (B j')) i • B i := by
        intro i
        simp
      rw [Finset.sum_congr rfl fun i _ => hsum i, B.sum_repr]
    have hmem : F ∈ LinearMap.range (AlgHom.mulLeftRight S (S ⊗[Z] R)).toLinearMap := by
      rw [hF]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (hE i j)
    exact hmem
  have hinj : Function.Injective (AlgHom.mulLeftRight S (S ⊗[Z] R)) := by
    let B' : Module.Basis (Fin n) S (S ⊗[Z] R)ᵐᵒᵖ := B.map (MulOpposite.opLinearEquiv S)
    let e₁ : (S ⊗[Z] R) ⊗[S] (S ⊗[Z] R)ᵐᵒᵖ ≃ₗ[S] (Fin n × Fin n → S) :=
      (B.tensorProduct B').equivFun
    let e₂ : Module.End S (S ⊗[Z] R) ≃ₗ[S] Matrix (Fin n) (Fin n) S := LinearMap.toMatrix B B
    let e₃ : (Fin n × Fin n → S) ≃ₗ[S] (Fin n → Fin n → S) :=
      LinearEquiv.curry S S (Fin n) (Fin n)
    let i : (S ⊗[Z] R) ⊗[S] (S ⊗[Z] R)ᵐᵒᵖ ≃ₗ[S] Module.End S (S ⊗[Z] R) :=
      e₁.trans (e₃.trans e₂.symm)
    exact OrzechProperty.injective_of_surjective_of_injective i.toLinearMap
      (AlgHom.mulLeftRight S (S ⊗[Z] R)).toLinearMap i.injective hsurj
  exact { bij := ⟨hinj, hsurj⟩ }

/-- If the sandwich map of an algebra `A` over a commutative ring `S` is onto, every `S`-linear
endomorphism of `A` is a finite sum of maps `y ↦ u * y * v`. -/
theorem exists_finset_sum_mul_mul_eq_of_surjective (S A : Type*) [CommRing S] [Ring A]
    [Algebra S A] (h : Function.Surjective (AlgHom.mulLeftRight S A)) (f : Module.End S A) :
    ∃ T : Finset (A × A), ∀ y, f y = ∑ p ∈ T, p.1 * y * p.2 := by
  obtain ⟨t, rfl⟩ := h f
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨T.map ⟨fun p => (p.1, p.2.unop), fun p q h => by
    simpa [Prod.ext_iff] using h⟩, fun x => ?_⟩
  simp only [map_sum, LinearMap.sum_apply, AlgHom.mulLeftRight_apply, Finset.sum_map]
  rfl

/-- An Azumaya algebra over a field is a simple ring. -/
theorem isSimpleRing_of_isAzumaya_field (K B : Type*) [Field K] [Ring B] [Algebra K B]
    [hB : IsAzumaya K B] : IsSimpleRing B := by
  have hnt : Nontrivial B := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact one_ne_zero (α := K)
      (hB.toFaithfulSMul.eq_of_smul_eq_smul fun _ => Subsingleton.elim _ _)
  refine isSimpleRing_of_forall_exists_sum_mul_mul_eq fun x y hx => ?_
  have hker : LinearMap.ker (LinearMap.toSpanSingleton K B x) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a a' h
    simp only [LinearMap.toSpanSingleton_apply] at h
    exact smul_left_injective K hx h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hgx : g x = 1 := by
    have := congrArg (fun φ => φ 1) hg
    simpa using this
  obtain ⟨T, hT⟩ := exists_finset_sum_mul_mul_eq_of_surjective K B hB.bij.2
    (g.smulRight y)
  exact ⟨T, by rw [← hT x, LinearMap.smulRight_apply, hgx, one_smul]⟩

end Azumaya

section Prime

universe w

variable {Z R : Type*} [CommRing Z] [IsDomain Z] [Ring R] [Algebra Z R]

/-- A prime algebra `R` that is a finite module over its centre `Z` has a nonzero central element
`c` such that the base change of `R` to any nonzero commutative `Z`-algebra in which `c` is
invertible is an Azumaya algebra, of rank the dimension of `Frac(Z) ⊗[Z] R` over `Frac(Z)`. -/
theorem exists_isAzumaya_tensor [Module.Finite Z R] [Nontrivial R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcentral : ∀ x : R, (∀ y, y * x = x * y) → x ∈ Set.range (algebraMap Z R)) :
    ∃ c : Z, c ≠ 0 ∧ ∀ (S : Type w) [CommRing S] [Nontrivial S] [Algebra Z S],
      IsUnit (algebraMap Z S c) → IsAzumaya S (S ⊗[Z] R) ∧
        Module.finrank S (S ⊗[Z] R) = Module.finrank (FractionRing Z) (FracTensor Z R) := by
  obtain ⟨b, c, ℓ, hc, hli, h1, h2⟩ := exists_generic_data hinj hprime hcentral
  refine ⟨c, hc, fun S _ _ _ hS => ⟨isAzumaya_tensor_of_generic_data ?_ hli h1 h2 S hS,
    finrank_tensor_of_generic_data hli h1 S hS⟩⟩
  by_contra hn
  have h0 : Module.finrank (FractionRing Z) (FracTensor Z R) = 0 := Nat.eq_zero_of_not_pos hn
  have h := h1 1
  have hempty : IsEmpty (Fin (Module.finrank (FractionRing Z) (FracTensor Z R))) := by
    rw [h0]
    infer_instance
  rw [Finset.sum_of_isEmpty, Algebra.smul_def, mul_one] at h
  exact hc (hinj (by rw [h, map_zero]))

/-- **The rank over the centre is a square.** For a prime algebra `R` that is a finite module
over its centre `Z`, the dimension of `Frac(Z) ⊗[Z] R` over `Frac(Z)` is the square of a positive
natural number: over an algebraic closure of `Frac(Z)` the algebra becomes a matrix algebra. -/
theorem exists_finrank_fracTensor_eq_sq [Module.Finite Z R] [Nontrivial R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcentral : ∀ x : R, (∀ y, y * x = x * y) → x ∈ Set.range (algebraMap Z R)) :
    ∃ N : ℕ, 0 < N ∧ Module.finrank (FractionRing Z) (FracTensor Z R) = N ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_isAzumaya_tensor hinj hprime hcentral
  have hcK : IsUnit (algebraMap Z (AlgebraicClosure (FractionRing Z)) c) := by
    rw [isUnit_iff_ne_zero, IsScalarTower.algebraMap_apply Z (FractionRing Z)
      (AlgebraicClosure (FractionRing Z))]
    exact (map_ne_zero_iff _ (algebraMap (FractionRing Z) _).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective Z (FractionRing Z))).mpr hc)
  obtain ⟨hAz, hrank⟩ := h (AlgebraicClosure (FractionRing Z)) hcK
  have : Module.Finite (AlgebraicClosure (FractionRing Z))
      (AlgebraicClosure (FractionRing Z) ⊗[Z] R) := hAz.toFinite
  have := isSimpleRing_of_isAzumaya_field (AlgebraicClosure (FractionRing Z))
    (AlgebraicClosure (FractionRing Z) ⊗[Z] R)
  obtain ⟨N, hN, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed
    (AlgebraicClosure (FractionRing Z)) (AlgebraicClosure (FractionRing Z) ⊗[Z] R)
  refine ⟨N, Nat.pos_of_ne_zero hN.out, ?_⟩
  rw [← hrank, e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, sq]

/-- **Almost Azumaya.** A prime algebra `R` that is a finite module over its centre `Z` becomes an
Azumaya algebra after inverting one nonzero central element. -/
theorem exists_isAzumaya_localizationAway [Module.Finite Z R] [Nontrivial R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcentral : ∀ x : R, (∀ y, y * x = x * y) → x ∈ Set.range (algebraMap Z R)) :
    ∃ c : Z, c ≠ 0 ∧ IsAzumaya (Localization.Away c) (Localization.Away c ⊗[Z] R) := by
  obtain ⟨c, hc, h⟩ := exists_isAzumaya_tensor hinj hprime hcentral
  have : Nontrivial (Localization.Away c) :=
    (IsLocalization.injective (Localization.Away c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hc)).nontrivial
  exact ⟨c, hc, (h (Localization.Away c) (IsLocalization.Away.algebraMap_isUnit c)).1⟩

end Prime

section AtPrime

universe w

variable {Z R : Type*} [CommRing Z] [IsDomain Z] [Ring R] [Algebra Z R]

/-- **The Azumaya property spreads out.** Let `R` be a prime algebra that is a finite module over
a central domain `Z` acting faithfully, and let `p` be a prime ideal of `Z` such that the
localisation of `R` at `p` is an Azumaya algebra over the localisation of `Z` at `p`. Then there
is an element `c` of `Z` outside `p` such that the base change of `R` to any nonzero commutative
`Z`-algebra in which `c` is invertible is an Azumaya algebra. -/
theorem exists_isAzumaya_tensor_of_isAzumaya_atPrime [Module.Finite Z R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (p : Ideal Z) [p.IsPrime]
    (hAz : IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] R)) :
    ∃ c : Z, c ∉ p ∧ ∀ (S : Type w) [CommRing S] [Nontrivial S] [Algebra Z S],
      IsUnit (algebraMap Z S c) → IsAzumaya S (S ⊗[Z] R) := by
  classical
  have hS : Function.Injective (algebraMap Z (Localization.AtPrime p)) :=
    IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors
  have hΦ : Function.Injective (TensorProduct.mk Z (Localization.AtPrime p) R 1) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl _).mp hx
    rcases smul_eq_zero_of_prime hinj hprime hs with h0 | h0
    · exact absurd (h0 ▸ s.2 : (0 : Z) ∈ p.primeCompl) (fun h => h p.zero_mem)
    · exact h0
  have : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] R) :=
    Module.free_of_flat_of_isLocalRing
  let B₀ := Module.finBasis (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] R)
  obtain ⟨s, hs⟩ := IsLocalizedModule.exist_integer_multiples_of_finite p.primeCompl
    (TensorProduct.mk Z (Localization.AtPrime p) R 1) (fun j => B₀ j)
  choose b hb using hs
  have hunit : ∀ _ : Fin (Module.finrank (Localization.AtPrime p)
      (Localization.AtPrime p ⊗[Z] R)), IsUnit (algebraMap Z (Localization.AtPrime p) s) :=
    fun _ => IsLocalization.map_units _ s
  let B := B₀.isUnitSMul hunit
  have hB : ∀ i, B i = (1 : Localization.AtPrime p) ⊗ₜ[Z] b i := by
    intro i
    rw [Module.Basis.isUnitSMul_apply, algebraMap_smul]
    exact (hb i).symm
  obtain ⟨c, ℓ, hc, hli, h1, h2⟩ := exists_generic_data_of_isLocalization p.primeCompl
    (Localization.AtPrime p) hS hΦ b B hB
    (exists_finset_sum_mul_mul_eq_of_surjective _ _ hAz.bij.2)
  have : Nontrivial (Localization.AtPrime p ⊗[Z] R) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact one_ne_zero (α := Localization.AtPrime p)
      (hAz.toFaithfulSMul.eq_of_smul_eq_smul fun _ => Subsingleton.elim _ _)
  have hn : 0 < Module.finrank (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] R) :=
    Fin.pos_iff_nonempty.mpr B.index_nonempty
  exact ⟨c, hc, fun S _ _ _ hcS => isAzumaya_tensor_of_generic_data hn hli h1 h2 S hcS⟩

/-- A prime algebra `R` that is a finite module over its centre `Z` has a nonzero central element
`c` such that the localisation of `R` at every prime ideal of `Z` not containing `c` is an
Azumaya algebra over the localisation of `Z` at that prime ideal. -/
theorem exists_isAzumaya_localizationAtPrime [Module.Finite Z R] [Nontrivial R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcentral : ∀ x : R, (∀ y, y * x = x * y) → x ∈ Set.range (algebraMap Z R)) :
    ∃ c : Z, c ≠ 0 ∧ ∀ (p : Ideal Z) [p.IsPrime], c ∉ p →
      IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z] R) := by
  obtain ⟨c, hc, h⟩ := exists_isAzumaya_tensor hinj hprime hcentral
  exact ⟨c, hc, fun p _ hcp => (h (Localization.AtPrime p)
    (IsLocalization.map_units (Localization.AtPrime p) (⟨c, hcp⟩ : p.primeCompl))).1⟩

/-- The set of maximal ideals of `Z` at which the localisation of a prime algebra `R`, finite as
a module over the central domain `Z`, is an Azumaya algebra is open in the maximal spectrum. -/
theorem isOpen_setOf_isAzumaya_atPrime [Module.Finite Z R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    IsOpen {m : MaximalSpectrum Z | IsAzumaya (Localization.AtPrime m.asIdeal)
      (Localization.AtPrime m.asIdeal ⊗[Z] R)} := by
  rw [isOpen_iff_forall_mem_open]
  intro m hm
  obtain ⟨c, hc, h⟩ := exists_isAzumaya_tensor_of_isAzumaya_atPrime hinj hprime m.asIdeal hm
  exact ⟨{m' | c ∉ m'.asIdeal}, fun m' hm' => h (Localization.AtPrime m'.asIdeal)
    (IsLocalization.map_units _ (⟨c, hm'⟩ : m'.asIdeal.primeCompl)),
    (PrimeSpectrum.basicOpen c).isOpen.preimage MaximalSpectrum.toPrimeSpectrum_continuous, hc⟩

omit [Ring R] [Algebra Z R] in
/-- In the maximal spectrum of a Jacobson domain, the set of maximal ideals not containing a
given nonzero element is dense. -/
theorem dense_setOf_notMem_asIdeal_of_isJacobsonRing [IsJacobsonRing Z] {c : Z} (hc : c ≠ 0) :
    Dense {m : MaximalSpectrum Z | c ∉ m.asIdeal} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨m₀, hm₀⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨_, ⟨d, rfl⟩, hd, hdV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hm₀ hV
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd (Ideal.zero_mem _)
  have hcd : c * d ∉ (⊥ : Ideal Z).jacobson := by
    rw [IsJacobsonRing.out inferInstance (Ideal.isRadical_bot (R := Z)), Ideal.mem_bot]
    exact mul_ne_zero hc hd0
  rw [Ideal.jacobson, Ideal.mem_sInf] at hcd
  push Not at hcd
  obtain ⟨J, ⟨-, hJ⟩, hcdJ⟩ := hcd
  refine ⟨⟨J, hJ⟩, hdV ?_, ?_⟩
  · exact fun h => hcdJ (J.mul_mem_left c h)
  · exact fun h => hcdJ (J.mul_mem_right d h)

/-- The set of maximal ideals of the centre `Z` at which the localisation of a prime algebra `R`,
finite as a module over `Z`, is an Azumaya algebra is dense in the maximal spectrum when `Z` is
a Jacobson ring. -/
theorem dense_setOf_isAzumaya_atPrime [IsJacobsonRing Z] [Module.Finite Z R] [Nontrivial R]
    (hinj : Function.Injective (algebraMap Z R))
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcentral : ∀ x : R, (∀ y, y * x = x * y) → x ∈ Set.range (algebraMap Z R)) :
    Dense {m : MaximalSpectrum Z | IsAzumaya (Localization.AtPrime m.asIdeal)
      (Localization.AtPrime m.asIdeal ⊗[Z] R)} := by
  obtain ⟨c, hc, h⟩ := exists_isAzumaya_localizationAtPrime hinj hprime hcentral
  exact (dense_setOf_notMem_asIdeal_of_isJacobsonRing hc).mono fun m hm => h m.asIdeal hm

end AtPrime

section SubringCentre

universe w

variable {A : Type*} [Ring A]

/-- The centre of a nontrivial prime ring, as a subring, is an integral domain. -/
theorem isDomain_subringCenter_of_prime [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    IsDomain (Subring.center A) := by
  have : NoZeroDivisors (Subring.center A) := by
    refine ⟨fun {z w} h => ?_⟩
    have key : ∀ r : A, (z : A) * r * (w : A) = 0 := by
      intro r
      have hz : r * (z : A) = (z : A) * r := Subring.mem_center_iff.mp z.2 r
      rw [← hz, mul_assoc, ← Subring.coe_mul, h, Subring.coe_zero, mul_zero]
    rcases hprime _ _ key with h0 | h0
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext h0)
  exact NoZeroDivisors.to_isDomain _

/-- **The Azumaya locus is open.** For a prime ring `A` that is a finite module over its centre
`Z`, the set of maximal ideals of `Z` at which the localisation of `A` is an Azumaya algebra is
open in the maximal spectrum of `Z`. -/
theorem isOpen_setOf_isAzumaya_atPrime_center [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subring.center A) A] :
    IsOpen {m : MaximalSpectrum (Subring.center A) | IsAzumaya (Localization.AtPrime m.asIdeal)
      (Localization.AtPrime m.asIdeal ⊗[Subring.center A] A)} :=
  have := isDomain_subringCenter_of_prime hprime
  isOpen_setOf_isAzumaya_atPrime Subtype.val_injective hprime

/-- **The Azumaya locus is dense.** For a prime ring `A` that is a finite module over its centre
`Z`, a Jacobson ring, the set of maximal ideals of `Z` at which the localisation of `A` is an
Azumaya algebra is dense in the maximal spectrum of `Z`. -/
theorem dense_setOf_isAzumaya_atPrime_center [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subring.center A) A] [IsJacobsonRing (Subring.center A)] :
    Dense {m : MaximalSpectrum (Subring.center A) | IsAzumaya (Localization.AtPrime m.asIdeal)
      (Localization.AtPrime m.asIdeal ⊗[Subring.center A] A)} :=
  have := isDomain_subringCenter_of_prime hprime
  dense_setOf_isAzumaya_atPrime Subtype.val_injective hprime
    fun x hx => ⟨⟨x, Subring.mem_center_iff.mpr hx⟩, rfl⟩

/-- **Generic Azumaya property of a prime ring.** A prime ring `A` that is a finite module over
its centre `Z` has a nonzero central element `c` such that the base change of `A` to any nonzero
commutative `Z`-algebra in which `c` is invertible is an Azumaya algebra, of rank the dimension
of `Frac(Z) ⊗[Z] A` over `Frac(Z)`. -/
theorem exists_isAzumaya_tensor_subringCenter [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subring.center A) A] :
    ∃ c : Subring.center A, c ≠ 0 ∧
      ∀ (S : Type w) [CommRing S] [Nontrivial S] [Algebra (Subring.center A) S],
        IsUnit (algebraMap (Subring.center A) S c) → IsAzumaya S (S ⊗[Subring.center A] A) ∧
          Module.finrank S (S ⊗[Subring.center A] A) =
            Module.finrank (FractionRing (Subring.center A))
              (FractionRing (Subring.center A) ⊗[Subring.center A] A) :=
  have := isDomain_subringCenter_of_prime hprime
  exists_isAzumaya_tensor Subtype.val_injective hprime
    fun x hx => ⟨⟨x, Subring.mem_center_iff.mpr hx⟩, rfl⟩

/-- **Almost Azumaya.** A prime ring `A` that is a finite module over its centre `Z` becomes an
Azumaya algebra over the localised centre after inverting one nonzero central element. -/
theorem exists_isAzumaya_localizationAway_subringCenter [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subring.center A) A] :
    ∃ c : Subring.center A, c ≠ 0 ∧
      IsAzumaya (Localization.Away c) (Localization.Away c ⊗[Subring.center A] A) :=
  have := isDomain_subringCenter_of_prime hprime
  exists_isAzumaya_localizationAway Subtype.val_injective hprime
    fun x hx => ⟨⟨x, Subring.mem_center_iff.mpr hx⟩, rfl⟩

/-- **The rank over the centre is a square.** The rank over its centre of a prime ring that is a
finite module over its centre is the square of a positive natural number. -/
theorem exists_rankOverCenter_eq_sq [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subring.center A) A] :
    ∃ N : ℕ, 0 < N ∧ Ring.rankOverCenterB A = ((N ^ 2 : ℕ) : Cardinal) := by
  have := isDomain_subringCenter_of_prime hprime
  obtain ⟨N, hN, h⟩ := exists_finrank_fracTensor_eq_sq (Z := Subring.center A) (R := A)
    Subtype.val_injective hprime fun x hx => ⟨⟨x, Subring.mem_center_iff.mpr hx⟩, rfl⟩
  refine ⟨N, hN, ?_⟩
  rw [Ring.rankOverCenterB, ← Module.finrank_eq_rank, h]

end SubringCentre

end Unicity

/-!
## Consequences for irreducible matrix representations

The characters of a commutative algebra of finite type over an algebraically closed field are the
points of its maximal spectrum, and the characters not vanishing at a nonzero element form a
dense open set. For a prime algebra of finite type that is finite over its centre, the results on
modules give the surjectivity of the central character map, the bound on the dimensions, and the
uniqueness of the class of irreducible representations over the dense open set.

### Main results

* `Unicity.injective_kerMaximal`, `Unicity.surjective_kerMaximal`
* `Unicity.isOpen_setOf_notMem_asIdeal`, `Unicity.dense_setOf_notMem_asIdeal`
* `Unicity.exists_irrep_unicity`
-/

namespace Unicity

section Characters

variable (k : Type*) (Z : Type*) [Field k] [CommRing Z] [Algebra k Z]

/-- Two characters of a commutative algebra with the same kernel are equal: the map from
characters to the maximal spectrum is injective. -/
theorem injective_kerMaximal : Function.Injective (AlgHom.kerMaximal k Z) := fun _ _ h =>
  algHom_eq_of_ker_eq (congrArg MaximalSpectrum.asIdeal h)

/-- Over an algebraically closed field every maximal ideal of a commutative algebra of finite
type is the kernel of a character: the map from characters to the maximal spectrum is
surjective. -/
theorem surjective_kerMaximal [IsAlgClosed k] [Algebra.FiniteType k Z] :
    Function.Surjective (AlgHom.kerMaximal k Z) := fun m => by
  have := m.isMaximal
  obtain ⟨f, hf⟩ := exists_algHom_ker_eq (k := k) m.asIdeal
  exact ⟨f, MaximalSpectrum.ext hf⟩

/-- The set of maximal ideals not containing a given element is open in the maximal spectrum. -/
theorem isOpen_setOf_notMem_asIdeal (c : Z) :
    IsOpen {m : MaximalSpectrum Z | c ∉ m.asIdeal} :=
  (PrimeSpectrum.basicOpen c).isOpen.preimage MaximalSpectrum.toPrimeSpectrum_continuous

/-- In the maximal spectrum of a commutative domain of finite type over an algebraically closed
field, the set of maximal ideals not containing a given nonzero element is dense. -/
theorem dense_setOf_notMem_asIdeal [IsAlgClosed k] [Algebra.FiniteType k Z] [IsDomain Z] {c : Z}
    (hc : c ≠ 0) : Dense {m : MaximalSpectrum Z | c ∉ m.asIdeal} := by
  have h := dense_setOf_apply_ne_zero (AlgHom.kerMaximal k Z) (fun _ => rfl) hc
  have h' := @DenseRange.dense_image _ _
    (TopologicalSpace.induced (AlgHom.kerMaximal k Z) inferInstance) _ _ (AlgHom.kerMaximal k Z)
    (surjective_kerMaximal k Z).denseRange continuous_induced_dom h
  refine h'.mono ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hf

end Characters

section Representations

universe u v w

/-- **Irreducible representations of a prime algebra that is finite over its centre.** Let `A` be
a prime algebra of finite type over an algebraically closed field `k` that is a finite module
over its centre.
There are a positive natural number `N` and a nonzero central element `c` such that the rank of
`A` over its centre is `N ^ 2`, every character of the centre is the central character of an
irreducible representation, no irreducible representation has dimension more than `N`, two
irreducible representations with the same central character `τ`, `τ c ≠ 0`, are equivalent and
of dimension `N`, and every module on which the centre acts through a character `τ` with
`τ c ≠ 0` is semisimple. -/
theorem exists_irrep_unicity (k : Type u) (A : Type v) [Field k] [IsAlgClosed k] [Ring A]
    [Algebra k A] [Algebra.FiniteType k A] [Nontrivial A]
    (hp : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subalgebra.center k A) A] :
    ∃ (N : ℕ) (c : Subalgebra.center k A), 0 < N ∧ c ≠ 0 ∧
      Ring.rankOverCenterB A = ((N ^ 2 : ℕ) : Cardinal) ∧
      Function.Surjective (MatrixRep.Irrep.centralCharacter (k := k) (R := A)) ∧
      (∀ x : MatrixRep.Irrep k A, x.dim ≤ N) ∧
      (∀ x₁ x₂ : MatrixRep.Irrep k A, x₁.centralCharacter = x₂.centralCharacter →
        x₁.centralCharacter c ≠ 0 → x₁ = x₂ ∧ x₁.dim = N) ∧
      (∀ (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
        (τ : Subalgebra.center k A →ₐ[k] k),
        (∀ (z : Subalgebra.center k A) (m : M), (z : A) • m = τ z • m) →
        τ c ≠ 0 → IsSemisimpleModule A M) := by
  classical
  obtain ⟨r, x, hx⟩ := Module.Finite.exists_fin (R := Subalgebra.center k A) (M := A)
  have hs : Submodule.span (Subalgebra.center k A)
      ((Finset.univ.image x : Finset A) : Set A) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hx
  have : IsDomain (Subalgebra.center k A) := center_isDomain_of_prime hp
  obtain ⟨c, N, hc, hNpos, hN, hfib⟩ := exists_generic_fibres (k := k) hp _ hs
  refine ⟨N, c, hNpos, hc, ?_, MatrixRep.Irrep.centralCharacter_surjective x hx, fun x =>
    MatrixRep.Irrep.dim_of_centralCharacter_eq x.centralCharacter (fun d => d ≤ N)
      (fun M _ _ _ _ _ _ _ => by
        have h := finrank_sq_le_of_span_eq_top (k := k) (M := M) hp _ hs
        rw [← hN] at h
        exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h) x rfl,
    fun x₁ x₂ h12 hτ => ?_, fun M _ _ _ _ τ hchar hτ => ?_⟩
  · rw [rankOverCenter_eq_finrank_fractionRing k, hN]
  · obtain ⟨hsimple, hfinrank⟩ := hfib _ hτ
    have : Module.Finite k (A ⧸ fibreIdeal x₁.centralCharacter) :=
      Module.finite_of_finrank_pos (by rw [hfinrank]; positivity)
    exact ⟨MatrixRep.Irrep.eq_of_centralCharacter_eq x₁.centralCharacter
      (fun M M' _ _ _ _ _ _ _ _ _ _ _ _ hchar hchar' =>
        nonempty_linearEquiv_of_simple_fibre _ hchar hchar') x₁ x₂ rfl h12.symm,
      MatrixRep.Irrep.dim_of_centralCharacter_eq x₁.centralCharacter (fun d => d = N)
        (fun M _ _ _ _ _ _ hchar => finrank_eq_of_simple_fibre _ hfinrank hchar) x₁ rfl⟩
  · obtain ⟨hsimple, hfinrank⟩ := hfib _ hτ
    have : Module.Finite k (A ⧸ fibreIdeal τ) :=
      Module.finite_of_finrank_pos (by rw [hfinrank]; positivity)
    exact isSemisimpleModule_of_simple_fibre τ hchar

end Representations

end Unicity
