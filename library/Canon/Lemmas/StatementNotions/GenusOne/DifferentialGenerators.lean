/-
Generators of an algebra from the differentials of functions.
-/
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Ideal.Maps

/-!
# Generators from their differentials

Let `O` be an algebra of functions in a commutative algebra `U`, with a point `ε`, and let `z r` be
elements of `U` with distinct weights.  If for each of these weights there is a polynomial of this
weight in the `z r` that is a fraction of functions whose numerator vanishes at the point and has a
differential that does not, then each `z r` is such a fraction.

## Main results

* `StatementNotions.GenusOne.exists_eq_mul_of_derivations`: the numerators of the `z r`.
-/

namespace StatementNotions.GenusOne

variable {k O U R I : Type*} [Field k] [CommRing O] [Algebra k O] [CommRing U] [Algebra k U]

/-- The elements of `U` with a numerator in an ideal and a denominator in `T`. -/
def fractionsOf (j : O →ₐ[k] U) (T : Submonoid O) (K : Ideal O) : Submodule k U where
  carrier := {u | ∃ t ∈ T, ∃ f ∈ K, j f = j t * u}
  zero_mem' := ⟨1, T.one_mem, 0, K.zero_mem, by simp⟩
  add_mem' := by
    rintro u v ⟨t, ht, f, hf, h⟩ ⟨s, hs, g, hg, h'⟩
    refine ⟨t * s, T.mul_mem ht hs, s * f + t * g, K.add_mem (K.mul_mem_left _ hf)
      (K.mul_mem_left _ hg), ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, h, h']
    ring
  smul_mem' := by
    rintro c u ⟨t, ht, f, hf, h⟩
    exact ⟨t, ht, c • f, K.smul_of_tower_mem c hf, by rw [map_smul, h, mul_smul_comm]⟩

variable {j : O →ₐ[k] U} {T : Submonoid O}

/-- A larger ideal of numerators gives more fractions. -/
theorem fractionsOf_mono {K K' : Ideal O} (h : K ≤ K') :
    fractionsOf j T K ≤ fractionsOf j T K' := by
  rintro u ⟨t, ht, f, hf, h'⟩
  exact ⟨t, ht, f, h hf, h'⟩

/-- The product of two fractions. -/
theorem mul_mem_fractionsOf {K K' : Ideal O} {u v : U} (hu : u ∈ fractionsOf j T K)
    (hv : v ∈ fractionsOf j T K') : u * v ∈ fractionsOf j T (K * K') := by
  obtain ⟨t, ht, f, hf, h⟩ := hu
  obtain ⟨s, hs, g, hg, h'⟩ := hv
  refine ⟨t * s, T.mul_mem ht hs, f * g, Ideal.mul_mem_mul hf hg, ?_⟩
  rw [map_mul, map_mul, h, h']
  ring

/-- A product of powers of fractions. -/
theorem prod_pow_mem_fractionsOf {z : R → U} (n : R →₀ ℕ)
    (h : ∀ s ∈ n.support, z s ∈ fractionsOf j T ⊤) :
    (n.prod fun s m => z s ^ m) ∈ fractionsOf j T ⊤ := by
  let S : Submonoid U :=
    { carrier := fractionsOf j T ⊤
      mul_mem' := fun hu hv ↦ fractionsOf_mono le_top (mul_mem_fractionsOf hu hv)
      one_mem' := ⟨1, T.one_mem, 1, trivial, by simp⟩ }
  exact S.prod_mem fun s hs ↦ S.pow_mem (h s hs) _

/-- A monomial of a given weight in elements whose weights are distinct is one of them or has at
least two factors, which are of smaller degree. -/
theorem prod_mem_fractionsOf {J : Ideal O} {β : R → I →₀ ℕ} (hβ : Function.Injective β)
    (hβ0 : ∀ r, β r ≠ 0) {z : R → U} {r : R}
    (ih : ∀ s, (β s).degree < (β r).degree → z s ∈ fractionsOf j T J) {n : R →₀ ℕ}
    (hn : (n.sum fun s m => m • β s) = β r) :
    (n.prod fun s m => z s ^ m) = z r ∨
      (n.prod fun s m => z s ^ m) ∈ fractionsOf j T (J * J) := by
  have hdeg (m : R →₀ ℕ) : (m.sum fun s m => m • β s).degree =
      m.sum fun s m => m * (β s).degree := by
    rw [map_finsuppSum]
    simp
  have hpos (s : R) : 0 < (β s).degree :=
    Nat.pos_of_ne_zero fun h ↦ hβ0 s ((Finsupp.degree_eq_zero_iff _).1 h)
  have hsum (s : R) (m : R →₀ ℕ) : ((Finsupp.single s 1 + m).sum fun s m => m * (β s).degree) =
      (β s).degree + m.sum fun s m => m * (β s).degree := by
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    simp
  have hprod (s : R) (m : R →₀ ℕ) : ((Finsupp.single s 1 + m).prod fun s m => z s ^ m) =
      z s * m.prod fun s m => z s ^ m := by
    rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
    simp
  have hle (m : R →₀ ℕ) (s : R) (hs : s ∈ m.support) :
      (β s).degree ≤ m.sum fun s m => m * (β s).degree :=
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hs))).trans
      (Finset.single_le_sum (f := fun s ↦ m s * (β s).degree) (fun _ _ ↦ Nat.zero_le _) hs)
  have hsplit (m : R →₀ ℕ) (hm : m ≠ 0) : ∃ s m', m = Finsupp.single s 1 + m' := by
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 hm
    refine ⟨s, m - Finsupp.single s 1, (add_tsub_cancel_of_le ?_).symm⟩
    exact Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hs))
  have hn' := congr(Finsupp.degree $hn)
  rw [hdeg] at hn'
  obtain ⟨s, n, rfl⟩ := hsplit n (by rintro rfl; exact (hpos r).ne (by simpa using hn'))
  rcases eq_or_ne n 0 with rfl | hne
  · left
    have h : s = r := hβ (by simpa using hn)
    simp [h]
  · right
    obtain ⟨s', n, rfl⟩ := hsplit n hne
    rw [hsum, hsum] at hn'
    have hs := hpos s
    have hs' := hpos s'
    rw [hprod, hprod]
    have h1 := prod_pow_mem_fractionsOf (j := j) (T := T) (z := z) n fun q hq ↦
      fractionsOf_mono le_top (ih q (by have := hle n q hq; omega))
    refine mul_mem_fractionsOf (ih s (by omega)) ?_
    exact fractionsOf_mono Ideal.mul_le_left (mul_mem_fractionsOf (ih s' (by omega)) h1)

/-- **Generators from their differentials.** -/
theorem exists_eq_mul_of_derivations (hj : Function.Injective j) (ε : O →ₐ[k] k)
    {J : Ideal O} (hJ : J ≤ RingHom.ker ε) (hT : ∀ t ∈ T, ε t ≠ 0)
    {β : R → I →₀ ℕ} (hβ : Function.Injective β) (hβ0 : ∀ r, β r ≠ 0) {z : R → U}
    (h : ∀ r, ∃ t ∈ T, ∃ f ∈ J, ∃ a ∈ Submodule.span k {u | ∃ n : R →₀ ℕ,
      (n.sum fun s m => m • β s) = β r ∧ (n.prod fun s m => z s ^ m) = u}, j f = j t * a ∧
        ∃ D : O →ₗ[k] k, (∀ a b, D (a * b) = ε a * D b + ε b * D a) ∧ D f ≠ 0) (r : R) :
    ∃ t ∈ T, ∃ f ∈ J, j f = j t * z r := by
  change z r ∈ fractionsOf j T J
  induction hd : (β r).degree using Nat.strong_induction_on generalizing r with
  | _ d ih =>
    obtain ⟨t, ht, f, hf, a, ha, hfa, D, hD, hDf⟩ := h r
    have h1 : Submodule.span k {u | ∃ n : R →₀ ℕ, (n.sum fun s m => m • β s) = β r ∧
        (n.prod fun s m => z s ^ m) = u} ≤ Submodule.span k {z r} ⊔ fractionsOf j T (J * J) := by
      rw [Submodule.span_le]
      rintro u ⟨n, hn, rfl⟩
      rcases prod_mem_fractionsOf hβ hβ0 (fun s hs ↦ ih _ (hd ▸ hs) s rfl) hn with h2 | h2
      · rw [h2]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right h2
    obtain ⟨b, hb, a', ha', rfl⟩ := Submodule.mem_sup.1 (h1 ha)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, zero_add] at hfa
      obtain ⟨s, hs, g, hg, hga⟩ := ha'
      have h2 : f * s = t * g := hj (by rw [map_mul, map_mul, hfa, hga]; ring)
      have h3 : D (f * s) = 0 := by
        rw [h2]
        refine Submodule.mul_induction_on ((J * J).mul_mem_left t hg) (fun x hx y hy ↦ ?_)
          (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
        rw [hD, RingHom.mem_ker.1 (hJ hx), RingHom.mem_ker.1 (hJ hy), zero_mul, zero_mul, add_zero]
      rw [hD, RingHom.mem_ker.1 (hJ hf), zero_mul, zero_add] at h3
      exact absurd h3 (mul_ne_zero (hT s hs) hDf)
    · have h2 : c • z r ∈ fractionsOf j T J := by
        have h3 := Submodule.sub_mem _ (⟨t, ht, f, hf, hfa⟩ : c • z r + a' ∈ fractionsOf j T J)
          (fractionsOf_mono Ideal.mul_le_right ha')
        rwa [add_sub_cancel_right] at h3
      exact (Submodule.smul_mem_iff _ hc).1 h2

end StatementNotions.GenusOne
