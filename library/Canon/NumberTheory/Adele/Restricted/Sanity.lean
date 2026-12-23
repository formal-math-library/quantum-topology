import Canon.NumberTheory.Adele.Restricted
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Topology.MetricSpace.Ultra.Basic

noncomputable section

open AbsoluteValue Filter
open scoped RestrictedProduct

namespace PartialRestrictedProduct

/-- With no subset specified anywhere, every tuple `ℕ → ℤ` lies in the restricted product: no
condition is placed at unspecified indices.
Catalogue: nt-con-restricted-product-2. -/
theorem exists_eq_of_forall_none (f : ℕ → ℤ) :
    ∃ x : PartialRestrictedProduct (fun _ : ℕ => ℤ) (fun _ => none), ∀ n, x n = f n :=
  ⟨⟨f, Eventually.of_forall fun _ => Set.mem_univ _⟩, fun _ => rfl⟩

/-- With `B_n = {0}` for all `n`, the tuple `(1, 0, 0, …)` lies in the restricted product: finitely
many components may leave `B_n`.
Catalogue: nt-con-restricted-product-2. -/
theorem exists_apply_zero_eq_one :
    ∃ x : PartialRestrictedProduct (fun _ : ℕ => ℤ) (fun _ => some {0}), x 0 = 1 := by
  refine ⟨⟨Pi.single 0 1, ?_⟩, ?_⟩
  · rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton 0).subset fun n hn => ?_
    by_contra h
    exact hn (by
      simp only [Option.getD_some, ne_eq, show n ≠ 0 from h, not_false_eq_true,
        Pi.single_eq_of_ne, Set.mem_singleton_iff])
  · show (Pi.single 0 1 : ℕ → ℤ) 0 = 1
    exact Pi.single_eq_same _ _

/-- With `B_n = {0}` for all `n`, the constant tuple `1` does not lie in the restricted product.
Catalogue: nt-con-restricted-product-2. -/
theorem not_exists_forall_eq_one :
    ¬ ∃ x : PartialRestrictedProduct (fun _ : ℕ => ℤ) (fun _ => some {0}), ∀ n, x n = 1 := by
  rintro ⟨x, hx⟩
  refine Set.infinite_univ (α := ℕ) ((Filter.eventually_cofinite.mp x.2).subset fun n _ hn => ?_)
  have h0 : x.1 n = 0 := by simpa only [Option.getD_some, Set.mem_singleton_iff] using hn
  have h1 : x.1 n = 1 := hx n
  rw [h0] at h1
  exact absurd h1 zero_ne_one

end PartialRestrictedProduct

namespace GlobalField

/-- The place of `ℚ` of the `p`-adic absolute value `Rat.AbsoluteValue.padic p`. -/
def padicPlace (p : ℕ) [Fact p.Prime] : Place ℚ :=
  Place.mk (Rat.AbsoluteValue.padic p) ⟨p, by exact_mod_cast (Fact.out : p.Prime).ne_zero, by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    exact inv_ne_one.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)⟩

/-- The chosen representative of `padicPlace p` is equivalent to the `p`-adic absolute value. -/
theorem out_padicPlace_isEquiv (p : ℕ) [Fact p.Prime] :
    (Quotient.out (s := placeSetoid ℚ) (padicPlace p)).1.IsEquiv (Rat.AbsoluteValue.padic p) :=
  Quotient.mk_out (s := placeSetoid ℚ) _

/-- `padicPlace p` is nonarchimedean. -/
theorem padicPlace_isNonarchimedean (p : ℕ) [Fact p.Prime] : (padicPlace p).IsNonarchimedean := by
  have h := out_padicPlace_isEquiv p
  intro x y
  have hna : Rat.AbsoluteValue.padic p (x + y) ≤
      max (Rat.AbsoluteValue.padic p x) (Rat.AbsoluteValue.padic p y) := by
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  rcases le_total (Rat.AbsoluteValue.padic p x) (Rat.AbsoluteValue.padic p y) with hxy | hxy
  · rw [max_eq_right hxy] at hna
    exact (h.le_iff_le.2 hna).trans le_sup_right
  · rw [max_eq_left hxy] at hna
    exact (h.le_iff_le.2 hna).trans le_sup_left

/-- Distinct primes give distinct places of `ℚ`. -/
theorem padicPlace_injective {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : padicPlace p = padicPlace q) : p = q := by
  have he : (Rat.AbsoluteValue.padic p).IsEquiv (Rat.AbsoluteValue.padic q) := Quotient.exact h
  by_contra hpq
  have h1 : Rat.AbsoluteValue.padic p (p : ℚ) < 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime
  have h2 : Rat.AbsoluteValue.padic q (p : ℚ) = 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_of_prime_of_ne (Ne.symm hpq)]
    simp only [Rat.cast_one]
  exact absurd (he.lt_one_iff.mp h1) (by rw [h2]; exact lt_irrefl 1)

/-- The element `1/p` of the completion at `padicPlace p`. -/
def invPrime (p : ℕ) [Fact p.Prime] : (padicPlace p).Completion :=
  UniformSpace.Completion.coe' (WithAbs.toAbs _ ((p : ℚ)⁻¹))

/-- `1/p` is not in `O_v` at the place `v = padicPlace p`. -/
theorem inv_not_mem_completionIntegers (p : ℕ) [Fact p.Prime] :
    invPrime p ∉ (padicPlace p).completionIntegers := by
  unfold Place.completionIntegers
  rw [dif_pos (padicPlace_isNonarchimedean p)]
  intro hmem
  change ‖_‖ ≤ 1 at hmem
  have hn : ‖invPrime p‖ =
      (Quotient.out (s := placeSetoid ℚ) (padicPlace p)).1 ((p : ℚ)⁻¹) :=
    (UniformSpace.Completion.norm_coe (WithAbs.toAbs
      (Quotient.out (s := placeSetoid ℚ) (padicPlace p)).1 ((p : ℚ)⁻¹))).trans
      (WithAbs.norm_toAbs_eq _ _)
  have h := (out_padicPlace_isEquiv p).le_one_iff.mp (hn.symm.le.trans hmem)
  rw [map_inv₀, Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime] at h
  have h' : (p : ℝ) ≤ 1 := by
    simpa only [Nat.cast_le_one, Rat.cast_inv, Rat.cast_natCast, inv_inv] using h
  exact absurd h' (not_le.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- The places `padicPlace p`, `p` prime, form an infinite set. -/
theorem infinite_range_padicPlace :
    (Set.range fun p : {p : ℕ // p.Prime} => haveI := Fact.mk p.2; padicPlace p.1).Infinite := by
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  refine Set.infinite_range_of_injective ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
  have := Fact.mk hp
  have := Fact.mk hq
  exact Subtype.ext (padicPlace_injective (p := p) (q := q) hpq)

/-- `O_v` is open in `K_v` at every place `v` of every field `K`. -/
theorem isOpen_completionIntegers {K : Type*} [Field K] (v : Place K) :
    IsOpen (v.completionIntegers : Set v.Completion) := by
  unfold Place.completionIntegers
  split_ifs with h
  · have hna : ∀ a b : v.Completion, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
      refine UniformSpace.Completion.induction_on₂ (p := fun a b => ‖a + b‖ ≤ max ‖a‖ ‖b‖) a b
        (isClosed_le (by fun_prop) (by fun_prop)) fun x y => ?_
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact h x.ofAbs y.ofAbs
    have : IsUltrametricDist v.Completion :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hna
    have hball : ({x | ‖x‖ ≤ 1} : Set v.Completion) = Metric.closedBall 0 1 := by
      ext; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    change IsOpen {x : v.Completion | ‖x‖ ≤ 1}
    rw [hball]
    exact IsUltrametricDist.isOpen_closedBall (0 : v.Completion) one_ne_zero
  · exact isOpen_univ

namespace AdeleRing

/-- Not every family `(x_v) ∈ ∏_v ℚ_v` is an adèle of `ℚ`: `𝔸_ℚ` is a proper restricted product
(the family equal to a non-integral element at every nonarchimedean place is not an adèle).
Catalogue: nt-def-adele-ring. -/
theorem not_forall_exists_eq :
    ¬ ∀ f : (∀ v : Place ℚ, v.Completion), ∃ x : AdeleRing ℚ, ∀ v, x v = f v := by
  classical
  intro H
  obtain ⟨x, hx⟩ := H fun v =>
    if h : ∃ a : v.Completion, a ∉ v.completionIntegers then h.choose else 0
  refine infinite_range_padicPlace ((Filter.eventually_cofinite.mp x.2).subset ?_)
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  have := Fact.mk hp
  have h : ∃ a : (padicPlace p).Completion, a ∉ (padicPlace p).completionIntegers :=
    ⟨_, inv_not_mem_completionIntegers p⟩
  show x (padicPlace p) ∉ (padicPlace p).completionIntegers
  simp only [hx, dif_pos h]
  exact h.choose_spec

/-- Some adèle of `ℚ` has a component outside `O_v`: `𝔸_ℚ` is not `∏_v O_v`.
Catalogue: nt-def-adele-ring. -/
theorem exists_apply_not_mem :
    ∃ (x : AdeleRing ℚ) (v : Place ℚ), x v ∉ v.completionIntegers := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨RestrictedProduct.single (fun v : Place ℚ => v.completionIntegers) (padicPlace 2)
    (invPrime 2), padicPlace 2, ?_⟩
  rw [RestrictedProduct.single_eq_same]
  exact inv_not_mem_completionIntegers 2

/-- `∏_v O_v` with its product topology is an open subspace of `𝔸_K`, embedded by the inclusion:
the two conditions defining the adelic topology.
Catalogue: nt-def-adele-ring. -/
theorem exists_isOpenEmbedding (K : Type*) [Field K] :
    ∃ e : (∀ v : Place K, v.completionIntegers) → AdeleRing K,
      Topology.IsOpenEmbedding e ∧ ∀ a v, e a v = a v :=
  ⟨RestrictedProduct.structureMap _ _ _,
    RestrictedProduct.isOpenEmbedding_structureMap isOpen_completionIntegers, fun _ _ => rfl⟩

/-- `𝔸_K` is a topological ring for every field `K`, in particular a topological group under
addition (the first condition defining the adelic topology), since every `O_v` is open in `K_v`.
Catalogue: nt-def-adele-ring. -/
theorem isTopologicalRing (K : Type*) [Field K] : IsTopologicalRing (AdeleRing K) :=
  haveI : Fact (∀ v : Place K, IsOpen (v.completionIntegers : Set v.Completion)) :=
    ⟨isOpen_completionIntegers⟩
  inferInstance

/-- Degenerate case: a finite field has no places (a nonzero `x` satisfies `x ^ (|K| - 1) = 1`, so
every absolute value is trivial), hence its adèle ring is the empty restricted product, the zero
ring.
Catalogue: nt-def-adele-ring. -/
theorem subsingleton_of_finite (K : Type*) [Field K] [Finite K] : Subsingleton (AdeleRing K) := by
  have : IsEmpty (Place K) := by
    refine ⟨fun w => ?_⟩
    induction w using Quotient.inductionOn with
    | h v =>
      obtain ⟨v, x, hx0, hx1⟩ := v
      have := Fintype.ofFinite K
      have hpow : x ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx0
      have h := congrArg v hpow
      rw [map_pow, map_one] at h
      have hpos : Fintype.card K - 1 ≠ 0 := by
        have := Fintype.one_lt_card (α := K)
        omega
      exact hx1 ((pow_eq_one_iff_of_nonneg (v.nonneg x) hpos).mp h)
  exact ⟨fun a b => Subtype.ext (funext fun v => isEmptyElim v)⟩

end AdeleRing

namespace AdeleRingAwayFrom

/-- `𝔸_K ≅ (∏_{v ∈ S} K_v) × 𝔸^S` as rings, by `x ↦ ((x_v)_{v ∈ S}, (x_v)_{v ∉ S})`.
Catalogue: nt-con-prime-to-s-adeles. -/
theorem nonempty_ringEquiv_prod (K : Type*) [Field K] (S : Finset (Place K)) :
    Nonempty (AdeleRing K ≃+* (∀ v : S, (v : Place K).Completion) × AdeleRingAwayFrom K S) := by
  classical
  exact ⟨{
    toFun := fun x => (fun v => x.1 v,
      ⟨fun v => x.1 v, Subtype.val_injective.tendsto_cofinite.eventually x.2⟩)
    invFun := fun y => ⟨fun w => if h : w ∈ S then y.1 ⟨w, h⟩ else y.2.1 ⟨w, h⟩, by
      rw [Filter.eventually_cofinite]
      refine (S.finite_toSet.union ((Filter.eventually_cofinite.mp y.2.2).image Subtype.val)).subset
        fun w hw => ?_
      by_cases h : w ∈ S
      · exact Or.inl h
      · refine Or.inr ⟨⟨w, h⟩, ?_, rfl⟩
        simpa only [SetLike.mem_coe, Set.mem_ofPred_eq, h, ↓reduceDIte] using hw⟩
    left_inv := fun x => by
      ext w
      show (if _h : w ∈ S then x.1 w else x.1 w) = x.1 w
      split_ifs <;> rfl
    right_inv := fun y => by
      refine Prod.ext (funext fun v => dif_pos v.2) ?_
      ext v
      show (if h : (v : Place K) ∈ S then y.1 ⟨v, h⟩ else y.2.1 ⟨v, h⟩) = y.2.1 v
      exact dif_neg v.2
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }⟩

/-- Degenerate case `S = ∅`: `𝔸^∅ ≅ 𝔸_K`.
Catalogue: nt-con-prime-to-s-adeles. -/
theorem nonempty_ringEquiv_empty (K : Type*) [Field K] :
    Nonempty (AdeleRingAwayFrom K ∅ ≃+* AdeleRing K) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_prod K ∅
  exact ⟨(RingEquiv.zeroRingProd _ _).trans e.symm⟩

/-- For every finite set `S` of places of `ℚ`, `𝔸^S_ℚ` is a nonzero ring (places outside `S`
remain).
Catalogue: nt-con-prime-to-s-adeles. -/
theorem nontrivial_rat (S : Finset (Place ℚ)) : Nontrivial (AdeleRingAwayFrom ℚ S) := by
  obtain ⟨w, -, hw⟩ := (infinite_range_padicPlace.sdiff S.finite_toSet).nonempty
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' := congrArg (fun x : AdeleRingAwayFrom ℚ S => x ⟨w, hw⟩) h
  simp only [RestrictedProduct.zero_apply, RestrictedProduct.one_apply, zero_ne_one] at h'

end AdeleRingAwayFrom

end GlobalField
