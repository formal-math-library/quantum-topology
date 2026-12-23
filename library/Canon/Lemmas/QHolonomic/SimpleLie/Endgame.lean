/-
The last steps of the proof that the quantum invariants of a knot, as a function of the highest
weight, are `q`-holonomic: from the growth of a state sum to the statement.
-/
import Canon.QHolonomic.Holonomic
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QHolonomic.Glue
import Canon.Lemmas.QHolonomic.RatFuncScalars
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.LinkValueIntegral

/-!
# From the growth of a state sum to the `q`-holonomicity of the quantum invariants of a knot

Let `C` be the Cartan datum of a simple Lie algebra and `L` a framed knot in the 3-sphere.  This
file reduces the statement that the quantum invariants of `L`, as a function of the coordinates
of the highest weight in the fundamental weights, form a `q`-holonomic function to one statement
about the growth of the spaces of shifts of a function on the weight lattice.

## Main results

* `QuantumInvariant.exists_word_forall_isLinkValue_eq_wordTrace`: a framed knot is the closure of
  one braid word, with its blackboard framing, and on this word every value of the quantum
  invariant of the knot, for every highest weight, is the framed state sum of every irreducible
  module of that highest weight.
* `QuantumInvariant.IsLinkValue.exists_eval₂_eq`: over `ℚ(X)` every value of the quantum invariant
  of a link is the value at `X` of a Laurent polynomial with integer coefficients.
* `QHolonomic.isQHolonomic_of_hasGrowth_ratFunc`: a function on the lattice with values in
  `ℚ(X)` whose spaces of shifts, measured with `X`, grow like those of a `q`-holonomic function
  restricts to a `q`-holonomic function over the `q`-Weyl algebra with coefficients in
  `ℤ[q, q⁻¹]`, when `q` acts on `ℚ(X)` as a positive power of `X`.
* `QHolonomic.coloredJones_simpleLie_of_hasGrowth`: the quantum invariants of a framed knot exist,
  are Laurent polynomials in `X` and form a `q`-holonomic function, if they are the values at
  the dominant weights of a function with that growth.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup IsLinkValue

section Word

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)

/-- **One braid word for all colours.** A framed knot in the 3-sphere is the closure, with the
blackboard framing, of a braid word `u` whose permutation has one cycle, and for every weight
`wt` every value of the quantum invariant of the knot coloured by `wt` is the framed state sum
on `u` of every irreducible module of highest weight `wt`, for every reduced word of the longest
element of the Weyl group. -/
theorem exists_word_forall_isLinkValue_eq_wordTrace
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (u : List (Fin (n - 1) × Bool)), 0 < n ∧
      (∀ j k : Fin n, (Braid.strandPerm u).SameCycle j k) ∧
      ∀ (wt : I → ℤ) (x : K), IsLinkValue C s L (fun _ => wt) x →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
          (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K),
          IsHighestWeightSum C s ρ (fun _ => wt) →
          ∀ w₀ : List I, C.IsLongestWord w₀ → x = wordTrace C s ρ w₀ u := by
  classical
  obtain ⟨n, u, e, hfc⟩ := L.exists_isFramedClosure
  obtain ⟨f, L₀, hcb, -, he, -⟩ := id hfc
  have hcyc : ∀ j k : Fin n, (Braid.strandPerm u).SameCycle j k := by
    intro j k
    obtain ⟨c, hc, -⟩ := hcb.1 j
    obtain ⟨c', hc', -⟩ := hcb.1 k
    rw [Subsingleton.elim c 0] at hc
    rw [Subsingleton.elim c' 0] at hc'
    exact hc.symm.trans hc'
  refine ⟨n, u, (f 0).pos, hcyc, fun wt x hx ι _ _ _ ρ hρ w₀ hw₀ => ?_⟩
  obtain ⟨hs, -, -, -, -, N, ρ₁, col, hρ₁, hcol, w₁, hw₁, -⟩ := id hx
  have hq := pow_index_pow_ne_one C s hw₀.isFiniteType hs
  -- the value of the knot computed on the word `u`
  have hy : IsLinkValue C s L (fun _ => wt)
      (braidValue C s ρ₁ col (braiding C s ρ₁ ρ₁ w₁) u fun k μ =>
        if ∃ c : Fin 1, e c = k ∧ wt = μ then 1 else 0) :=
    ⟨hs, n, u, e, hfc, N, ρ₁, col, hρ₁, hcol, w₁, hw₁, rfl⟩
  rw [IsLinkValue.unique hx hy]
  -- the block of the colour `wt`
  obtain ⟨ρ', -, hρ', hval⟩ := exists_blockRep C s ρ₁ hq col hρ₁ wt
  have : Nonempty {a : Fin N // col a = wt} := by
    obtain ⟨a, ha⟩ := hcol 0
    exact ⟨⟨a, ha⟩⟩
  rw [hval w₁ hw₁ n u _ (fun k μ => by
      have hk : e 0 = k := by
        induction k using Quotient.inductionOn with
        | _ a => rw [he 0]; exact Quotient.sound (hcyc (f 0) a)
      by_cases hμ : μ = wt
      · rw [if_pos hμ, if_pos ⟨0, hk, hμ.symm⟩]
      · rw [if_neg hμ, if_neg]
        rintro ⟨c, -, h⟩
        exact hμ h.symm)]
  exact wordTrace_eq_of_isHighestWeightSum C s ρ' hq wt ρ hρ' hρ w₁ w₀ hw₁ hw₀ u

end Word

section RatFunc

open LaurentPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **Integrality, in terms of Laurent polynomials.** Every value of the quantum invariant of a
framed link coloured by highest weight modules of the quantum group of a simple Lie algebra,
computed over `ℚ(X)`, is the value at `X` of a Laurent polynomial with integer coefficients. -/
theorem IsLinkValue.exists_eval₂_eq (hC : C.IsSimple) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {x : RatFunc ℚ}
    (hx : IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L wt x) :
    ∃ p : ℤ[T;T⁻¹],
      x = eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p := by
  have hle : Subring.closure {(RatFunc.X : RatFunc ℚ) ^ (C.index / C.formDenominator),
      (RatFunc.X : RatFunc ℚ) ^ (-(C.index / C.formDenominator))} ≤
      (eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).range := by
    refine (Subring.closure_le (t := RingHom.range _)).2 ?_
    rintro _ (rfl | rfl)
    · exact ⟨T _, by rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩
    · exact ⟨T _, by rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩
  obtain ⟨p, hp⟩ := hle (hx.mem_closure hC)
  exact ⟨p, hp.symm⟩

end RatFunc

end QuantumInvariant

noncomputable section

namespace QHolonomic

open LaurentPolynomial

/-- **From growth to `q`-holonomicity over `ℚ(X)`.** Let `ℤ[q, q⁻¹]` act on `ℚ(X)` through the
ring homomorphism that sends `q` to `X ^ e`, for a positive integer `e`.  If the spaces of
shifts of a function `F` on the lattice with values in `ℚ(X)`, measured with `X`, grow at most
like `(m + 1) ^ r`, with `r` the number of variables, then the restriction of `F` to the points
with non-negative coordinates is `q`-holonomic. -/
theorem isQHolonomic_of_hasGrowth_ratFunc {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ℤ}
    (he : 0 < e) {F : (ι → ℤ) → RatFunc ℚ}
    (hF : HasGrowth (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (Fintype.card ι) F) :
    letI : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
      (eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ e)).toAlgebra
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n : ι → ℕ => F fun i => (n i : ℤ) := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le he.le
  have hd : d ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ he
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (d : ℤ))).toAlgebra
  have hq : algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) (T 1) =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    change eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (d : ℤ)) (T 1) = _
    rw [eval₂_T, zpow_one, zpow_natCast]
  have hT : algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) (T 1) = RatFunc.X ^ d := by
    rw [hq, Units.val_pow_eq_pow_val, Units.val_mk0]
  have : FaithfulSMul ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_injective_of_T hd hT)
  exact isQHolonomic_of_hasGrowth (finrank_ratFunc_pos_of_T hd hT) pow_T_one_injective hq hF

section Knot

open QuantumInvariant QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The statement, from the growth of a function on the weight lattice.** Let `C` be the
Cartan datum of a simple Lie algebra with determinant `D` of the Cartan matrix and `L` a framed
knot in the 3-sphere, and let `ℤ[q, q⁻¹]` act on `ℚ(X)` through `q ↦ X ^ (2 D)`.  Suppose that
the values of the quantum invariant of `L` at the weights with non-negative coordinates are the
values of a function `F` on the weight lattice whose spaces of shifts, measured with `X`, grow
at most like `(m + 1) ^ r`, with `r` the rank.  Then `L` has a function `J` of quantum
invariants, and for every such function every `J n` is a Laurent polynomial in `X` with integer
coefficients and `J` is `q`-holonomic. -/
theorem coloredJones_simpleLie_of_hasGrowth (hC : C.IsSimple)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {F : (I → ℤ) → RatFunc ℚ}
    (hF : HasGrowth (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (Fintype.card I) F)
    (hval : ∀ (n : I → ℕ) (x : RatFunc ℚ),
      IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L (fun _ i => (n i : ℤ)) x →
        x = F fun i => (n i : ℤ)) :
    letI : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
      (eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (2 * C.index))).toAlgebra
    (∃ J : (I → ℕ) → RatFunc ℚ, ∀ n : I → ℕ,
      IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L (fun _ i => (n i : ℤ)) (J n)) ∧
    ∀ J : (I → ℕ) → RatFunc ℚ,
      (∀ n : I → ℕ, IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L
        (fun _ i => (n i : ℤ)) (J n)) →
      (∀ n, ∃ p : ℤ[T;T⁻¹],
        J n = eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p) ∧
      IsQHolonomic (T 1 : ℤ[T;T⁻¹]) J := by
  refine ⟨?_, fun J hJ => ⟨fun n => (hJ n).exists_eval₂_eq hC, ?_⟩⟩
  · have hX : ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) := fun h => by
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      rw [← zpow_natCast] at h1
      exact hn.ne' (by exact_mod_cast ratFuncX_zpow_eq_one n h1)
    choose J hJ using fun n : I → ℕ => exists_isLinkValue C _ hC.1 hX L
      (fun _ i => (n i : ℤ)) fun _ i => Int.natCast_nonneg (n i)
    exact ⟨J, hJ⟩
  · have hJF : J = fun n : I → ℕ => F fun i => (n i : ℤ) := funext fun n => hval n _ (hJ n)
    rw [hJF]
    exact isQHolonomic_of_hasGrowth_ratFunc (mul_pos two_pos (C.index_pos hC.1)) hF

end Knot

end QHolonomic

end
