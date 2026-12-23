/-
Crossing changes and the quantum invariant modulo powers of `X - 1`.
-/
import Canon.QuantumInvariant.Knot
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.MarkedWord
import Canon.Lemmas.Braid.MarkedWordCongruence
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The quantum invariant under crossing changes

Over the field `ℚ(X)` with `s = X`, the braiding of an irreducible highest weight module and its
inverse agree with the exchange of the two factors modulo `X - 1` on the tensor square of the
lattice `QuantumGroup.hwLattice`.  So the alternating sum of the deframed state sums over the
`2 ^ k` resolutions of a braid word with `k` marked letters is the value at `X` of a Laurent
polynomial with integer coefficients that is divisible by `(T - 1) ^ k`.

* `QuantumInvariant.wordWrithe_nil`, `QuantumInvariant.wordWrithe_cons`: the writhe of a braid
  word, letter by letter.
* `QuantumInvariant.exists_hwLattice_trace_mem_range`: a sum of simple highest weight modules has
  a lattice on whose tensor powers the traces against `K_{-2ρ}` of the matrices preserving it
  lie in the ring.
* `QuantumInvariant.exists_altSum_smul_wordTrace_eq`: the congruence over a field `K` with a
  unit `s` whose powers are congruent to `1` modulo an element `π` of an integrally closed
  domain inside `K`.
* `QuantumInvariant.exists_altSum_wordTrace_eq`: the congruence over `ℚ(X)`.
-/

namespace QuantumInvariant

open QuantumGroup

section Writhe

variable {n : ℕ}

/-- The writhe of the empty word is zero. -/
theorem wordWrithe_nil : wordWrithe ([] : List (Fin (n - 1) × Bool)) = 0 := by
  unfold wordWrithe
  rw [Braid.BraidGroup.toAdd_exponentSum_mk]
  simp

/-- A letter in front of a word changes the writhe by its sign. -/
theorem wordWrithe_cons (i : Fin (n - 1)) (b : Bool) (u : List (Fin (n - 1) × Bool)) :
    wordWrithe ((i, b) :: u) = (if b then 1 else -1) + wordWrithe u := by
  unfold wordWrithe
  rw [Braid.BraidGroup.toAdd_exponentSum_mk, Braid.BraidGroup.toAdd_exponentSum_mk]
  cases b <;> simp <;> ring

end Writhe

section Lattice

open IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {A : Type*} [CommRing A] [Algebra A K]

/-- **The lattice of a sum of highest weight modules and its traces.**  Let `ρ` be a sum of
simple highest weight modules of the quantum group of a Cartan datum of finite type, at a
parameter that is not a root of unity, and let `A` be an integrally closed domain inside the
field whose image contains the scalars `s ^ (D (μ, ν))`.  Then there is a family `x` of singular
weight vectors such that the module is the sum of its weight spaces and, for every matrix `Y`
preserving a tensor power of the lattice `QuantumGroup.hwLattice` of `x`, the trace of `Y`
against `K_{-2ρ}` on every factor lies in the image of `A`. -/
theorem exists_hwLattice_trace_mem_range [IsDomain A] [IsIntegrallyClosed A]
    (hinj : Function.Injective (algebraMap A K)) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hA : ∀ μ ν, ((s ^ C.scaledWeightForm μ ν : Kˣ) : K) ∈ (algebraMap A K).range)
    {col : ι → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) :
    ∃ x : (I → ℤ) → ι → K, (∀ μ, IsWeightVector C s ρ μ (x μ)) ∧
      (∀ μ, IsSingular C s ρ (x μ)) ∧ ⨆ μ, weightVectors C s ρ μ = ⊤ ∧
      ∀ (n : ℕ) (Y : Matrix (Fin n → ι) (Fin n → ι) K),
        Preserves (tpow (hwLattice C s ρ A x) n) Y →
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) * Y).trace ∈
          (algebraMap A K).range := by
  classical
  obtain ⟨hblock, hρ⟩ := hρ
  have hhw := fun a => (hρ a).1
  have hsimple := fun a => (hρ a).2
  -- one highest weight vector for each colour
  choose z hz0 hzsupp hzwt hzsing using hhw
  set x : (I → ℤ) → ι → K := fun μ =>
    if h : ∃ a, col a = μ then z (Classical.choose h) else 0 with hxdef
  have hxpos : ∀ (μ : I → ℤ) (h : ∃ a, col a = μ), x μ = z (Classical.choose h) := fun μ h => by
    rw [hxdef]
    exact dif_pos h
  have hxneg : ∀ μ : I → ℤ, (¬ ∃ a, col a = μ) → x μ = 0 := fun μ h => by
    rw [hxdef]
    exact dif_neg h
  have hxsupp : ∀ μ b, col b ≠ μ → x μ b = 0 := by
    intro μ b hb
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsupp _ b (by rw [Classical.choose_spec h]; exact hb)
    · rw [hxneg μ h]
      rfl
  have hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      have h1 := hzwt (Classical.choose h)
      rwa [Classical.choose_spec h] at h1
    · rw [hxneg μ h]
      exact (weightVectors C s ρ μ).zero_mem
  have hxsing : ∀ μ, IsSingular C s ρ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsing _
    · rw [hxneg μ h]
      exact fun i => Matrix.mulVec_zero _
  have hxne : ∀ a, x (col a) ≠ 0 := fun a => by
    rw [hxpos (col a) ⟨a, rfl⟩]
    exact hz0 _
  have hcyc : ∀ a (y : ι → K), (∀ b, col b ≠ col a → y b = 0) →
      ∃ u, (ρ u).mulVec (x (col a)) = y :=
    fun a y hy => hsimple a (x (col a)) (hxne a) (hxsupp (col a)) y hy
  have hsimple' : ∀ a (y : ι → K), y ≠ 0 → (∀ b, col b ≠ col a → y b = 0) →
      ∃ u, (ρ u).mulVec y = x (col a) :=
    fun a y hy0 hy => hsimple a y hy0 hy (x (col a)) (hxsupp (col a))
  have hxfin : {μ | x μ ≠ 0}.Finite :=
    (Set.finite_range col).subset fun μ hμ => by
      by_contra h
      exact hμ (hxneg μ h)
  -- the lattice and its properties
  have hW := iSup_weightVectors_eq_top hq hA hxwt hxsing hcyc
  have hspan := span_hwLattice_eq_top hq hA hxwt hxsing hcyc
  have hfg : (hwLattice C s ρ A x).FG := hwLattice_fg hC hq hxwt hxfin
  obtain ⟨h, h', hh, hd⟩ := exists_descent_hwLattice hinj hC hq hA hW hblock hxsupp hxwt hxsing
    hxne hsimple' hspan
  refine ⟨x, hxwt, hxsing, hW, fun n Y hY => ?_⟩
  exact Matrix.trace_mem_range_of_lattice_of_descent hinj (tpow (hwLattice C s ρ A x) n)
    (tpow_fg hfg n) (span_tpow_eq_top hspan n) (powOp h) (powOp h')
    (by rw [powOp_mul, hh, powOp_one]) (tpow_descent hinj h hd n) _
    (Preserves.mul (Preserves.powOp (preserves_K hA hxwt _)) hY)

/-- **Crossing changes modulo `π`.**  Let `ρ` be a sum of simple highest weight modules of the
quantum group of a Cartan datum, at a parameter that is not a root of unity, and let `A` be an
integrally closed domain inside the field with an element `π` modulo which every power of `s` is
`1`.  Then the alternating sum, over the resolutions of a braid word with `k` marks, of the state
sums of the braiding along a reduced word of the longest element of the Weyl group, each
multiplied by the power `s ^ (-(writhe * m))`, is `π ^ k` times an element of `A`. -/
theorem exists_altSum_smul_wordTrace_eq [IsDomain A] [IsIntegrallyClosed A]
    (hinj : Function.Injective (algebraMap A K))
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {π : A}
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ e : Kˣ) : K) = 1 + algebraMap A K (π * a))
    {col : ι → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ col)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (m : ℤ) {n k : ℕ} (w : Braid.MarkedWord n k)
    (hw : w.IsMarked) :
    ∃ a : A,
      w.altSum (fun u => ((s ^ (-(wordWrithe u * m)) : Kˣ) : K) * wordTrace C s ρ w₀ u) =
        algebraMap A K (π ^ k * a) := by
  classical
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hsm : ∀ j : ℤ, ((s ^ j : Kˣ) : K) ∈ (algebraMap A K).range :=
    fun j => zpow_mem_range_of_congr hs j
  have hπr : algebraMap A K π ∈ (algebraMap A K).range := ⟨π, rfl⟩
  obtain ⟨x, hxwt, hxsing, hW, htr⟩ :=
    exists_hwLattice_trace_mem_range hinj hC hq (fun μ ν => hsm _) hρ
  -- the braiding and its inverse are congruent to the flip
  obtain ⟨hX, hX'⟩ := congruentMod_braiding (A := A) hq hs hW hxwt hxsing hw₀
  -- the deframed word operator, letter by letter
  obtain ⟨a₁, h₁⟩ := hs (-m)
  obtain ⟨a₂, h₂⟩ := hs m
  let L : Fin (n - 1) → Bool → Matrix (Fin n → ι) (Fin n → ι) K := fun i β =>
    if β then ((s ^ (-m) : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀)
    else ((s ^ m : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀)⁻¹
  let F : List (Fin (n - 1) × Bool) → Matrix (Fin n → ι) (Fin n → ι) K := fun u =>
    ((s ^ (-(wordWrithe u * m)) : Kˣ) : K) • wordOp (braiding C s ρ ρ w₀) u
  have hflip : ∀ i : Fin (n - 1), Preserves (tpow (hwLattice C s ρ A x) n)
      (siteOp i (flipMatrix ι K)) := fun i => Preserves.siteOp preserves_flipMatrix i
  have hL : ∀ i β, L i β ∈ stabilizer (tpow (hwLattice C s ρ A x) n) := by
    intro i β
    rw [mem_stabilizer]
    cases β
    · obtain ⟨Q', hQ', e2⟩ := hX'.siteOp (n := n) i
      change Preserves _ (((s ^ m : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀)⁻¹)
      rw [e2]
      exact Preserves.smul_of_mem ((hflip i).add (hQ'.smul_of_mem hπr)) (hsm m)
    · obtain ⟨Q, hQ, e1⟩ := hX.siteOp (n := n) i
      change Preserves _ (((s ^ (-m) : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀))
      rw [e1]
      exact Preserves.smul_of_mem ((hflip i).add (hQ.smul_of_mem hπr)) (hsm (-m))
  have hD : ∀ i, ∃ Q₃ ∈ stabilizer (tpow (hwLattice C s ρ A x) n),
      L i true - L i false = algebraMap A K π • Q₃ := by
    intro i
    obtain ⟨Q, hQ, e1⟩ := hX.siteOp (n := n) i
    obtain ⟨Q', hQ', e2⟩ := hX'.siteOp (n := n) i
    refine ⟨algebraMap A K (a₁ - a₂) • siteOp i (flipMatrix ι K) + ((s ^ (-m) : Kˣ) : K) • Q -
      ((s ^ m : Kˣ) : K) • Q', ?_, ?_⟩
    · rw [mem_stabilizer]
      exact (((hflip i).smul (a₁ - a₂)).add (hQ.smul_of_mem (hsm (-m)))).sub
        (hQ'.smul_of_mem (hsm m))
    · change ((s ^ (-m) : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀) -
        ((s ^ m : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀)⁻¹ = _
      rw [e1, e2, h₁, h₂, map_mul, map_mul, map_sub]
      module
  have hF0 : F [] ∈ stabilizer (tpow (hwLattice C s ρ A x) n) := by
    have e : F [] = 1 := by
      change ((s ^ (-(wordWrithe ([] : List (Fin (n - 1) × Bool)) * m)) : Kˣ) : K) •
        (1 : Matrix (Fin n → ι) (Fin n → ι) K) = 1
      rw [wordWrithe_nil, zero_mul, neg_zero, zpow_zero, Units.val_one, one_smul]
    rw [e]
    exact Subring.one_mem _
  have hF : ∀ i β u, F ((i, β) :: u) = F u * L i β := by
    intro i β u
    cases β
    · change ((s ^ (-(wordWrithe ((i, false) :: u) * m)) : Kˣ) : K) •
          (wordOp (braiding C s ρ ρ w₀) u * siteOp i (braiding C s ρ ρ w₀)⁻¹) =
        (((s ^ (-(wordWrithe u * m)) : Kˣ) : K) • wordOp (braiding C s ρ ρ w₀) u) *
          (((s ^ m : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀)⁻¹)
      rw [smul_mul_smul_comm, ← Units.val_mul, ← zpow_add, wordWrithe_cons]
      congr 3
      simp only [Bool.false_eq_true, if_false]
      ring
    · change ((s ^ (-(wordWrithe ((i, true) :: u) * m)) : Kˣ) : K) •
          (wordOp (braiding C s ρ ρ w₀) u * siteOp i (braiding C s ρ ρ w₀)) =
        (((s ^ (-(wordWrithe u * m)) : Kˣ) : K) • wordOp (braiding C s ρ ρ w₀) u) *
          (((s ^ (-m) : Kˣ) : K) • siteOp i (braiding C s ρ ρ w₀))
      rw [smul_mul_smul_comm, ← Units.val_mul, ← zpow_add, wordWrithe_cons]
      congr 3
      simp only [if_true]
      ring
  obtain ⟨Y, hY, hYeq⟩ := Braid.MarkedWord.IsMarked.exists_altSum_eq_pow_smul
    (stabilizer (tpow (hwLattice C s ρ A x) n)) (algebraMap A K π) L hL hD F hF0 hF hw
  rw [mem_stabilizer] at hY
  -- the alternating sum of the values is a trace
  let φ : Matrix (Fin n → ι) (Fin n → ι) K →+ K :=
    (Matrix.traceAddMonoidHom (Fin n → ι) K).comp (AddMonoidHom.mulLeft
      (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))))
  have hφ : (fun u : List (Fin (n - 1) × Bool) =>
      ((s ^ (-(wordWrithe u * m)) : Kˣ) : K) * wordTrace C s ρ w₀ u) = fun u => φ (F u) := by
    funext u
    change _ = (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
      (((s ^ (-(wordWrithe u * m)) : Kˣ) : K) • wordOp (braiding C s ρ ρ w₀) u)).trace
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rfl
  obtain ⟨a, ha⟩ := htr n Y hY
  refine ⟨a, ?_⟩
  rw [hφ, Braid.MarkedWord.altSum_map, hYeq, map_mul, map_pow, ha]
  change (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
    (algebraMap A K π ^ k • Y)).trace = _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end Lattice

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Congruence.** Over `ℚ(X)` with `s = X`, for the irreducible module of highest weight
`wt`: the alternating sum of the deframed state sums over the resolutions of a marked word is
the value at `X` of a Laurent polynomial with integer coefficients divisible by `(T - 1) ^ k`,
where `k` is the number of marks. -/
theorem exists_altSum_wordTrace_eq (wt : I → ℤ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index)
      (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] Matrix ι ι (RatFunc ℚ))
    (hρ : IsLinkValue.IsHighestWeightSum C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ρ
      fun _ => wt)
    (w₀ : List I) (hw₀ : C.IsLongestWord w₀) {n k : ℕ} (w : Braid.MarkedWord n k)
    (hw : w.IsMarked) :
    ∃ q : LaurentPolynomial ℤ,
      w.altSum (fun u => IsKnotValue.deframe C
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) wt (wordWrithe u)
          (wordTrace C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ρ w₀ u)) =
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          ((LaurentPolynomial.T 1 - 1) ^ k * q) := by
  have hfin : C.IsFiniteType := hw₀.isFiniteType
  have hq : ∀ n : ℕ, n ≠ 0 →
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.index) ^ n ≠ 1 := by
    intro n hn h1
    rw [← zpow_natCast, ← zpow_mul] at h1
    rcases mul_eq_zero.1 (ratFuncX_zpow_eq_one _ h1) with h | h
    · exact C.index_ne_zero hfin h
    · exact hn (by exact_mod_cast h)
  have hπmem : (RatFunc.X : RatFunc ℚ) - 1 ∈ laurentRing ℚ :=
    Subring.sub_mem _ (by simpa using zpow_mem_laurentRing (F := ℚ) 1) (Subring.one_mem _)
  have hs : ∀ e : ℤ, ∃ a : ↥(laurentRing ℚ),
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        1 + algebraMap ↥(laurentRing ℚ) (RatFunc ℚ) (⟨RatFunc.X - 1, hπmem⟩ * a) := by
    intro e
    obtain ⟨a, ha⟩ := exists_zpow_eq_one_add_mul (F := ℚ) e
    refine ⟨a, ?_⟩
    rw [Units.val_zpow_eq_zpow_val]
    exact ha
  obtain ⟨a, ha⟩ := exists_altSum_smul_wordTrace_eq (A := ↥(laurentRing ℚ)) (ρ := ρ)
    Subtype.val_injective hq hs hρ hw₀ (IsKnotValue.scaledCasimir C wt) w hw
  have hle : laurentRing ℚ ≤
      (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)).range := by
    unfold laurentRing
    rw [Subring.closure_le]
    rintro _ ⟨m, -, rfl⟩
    exact ⟨LaurentPolynomial.T m, by rw [LaurentPolynomial.eval₂_T]; simp⟩
  obtain ⟨p, hp⟩ := hle a.2
  refine ⟨p, ?_⟩
  rw [map_mul, map_pow, map_sub, map_one, LaurentPolynomial.eval₂_T, hp, zpow_one]
  rw [map_mul, map_pow] at ha
  exact ha

end QuantumInvariant
