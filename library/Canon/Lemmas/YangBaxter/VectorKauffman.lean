/-
The Kauffman polynomial from the state sums of the vector representations of the orthogonal and
symplectic quantum groups.
-/
import Canon.Braid.BlackboardClosure
import Canon.Braid.Closure
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Blackboard
import Canon.Diagram.Presents
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.BMW.ClosureTrace
import Canon.Lemmas.BMW.KauffmanTrace
import Canon.Lemmas.BMW.MarkovTrace
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.TurnOver
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.LinkPoly.DubrovnikTwist
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.Lemmas.YangBaxter.VectorRep
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# The Kauffman polynomial from the vector representations

The state sums `YangBaxter.vectorFramedInvariant` on closed braids are values of Kauffman's
invariant of regular isotopy.  This file proves the comparison on braid words and the facts
about the state sums that the comparison with link diagrams needs.

## Main results

* `BMW.Datum.rep_ofBraid_mk`, `BMW.Datum.trace_rep_ofBraid_mk_mul_powμ`: the operator of a braid
  word in the representation of the Birman–Murakami–Wenzl algebra of a braiding datum, and its
  trace as a state sum.
* `BMW.Datum.trace_rep_mul_powμ_eq_zero`: the traces vanish when the loop value is zero.
* `YangBaxter.apply_closureDiagram_eq_vectorFramedInvariant`: a function on diagrams whose
  values on closed braids come from a Markov family is the state sum on closed braids.
* `YangBaxter.neg_one_zpow_wordExponent`: the parity of the exponent sum of a braid word.
* `YangBaxter.vectorFramedInvariant_one`: the state sums at `q = 1`.
* `YangBaxter.continuousAt_vectorFramedInvariant`: the state sums are continuous in `q`.
* `YangBaxter.laurent_eq_of_forall_eval₂_eq`: the points `(i q ^ (N - 1), -i (q - q⁻¹))` are
  dense for the Laurent polynomials in two variables.
* `YangBaxter.orthogonalInvariant_eq_of_isKauffmanF`,
  `YangBaxter.orthogonalInvariant_eq_kauffman_of`: the comparison of the quantum invariants of
  the orthogonal Lie algebras with the Kauffman polynomial, for every function with the defining
  properties of the Kauffman polynomial.
* `YangBaxter.vectorFramedInvariant_eq_of_isDubrovnik`: the framed invariant of a closed braid is
  the loop value times the Dubrovnik form of Kauffman's invariant of its closure diagram.
* `YangBaxter.vectorFramedInvariant_symplectic_eq_of_isDubrovnik`: the comparison of the invariant
  of the symplectic Lie algebras with the Dubrovnik form on blackboard diagrams of framed links.
-/

open TensorProduct

namespace BMW

namespace Datum

open YangBaxter

section Trace

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (b : Module.Basis ι F V) (d : Datum F F ι)
  (i : F) (hi : i * i = -1) (a z : Fˣ) (ha : (a : F) = -(i * d.a))
  (hz : (z : F) = i * (d.q - d.q⁻¹))

/-- The trace against the tensor power of the charge of an element that comes from one strand
less is the trace of that element times the loop value. -/
theorem trace_rep_incl_mul_powμ (n : ℕ) (x : BMWAlgebraB F a z n) :
    LinearMap.trace F (⨂[F]^(n + 1) V)
        (d.rep b i hi a z ha hz (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ n) x) *
          d.powμ b (n + 1)) =
      LinearMap.trace F (⨂[F]^n V) (d.rep b i hi a z ha hz n x * d.powμ b n) * d.loopValue := by
  rw [rep_incl, powμ, trace_conj_rTensor_mul_map, trace_opμ]
  rfl

/-- The trace against the tensor power of the charge is a trace on the algebra. -/
theorem trace_rep_mul_comm (n : ℕ) (x y : BMWAlgebraB F a z n) :
    LinearMap.trace F (⨂[F]^n V) (d.rep b i hi a z ha hz n (x * y) * d.powμ b n) =
      LinearMap.trace F (⨂[F]^n V) (d.rep b i hi a z ha hz n (y * x) * d.powμ b n) := by
  rw [map_mul (d.rep b i hi a z ha hz n), map_mul (d.rep b i hi a z ha hz n), mul_assoc,
    LinearMap.trace_mul_comm, mul_assoc, ← (d.rep_commute_powμ b i hi a z ha hz n x).eq, mul_assoc]

/-- **The traces vanish with the loop value.**  If the loop value of a braiding datum is zero,
then on at least one strand the trace of every operator of the representation against the tensor
power of the charge is zero. -/
theorem trace_rep_mul_powμ_eq_zero (hδ : d.loopValue = 0) (n : ℕ)
    (x : BMWAlgebraB F a z (n + 1)) :
    LinearMap.trace F (⨂[F]^(n + 1) V) (d.rep b i hi a z ha hz (n + 1) x * d.powμ b (n + 1)) =
      0 := by
  induction n with
  | zero =>
    obtain ⟨r, rfl⟩ := BMWAlgebraB.exists_algebraMap_eq_of_le_one a z (le_refl 1) x
    have h1 : algebraMap F (BMWAlgebraB F a z (0 + 1)) r =
        BMWAlgebraB.incl a z (Nat.le_succ 0) (algebraMap F (BMWAlgebraB F a z 0) r) := by
      rw [AlgHom.commutes]
    rw [h1, trace_rep_incl_mul_powμ, hδ, mul_zero]
  | succ n ih =>
    have hx := BMWAlgebraB.mem_lastSpan a z n x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, v, c, hc, rfl⟩ := hy
      rw [trace_rep_mul_comm, ← mul_assoc, ← map_mul]
      rcases hc with rfl | rfl | rfl
      · rw [mul_one, trace_rep_incl_mul_powμ, hδ, mul_zero]
      · rw [map_mul (d.rep b i hi a z ha hz (n + 2)), rep_incl, rep_g, mul_smul_comm,
          smul_mul_assoc, map_smul, siteX, powμ,
          trace_conj_rTensor_mul_adjacentSite_mul_map n _ _ _ d.a (d.partialTraceRight_opX b)]
        have h2 := ih (v * u)
        rw [powμ] at h2
        rw [h2, mul_zero, smul_zero]
      · have hE : partialTraceRight F V V (d.opE b ∘ₗ LinearMap.lTensor V (d.opμ b)) =
            (1 : F) • LinearMap.id := by
          rw [one_smul, partialTraceRight_opE]
        rw [map_mul (d.rep b i hi a z ha hz (n + 2)), rep_incl, rep_e, mul_smul_comm,
          smul_mul_assoc, map_smul, siteE, powμ,
          trace_conj_rTensor_mul_adjacentSite_mul_map n _ _ _ 1 hE]
        have h2 := ih (v * u)
        rw [powμ] at h2
        rw [h2, mul_zero, smul_zero]
    | zero => rw [map_zero, zero_mul, map_zero]
    | add y y' _ _ hy hy' => rw [map_add, add_mul, map_add, hy, hy', add_zero]
    | smul r y _ hy => rw [map_smul, smul_mul_assoc, map_smul, hy, smul_zero]

end Trace

section Word

variable {F : Type*} [Field F] {N : ℕ}
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (b : Module.Basis (Fin N) F V) (d : Datum F F (Fin N))
  (i : F) (hi : i * i = -1) (a z : Fˣ) (ha : (a : F) = -(i * d.a))
  (hz : (z : F) = i * (d.q - d.q⁻¹))

/-- The representation of the Birman–Murakami–Wenzl algebra on the tensor power sends the braid
of a word to `i ^ e` times the operator with the matrix of the word, where `e` is the exponent
sum of the word. -/
theorem rep_ofBraid_mk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    d.rep b i hi a z ha hz n
        ((BMWAlgebraB.ofBraid a z n (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
          (BMWAlgebraB F a z n)ˣ) : BMWAlgebraB F a z n) =
      i ^ wordExponent w •
        Matrix.toLin (Basis.piTensorProduct fun _ : Fin n => b)
          (Basis.piTensorProduct fun _ : Fin n => b) (wordMatrix d.matX d.matX⁻¹ n w) := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  induction w with
  | nil =>
    rw [BMWAlgebraB.ofBraid_mk_nil, map_one, wordExponent_nil, zpow_zero, one_smul, wordMatrix_nil,
      Matrix.toLin_one]
    rfl
  | cons x w ih =>
    obtain ⟨k, s⟩ := x
    rw [BMWAlgebraB.ofBraid_mk_cons, map_mul, ih, wordMatrix_cons, wordExponent_cons,
      Matrix.toLin_mul (Basis.piTensorProduct fun _ : Fin n => b)
        (Basis.piTensorProduct fun _ : Fin n => b) (Basis.piTensorProduct fun _ : Fin n => b),
      ← Module.End.mul_eq_comp, mul_smul_comm, zpow_add₀ hi0, mul_smul]
    cases s with
    | true =>
      rw [BMWAlgebraB.ofBraid_mk_singleton_true, rep_g, siteX, opX,
        ← toMatrix_adjacentSite b n k d.matX d.matX⁻¹, Matrix.toLin_toMatrix, smul_mul_assoc]
      simp only [cond_true, zpow_one]
      exact smul_comm _ _ _
    | false =>
      rw [BMWAlgebraB.ofBraid_mk_singleton_false, rep_g_inv, siteXinv, opXinv_eq,
        ← toMatrix_adjacentSite_false b n k d.matX d.matX⁻¹, Matrix.toLin_toMatrix,
        smul_mul_assoc]
      have h1 : i ^ (-1 : ℤ) = -i := by
        rw [zpow_neg_one]
        exact inv_eq_neg_of_mul_self i hi
      simp only [cond_false, h1]
      exact smul_comm _ _ _

/-- The trace of the operator of the braid of a word against the tensor power of the charge is
the state sum of the word: the sum over the basis vectors of the tensor power of the diagonal
entry of the matrix of the word times the charges, multiplied by `i ^ e`. -/
theorem trace_rep_ofBraid_mk_mul_powμ (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    LinearMap.trace F (⨂[F]^n V)
        (d.rep b i hi a z ha hz n
          ((BMWAlgebraB.ofBraid a z n (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
            (BMWAlgebraB F a z n)ˣ) : BMWAlgebraB F a z n) * d.powμ b n) =
      i ^ wordExponent w *
        ∑ f : Fin n → Fin N, wordMatrix d.matX d.matX⁻¹ n w f f * ∏ j, d.μ (f j) := by
  rw [rep_ofBraid_mk, powμ, opμ, piTensorProduct_map_diagonal, smul_mul_assoc, map_smul,
    Module.End.mul_eq_comp, trace_toLin_comp_diagonal, smul_eq_mul]

/-- The Markov trace of a braiding datum on the braid of a word is the state sum of the word,
multiplied by `i ^ e` and divided by the power of the loop value. -/
theorem markovTrace_ofBraid_mk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    d.markovTrace b i hi a z ha hz n
        ((BMWAlgebraB.ofBraid a z n (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
          (BMWAlgebraB F a z n)ˣ) : BMWAlgebraB F a z n) =
      d.loopValue⁻¹ ^ n * (i ^ wordExponent w *
        ∑ f : Fin n → Fin N, wordMatrix d.matX d.matX⁻¹ n w f f * ∏ j, d.μ (f j)) := by
  rw [markovTrace_apply, trace_rep_ofBraid_mk_mul_powμ]

end Word

end Datum

end BMW

namespace YangBaxter

section StateSum

variable {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : K)

/-- The state sum of a braid word for the datum of a vector representation is the framed
invariant, up to the sign `ε ^ n`. -/
theorem sum_wordMatrix_mul_prod_μ {d : BMW.Datum K K (Fin N)} (hd : BMW.IsVector ε N q d) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    ∑ f : Fin n → Fin N, wordMatrix d.matX d.matX⁻¹ n w f f * ∏ j, d.μ (f j) =
      ((ε : ℤ) : K) ^ n * vectorFramedInvariant ε N q n w := by
  rw [vectorFramedInvariant, hd.matX_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : ∏ j, d.μ (f j) = ((ε : ℤ) : K) ^ n * ∏ j, q ^ (-vectorRho ε N (f j)) := by
    simp only [hd.μ_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [h1]
  ring

/-- **The framed invariant vanishes with the quantum dimension.**  If the loop value of the
vector representation is zero, the framed invariant of the closure of every braid word on at
least one strand is zero. -/
theorem vectorFramedInvariant_eq_zero (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N)
    (i : K) (hi : i * i = -1) (hL : vectorLoop ε N q = 0) (n : ℕ)
    (w : List (Fin (n + 1 - 1) × Bool)) : vectorFramedInvariant ε N q (n + 1) w = 0 := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have hzz : d.q - d.q⁻¹ ≠ 0 := by
    intro h0
    apply d.hz
    have : d.q ^ 2 - 1 = d.q * (d.q - d.q⁻¹) := by
      have := d.hq
      field_simp
    rw [this, h0, mul_zero]
  have h1 := d.trace_rep_ofBraid_mk_mul_powμ (Pi.basisFun K (Fin N)) i hi
    (Units.mk0 (-(i * d.a)) (neg_ne_zero.2 (mul_ne_zero hi0 d.ha)))
    (Units.mk0 (i * (d.q - d.q⁻¹)) (mul_ne_zero hi0 hzz)) rfl rfl (n + 1) w
  rw [d.trace_rep_mul_powμ_eq_zero (Pi.basisFun K (Fin N)) i hi _ _ rfl rfl
    (by rw [hd.loopValue_eq]; exact hL), sum_wordMatrix_mul_prod_μ ε N q hd] at h1
  have hε : ((ε : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact absurd h2 (zpow_ne_zero _ hi0)
  · exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hε)

/-- **Kauffman's invariant of a closed braid as a state sum.**  Let `Λ` be a function on
diagrams whose values on the closures of braid words are, up to powers of the loop value, the
values of a Markov family on the Birman–Murakami–Wenzl algebras with parameters
`a = -i ε q ^ (N - ε)` and `z = i (q - q⁻¹)`, for a square root `i` of `-1`.  Then on the closure
of a word `w` on `n + 1` strands it is the framed invariant of the vector representation, up to
the factor `(-1) ^ n ε ^ (n + 1) i ^ e / δ`, where `e` is the exponent sum of `w` and `δ`, not
zero, is the loop value of the vector representation. -/
theorem apply_closureDiagram_eq_vectorFramedInvariant (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ 2 ∣ N) (i : K) (hi : i * i = -1) (hL : vectorLoop ε N q ≠ 0) (a z : Kˣ)
    (ha : (a : K) = -(i * vectorTwist ε N q)) (hz' : (z : K) = i * (q - q⁻¹))
    {Λ : Diagram.PD → K}
    (hC : BMWAlgebraB.delta a z ≠ 0 →
      ∃ τ : ∀ n, BMWAlgebraB K a z n →ₗ[K] K, BMWAlgebraB.IsMarkovFamily a z τ ∧
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          τ (n + 1) ((BMWAlgebraB.ofBraid a z (n + 1)
            (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB K a z (n + 1))ˣ) :
              BMWAlgebraB K a z (n + 1)) =
            (BMWAlgebraB.delta a z)⁻¹ ^ n * Λ (Braid.closureDiagram w))
    (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    Λ (Braid.closureDiagram w) =
      (-1) ^ n * (vectorLoop ε N q)⁻¹ * (i ^ wordExponent w *
        (((ε : ℤ) : K) ^ (n + 1) * vectorFramedInvariant ε N q (n + 1) w)) := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  have ha' : (a : K) = -(i * d.a) := by rw [hd.a_eq']; exact ha
  have hz'' : (z : K) = i * (d.q - d.q⁻¹) := by rw [hd.q_eq]; exact hz'
  have hloop : d.loopValue ≠ 0 := by rw [hd.loopValue_eq]; exact hL
  have hδ : BMWAlgebraB.delta a z = -vectorLoop ε N q := by
    rw [d.delta_kauffman i hi a z ha' hz'', hd.loopValue_eq]
  have hδ0 : BMWAlgebraB.delta a z ≠ 0 := by rw [hδ]; exact neg_ne_zero.2 hL
  obtain ⟨τ, hτ, hτw⟩ := hC hδ0
  have huniq : τ = d.markovTrace (Pi.basisFun K (Fin N)) i hi a z ha' hz'' :=
    BMWAlgebraB.IsMarkovFamily.ext_of_isUnit (isUnit_iff_ne_zero.2 hδ0) hτ
      (d.isMarkovFamily (Pi.basisFun K (Fin N)) i hi a z ha' hz'' hloop)
  have h1 := hτw n w
  rw [huniq, BMW.Datum.markovTrace_ofBraid_mk, sum_wordMatrix_mul_prod_μ ε N q hd, hδ,
    hd.loopValue_eq] at h1
  have h2 : (-vectorLoop ε N q)⁻¹ ^ n * (-vectorLoop ε N q) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (neg_ne_zero.2 hL), one_pow]
  calc Λ (Braid.closureDiagram w)
      = (-vectorLoop ε N q) ^ n * ((-vectorLoop ε N q)⁻¹ ^ n * Λ (Braid.closureDiagram w)) := by
        rw [← mul_assoc, mul_comm ((-vectorLoop ε N q) ^ n), h2, one_mul]
    _ = _ := by
        rw [← h1, neg_pow, pow_succ, inv_pow]
        field_simp

end StateSum

section Permutation

open Equiv

variable {K : Type*} [Field K]

/-- The permutation of the braid of a word with one more letter in front. -/
theorem toPerm_mk_cons {n : ℕ} (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk (x :: w))) =
      Braid.BraidGroup.adjSwap n x.1 *
        Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
    rw [FreeGroup.mul_mk]
    rfl
  rw [hx, map_mul, map_mul, Braid.toPerm_mk_singleton]

/-- **The parity of the exponent sum.**  The exponent sum of a braid word on `n` strands has the
parity of `n` plus the number of cycles of the permutation of the braid, that is, of `n` plus
the number of components of the closure. -/
theorem neg_one_zpow_wordExponent {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (-1 : K) ^ wordExponent w =
      (-1) ^ (n + Diagram.numCycles
        (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, wordExponent_nil, zpow_zero, Diagram.numCycles_eq_natCard,
      Perm.card_cycles_one, Nat.card_eq_fintype_card, Fintype.card_fin, ← two_mul, pow_mul]
    simp
  | cons x w ih =>
    have hne : (⟨x.1.val, by omega⟩ : Fin n) ≠ ⟨x.1.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hstep : (-1 : K) ^ (n + Diagram.numCycles (Braid.BraidGroup.toPerm n
        (Braid.BraidGroup.mk n (FreeGroup.mk (x :: w))))) =
        -(-1) ^ (n + Diagram.numCycles (Braid.BraidGroup.toPerm n
          (Braid.BraidGroup.mk n (FreeGroup.mk w)))) := by
      rw [toPerm_mk_cons, Diagram.numCycles_eq_natCard, Diagram.numCycles_eq_natCard,
        Braid.BraidGroup.adjSwap]
      by_cases hs : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))).SameCycle
          ⟨x.1.val, by omega⟩ ⟨x.1.val + 1, by omega⟩
      · rw [Perm.card_cycles_swap_mul_of_sameCycle _ hs hne, ← add_assoc, pow_succ]
        ring
      · rw [← Perm.card_cycles_swap_mul_of_not_sameCycle _ hs, ← add_assoc, pow_succ]
        ring
    rw [hstep, ← ih, wordExponent_cons]
    have hm : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [zpow_add₀ hm]
    cases x.2 <;> simp

/-- The matrix that exchanges the two factors of the tensor square, with the coefficient
`s (a, b)` on `e_a ⊗ e_b`. -/
def scaledFlip {N : ℕ} (s : Fin N × Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  fun cd ab => if cd.1 = ab.2 ∧ cd.2 = ab.1 then s ab else 0

/-- A scaled flip is an involution as soon as `s (b, a) * s (a, b) = 1` for all `a` and `b`. -/
theorem scaledFlip_mul_self {N : ℕ} (s : Fin N × Fin N → K)
    (hs : ∀ a b, s (b, a) * s (a, b) = 1) : scaledFlip s * scaledFlip s = 1 := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, scaledFlip]
  rw [Finset.sum_eq_single d
      (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single c (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  by_cases h1 : c = a
  · by_cases h2 : d = b
    · subst h1 h2
      simp [hs]
    · simp [h1, h2]
  · simp [h1]

/-- At `q = 1` the braiding of the vector representation is the flip. -/
theorem vectorBraiding_one (ε : ℤˣ) (N : ℕ) :
    vectorBraiding ε N (1 : K) = scaledFlip fun _ => 1 := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp [vectorBraiding, scaledFlip]

/-- At `q = 1` the braiding of the vector representation is an involution. -/
theorem vectorBraiding_one_mul_self (ε : ℤˣ) (N : ℕ) :
    vectorBraiding ε N (1 : K) * vectorBraiding ε N (1 : K) = 1 := by
  rw [vectorBraiding_one]
  exact scaledFlip_mul_self _ fun a b => mul_one 1

/-- At `q = -1` the braiding of the vector representation exchanges the two factors, up to
signs. -/
theorem vectorBraiding_neg_one (ε : ℤˣ) (N : ℕ) :
    vectorBraiding ε N (-1 : K) = scaledFlip fun ab =>
      if ab.1 = ab.2 then (if ab.1 = Fin.rev ab.1 then (1 : K) else -1)
        else if ab.2 = Fin.rev ab.1 then -1 else 1 := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp [vectorBraiding, scaledFlip]

/-- At `q = -1` the braiding of the vector representation is an involution. -/
theorem vectorBraiding_neg_one_mul_self (ε : ℤˣ) (N : ℕ) :
    vectorBraiding ε N (-1 : K) * vectorBraiding ε N (-1 : K) = 1 := by
  rw [vectorBraiding_neg_one]
  refine scaledFlip_mul_self _ fun a b => ?_
  simp only
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases h : a = Fin.rev a
    · rw [if_pos h, mul_one]
    · rw [if_neg h]
      norm_num
  · have hba : b ≠ a := fun h => hab h.symm
    have hrev : a = Fin.rev b ↔ b = Fin.rev a := by
      constructor
      · intro h
        rw [h, Fin.rev_rev]
      · intro h
        rw [h, Fin.rev_rev]
    rw [if_neg hba, if_neg hab]
    by_cases h : b = Fin.rev a
    · rw [if_pos (hrev.2 h), if_pos h]
      norm_num
    · rw [if_neg fun h2 => h (hrev.1 h2), if_neg h, mul_one]

/-- The matrix that permutes the tensor factors: its entry in row `b` and column `a` is `1` if
`b = a ∘ σ` and `0` otherwise. -/
def factorPerm (N : ℕ) {n : ℕ} (σ : Perm (Fin n)) :
    Matrix (Fin n → Fin N) (Fin n → Fin N) K :=
  fun b a => if b = a ∘ σ then 1 else 0

/-- The identity permutes nothing. -/
theorem factorPerm_one (N n : ℕ) : (factorPerm N (1 : Perm (Fin n)) : Matrix _ _ K) = 1 := by
  ext b a
  simp [factorPerm, Matrix.one_apply]

/-- The matrices that permute the tensor factors multiply as the permutations, in the opposite
order. -/
theorem factorPerm_mul (N : ℕ) {n : ℕ} (σ τ : Perm (Fin n)) :
    (factorPerm N σ : Matrix _ _ K) * factorPerm N τ = factorPerm N (τ * σ) := by
  ext b a
  simp only [Matrix.mul_apply, factorPerm]
  rw [Finset.sum_eq_single (a ∘ τ) (fun h _ hh => by simp [hh]) (by simp), if_pos rfl, mul_one]
  rfl

/-- The matrix of a letter, for the flip, permutes the two tensor factors of the letter. -/
theorem letterMatrix_scaledFlip_one (N : ℕ) {n : ℕ} (x : Fin (n - 1) × Bool) :
    letterMatrix (scaledFlip fun _ => (1 : K)) (scaledFlip fun _ => (1 : K)) n x =
      factorPerm N (Braid.BraidGroup.adjSwap n x.1) := by
  ext b a
  have hcond : (bif x.2 then (scaledFlip fun _ => (1 : K) : Matrix (Fin N × Fin N) _ K)
      else scaledFlip fun _ => (1 : K)) = scaledFlip fun _ => (1 : K) := by
    cases x.2 <;> rfl
  simp only [letterMatrix, hcond, factorPerm, scaledFlip]
  have key : ((∀ j : Fin n, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j) ∧
      b ⟨x.1.val, by omega⟩ = a ⟨x.1.val + 1, by omega⟩ ∧
      b ⟨x.1.val + 1, by omega⟩ = a ⟨x.1.val, by omega⟩) ↔
      b = a ∘ Braid.BraidGroup.adjSwap n x.1 := by
    rw [Braid.BraidGroup.adjSwap]
    constructor
    · rintro ⟨h1, h2, h3⟩
      funext j
      by_cases hj0 : j = ⟨x.1.val, by omega⟩
      · subst hj0
        simp [h2]
      · by_cases hj1 : j = ⟨x.1.val + 1, by omega⟩
        · subst hj1
          simp [h3]
        · rw [Function.comp_apply, swap_apply_of_ne_of_ne hj0 hj1]
          exact h1 j (fun h => hj0 (Fin.ext h)) (fun h => hj1 (Fin.ext h))
    · intro h
      subst h
      refine ⟨fun j h0 h1 => ?_, by simp, by simp⟩
      rw [Function.comp_apply, swap_apply_of_ne_of_ne (fun h => h0 (congrArg Fin.val h))
        (fun h => h1 (congrArg Fin.val h))]
  by_cases h : ∀ j : Fin n, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j
  · rw [if_pos h]
    by_cases h2 : b ⟨x.1.val, by omega⟩ = a ⟨x.1.val + 1, by omega⟩ ∧
        b ⟨x.1.val + 1, by omega⟩ = a ⟨x.1.val, by omega⟩
    · rw [if_pos h2, if_pos (key.1 ⟨h, h2⟩)]
    · rw [if_neg h2, if_neg fun h' => h2 (key.2 h').2]
  · rw [if_neg h, if_neg fun h' => h (key.2 h').1]

/-- The matrix of a word, for the flip, permutes the tensor factors by the inverse of the
permutation of the braid. -/
theorem wordMatrix_scaledFlip_one (N : ℕ) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    wordMatrix (scaledFlip fun _ => (1 : K)) (scaledFlip fun _ => (1 : K)) n w =
      factorPerm N (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [wordMatrix_nil, h1, map_one, map_one, inv_one, factorPerm_one]
  | cons x w ih =>
    rw [wordMatrix_cons, ih, letterMatrix_scaledFlip_one, factorPerm_mul, toPerm_mk_cons,
      mul_inv_rev, Braid.BraidGroup.adjSwap, swap_inv]

/-- The number of the labellings of `n` points by `N` colours that are invariant under a
permutation of the points is `N` to the number of cycles of the permutation. -/
theorem card_filter_comp_eq (N : ℕ) {n : ℕ} (σ : Perm (Fin n)) :
    (Finset.univ.filter fun f : Fin n → Fin N => f = f ∘ σ).card = N ^ Diagram.numCycles σ := by
  classical
  have e : {f : Fin n → Fin N // f = f ∘ σ} ≃ (Quotient (Perm.SameCycle.setoid σ) → Fin N) :=
    (Equiv.subtypeEquivRight fun f => by
      constructor
      · intro hf x y hxy
        obtain ⟨i, rfl⟩ := hxy
        change f x = f ((σ ^ i) x)
        have key : ∀ τ : Perm (Fin n), (∀ x, f x = f (τ x)) → ∀ x, f x = f (τ⁻¹ x) := by
          intro τ hτ x
          have := hτ (τ⁻¹ x)
          simpa using this.symm
        have hσ : ∀ x, f x = f (σ x) := fun x => congrFun hf x
        have hpow : ∀ k : ℕ, ∀ x, f x = f ((σ ^ k) x) := by
          intro k
          induction k with
          | zero => intro x; simp
          | succ k ih =>
            intro x
            rw [pow_succ, Perm.mul_apply, ← ih, ← hσ]
        rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
        · rw [zpow_natCast]
          exact hpow k x
        · rw [zpow_neg, zpow_natCast]
          exact key _ (hpow k) x
      · intro hf
        funext x
        exact hf ⟨1, by simp⟩).trans (Setoid.liftEquiv (Perm.SameCycle.setoid σ))
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Diagram.numCycles_eq_natCard, Nat.card_eq_fintype_card]

/-- **The invariants at `q = 1`.**  At `q = 1` the framed invariant of the closure of a braid
word is `N` to the number of cycles of the permutation of the braid, that is, to the number of
components of the closure. -/
theorem vectorFramedInvariant_one (ε : ℤˣ) (N : ℕ) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    vectorFramedInvariant ε N (1 : K) n w =
      (N : K) ^ Diagram.numCycles
        (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [vectorFramedInvariant, vectorBraiding_one,
    Matrix.inv_eq_right_inv (scaledFlip_mul_self _ fun a b => mul_one 1),
    wordMatrix_scaledFlip_one]
  simp only [one_zpow, Finset.prod_const_one, mul_one, factorPerm]
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_comp_eq, Diagram.numCycles_inv]
  simp

end Permutation

section Continuity

open Topology

/-- The weights of the invariant vector are continuous in `q` away from zero. -/
theorem continuousAt_vectorWeight (ε : ℤˣ) (N : ℕ) (i : Fin N) {q₀ : ℂ} (hq : q₀ ≠ 0) :
    ContinuousAt (fun q : ℂ => vectorWeight ε N q i) q₀ := by
  unfold vectorWeight
  split_ifs
  · exact continuousAt_const
  · exact continuousAt_const.mul (continuousAt_zpow₀ q₀ _ (Or.inl hq))

/-- The weights of the invariant vector are not zero. -/
theorem vectorWeight_ne_zero (ε : ℤˣ) (N : ℕ) (i : Fin N) {q : ℂ} (hq : q ≠ 0) :
    vectorWeight ε N q i ≠ 0 := by
  unfold vectorWeight
  split_ifs
  · exact one_ne_zero
  · refine mul_ne_zero ?_ (zpow_ne_zero _ hq)
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]

/-- The entries of the braiding of the vector representation are continuous in `q` away from
zero. -/
theorem continuousAt_vectorBraiding_apply (ε : ℤˣ) (N : ℕ) (cd ab : Fin N × Fin N) {q₀ : ℂ}
    (hq : q₀ ≠ 0) : ContinuousAt (fun q : ℂ => vectorBraiding ε N q cd ab) q₀ := by
  have hid : ContinuousAt (fun q : ℂ => q) q₀ := continuousAt_id
  have hinv : ContinuousAt (fun q : ℂ => q⁻¹) q₀ := continuousAt_inv₀ hq
  unfold vectorBraiding
  refine ContinuousAt.sub (ContinuousAt.add ?_ ?_) ?_
  · split_ifs
    all_goals first | exact continuousAt_const | exact hid | exact hinv
  · split_ifs
    · exact hid.sub hinv
    · exact continuousAt_const
  · split_ifs
    · exact (hid.sub hinv).mul ((continuousAt_vectorWeight ε N _ hq).div
        (continuousAt_vectorWeight ε N _ hq) (vectorWeight_ne_zero ε N _ hq))
    · exact continuousAt_const

/-- The braiding of the vector representation is continuous in `q` away from zero. -/
theorem continuousAt_vectorBraiding (ε : ℤˣ) (N : ℕ) {q₀ : ℂ} (hq : q₀ ≠ 0) :
    ContinuousAt (fun q : ℂ => vectorBraiding ε N q) q₀ :=
  continuousAt_pi.2 fun cd => continuousAt_pi.2 fun ab =>
    continuousAt_vectorBraiding_apply ε N cd ab hq

/-- The inverse of the braiding of the vector representation is continuous in `q` at every
non-zero `q` at which the braiding is invertible. -/
theorem continuousAt_vectorBraiding_inv (ε : ℤˣ) (N : ℕ) {q₀ : ℂ} (hq : q₀ ≠ 0)
    (hdet : (vectorBraiding ε N q₀).det ≠ 0) :
    ContinuousAt (fun q : ℂ => (vectorBraiding ε N q)⁻¹) q₀ := by
  have h1 : ContinuousAt Ring.inverse (vectorBraiding ε N q₀).det := by
    have : (Ring.inverse : ℂ → ℂ) = fun x => x⁻¹ := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [this]
    exact continuousAt_inv₀ hdet
  exact ContinuousAt.comp (f := fun q : ℂ => vectorBraiding ε N q)
    (g := fun A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ => A⁻¹)
    (continuousAt_matrix_inv _ h1) (continuousAt_vectorBraiding ε N hq)

/-- The matrix of a letter depends continuously on the two matrices. -/
theorem continuousAt_letterMatrix {N : ℕ} {X : Type*} [TopologicalSpace X]
    {R R' : X → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ} {x₀ : X} (hR : ContinuousAt R x₀)
    (hR' : ContinuousAt R' x₀) (m : ℕ) (l : Fin (m - 1) × Bool) :
    ContinuousAt (fun x => letterMatrix (R x) (R' x) m l) x₀ := by
  refine continuousAt_pi.2 fun b => continuousAt_pi.2 fun a => ?_
  unfold letterMatrix
  split_ifs
  · cases l.2
    · exact (continuousAt_pi.1 ((continuousAt_pi.1 hR') _)) _
    · exact (continuousAt_pi.1 ((continuousAt_pi.1 hR) _)) _
  · exact continuousAt_const

/-- The matrix of a word depends continuously on the two matrices. -/
theorem continuousAt_wordMatrix {N : ℕ} {X : Type*} [TopologicalSpace X]
    {R R' : X → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ} {x₀ : X} (hR : ContinuousAt R x₀)
    (hR' : ContinuousAt R' x₀) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    ContinuousAt (fun x => wordMatrix (R x) (R' x) m w) x₀ := by
  induction w with
  | nil =>
    simp only [wordMatrix_nil]
    exact continuousAt_const
  | cons l w ih =>
    simp only [wordMatrix_cons]
    exact (continuousAt_letterMatrix hR hR' m l).mul ih

/-- **The framed invariant is continuous in `q`** at every non-zero `q` at which the braiding
is invertible. -/
theorem continuousAt_vectorFramedInvariant (ε : ℤˣ) (N : ℕ) {q₀ : ℂ} (hq : q₀ ≠ 0)
    (hdet : (vectorBraiding ε N q₀).det ≠ 0) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    ContinuousAt (fun q : ℂ => vectorFramedInvariant ε N q m w) q₀ := by
  unfold vectorFramedInvariant
  refine tendsto_finsetSum _ fun f _ => ?_
  refine ContinuousAt.mul ?_ ?_
  · exact (continuousAt_pi.1 ((continuousAt_pi.1 (continuousAt_wordMatrix
      (continuousAt_vectorBraiding ε N hq) (continuousAt_vectorBraiding_inv ε N hq hdet) m w))
        f)) f
  · exact tendsto_finsetProd _ fun j _ => continuousAt_zpow₀ q₀ _ (Or.inl hq)

/-- The invariant `Q_N` is continuous in `q` at `q = 1` and at `q = -1`. -/
theorem continuousAt_orthogonalInvariant (N : ℕ) {q₀ : ℂ} (hq : q₀ ^ 2 = 1) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    ContinuousAt (fun q : ℂ => orthogonalInvariant N q m w) q₀ := by
  have hq0 : q₀ ≠ 0 := by
    rintro rfl
    simp at hq
  have hdet : (vectorBraiding 1 N q₀).det ≠ 0 := by
    have h1 : vectorBraiding 1 N q₀ * vectorBraiding 1 N q₀ = 1 := by
      have h2 : (q₀ - 1) * (q₀ + 1) = 0 := by linear_combination hq
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [sub_eq_zero.1 h3]
        exact vectorBraiding_one_mul_self 1 N
      · rw [eq_neg_of_add_eq_zero_left h3]
        exact vectorBraiding_neg_one_mul_self 1 N
    exact (Matrix.isUnit_det_of_right_inverse h1).ne_zero
  unfold orthogonalInvariant
  exact (continuousAt_zpow₀ q₀ _ (Or.inl hq0)).mul
    (continuousAt_vectorFramedInvariant 1 N hq0 hdet m w)

/-- Two functions that are continuous at a point and agree near it, except perhaps at the point,
agree at the point. -/
theorem eq_of_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {q₀ : ℂ} (hf : ContinuousAt f q₀)
    (hg : ContinuousAt g q₀) (h : ∀ᶠ q in 𝓝[≠] q₀, f q = g q) : f q₀ = g q₀ :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ h => h.symm))

/-- Near a square root of `1`, every other complex number is non-zero and not a square root of
`1`. -/
theorem eventually_nhdsNE_sq_ne_one {q₀ : ℂ} (hq : q₀ ^ 2 = 1) :
    ∀ᶠ q in 𝓝[≠] q₀, q ≠ 0 ∧ q ^ 2 - 1 ≠ 0 := by
  have hq0 : q₀ ≠ 0 := by
    rintro rfl
    simp at hq
  have hneg : q₀ ≠ -q₀ := by
    intro h
    apply hq0
    have h2 : (2 : ℂ) * q₀ = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h1 : ∀ᶠ q in 𝓝[≠] q₀, q ≠ 0 :=
    (continuousAt_id.eventually_ne hq0).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ q in 𝓝[≠] q₀, q ≠ -q₀ :=
    (continuousAt_id.eventually_ne hneg).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ q in 𝓝[≠] q₀, q ≠ q₀ := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  refine ⟨hq1, fun h => ?_⟩
  have h4 : (q - q₀) * (q + q₀) = 0 := by linear_combination h - hq
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact hq3 (sub_eq_zero.1 h5)
  · exact hq2 (eq_neg_of_add_eq_zero_left h5)

end Continuity

section Density

open LaurentPolynomial

/-- A Laurent polynomial that vanishes after multiplication by a power of the variable is
zero. -/
theorem laurent_eq_zero_of_mul_T {R : Type*} [CommRing R] (p : R[T;T⁻¹]) (n : ℕ)
    (h : p * T n = 0) : p = 0 := by
  have h1 : p = p * T n * T (-(n : ℤ)) := by
    rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  rw [h1, h, zero_mul]

/-- If a Laurent polynomial `p` over `R`, cleared of denominators as the polynomial `p'`,
vanishes under a homomorphism `φ` to the complex numbers at infinitely many points, then the
image of `p'` under `φ` is zero. -/
theorem polynomial_map_eq_zero_of_infinite {R : Type*} [CommRing R] (φ : R →+* ℂ)
    {p : R[T;T⁻¹]} {n : ℕ} {p' : Polynomial R} (hp : Polynomial.toLaurent p' = p * T n)
    {S : Set ℂˣ} (hS : S.Infinite) (h : ∀ x ∈ S, eval₂ φ x p = 0) : p'.map φ = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _
    ((hS.image Units.val_injective.injOn).mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  change Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← eval₂_toLaurent, hp, map_mul, h x hx, zero_mul]

/-- A Laurent polynomial with integer coefficients that vanishes at infinitely many complex
numbers is zero. -/
theorem laurent_eq_zero_of_infinite {p : ℤ[T;T⁻¹]} {S : Set ℂˣ} (hS : S.Infinite)
    (h : ∀ x ∈ S, eval₂ (Int.castRingHom ℂ) x p = 0) : p = 0 := by
  obtain ⟨n, p', hp⟩ := p.exists_T_pow
  have h1 := polynomial_map_eq_zero_of_infinite (Int.castRingHom ℂ) hp hS h
  have h2 : p' = 0 :=
    Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (by rw [h1, Polynomial.map_zero])
  rw [h2, Polynomial.toLaurent, map_zero] at hp
  exact laurent_eq_zero_of_mul_T p n hp.symm

/-- A Laurent polynomial in two variables with integer coefficients is zero as soon as it
vanishes at the points `(a, z)` for infinitely many `z` and, for each of them, infinitely many
`a`. -/
theorem laurent_eq_zero_of_infinite_of_infinite {G : ℤ[T;T⁻¹][T;T⁻¹]} {Z : Set ℂˣ}
    (hZ : Z.Infinite) (A : ℂˣ → Set ℂˣ) (hA : ∀ z ∈ Z, (A z).Infinite)
    (h : ∀ z ∈ Z, ∀ a ∈ A z, eval₂ (eval₂ (Int.castRingHom ℂ) z) a G = 0) : G = 0 := by
  obtain ⟨n, G', hG⟩ := G.exists_T_pow
  have h1 : G' = 0 := by
    ext k : 1
    rw [Polynomial.coeff_zero]
    refine laurent_eq_zero_of_infinite hZ fun z hz => ?_
    have h2 := polynomial_map_eq_zero_of_infinite (eval₂ (Int.castRingHom ℂ) z) hG (hA z hz)
      (h z hz)
    have h3 := congrArg (fun P => Polynomial.coeff P k) h2
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using h3
  rw [h1, Polynomial.toLaurent, map_zero] at hG
  exact laurent_eq_zero_of_mul_T G n hG.symm

/-- **The points of the orthogonal series are dense for Laurent polynomials.**  Two Laurent
polynomials in `a` and `z` with integer coefficients are equal as soon as they take the same
values at `a = i q ^ (N - 1)`, `z = -i (q - q⁻¹)` for all `N ≥ 3` and all real `q > 1`. -/
theorem laurent_eq_of_forall_eval₂_eq {G G' : ℤ[T;T⁻¹][T;T⁻¹]}
    (h : ∀ (N : ℕ) (q : ℝ) (a z : ℂˣ), 3 ≤ N → 1 < q →
      (a : ℂ) = Complex.I * (q : ℂ) ^ (N - 1) →
      (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹) →
      eval₂ (eval₂ (Int.castRingHom ℂ) z) a G = eval₂ (eval₂ (Int.castRingHom ℂ) z) a G') :
    G = G' := by
  rw [← sub_eq_zero]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hzne : ∀ q : ℝ, 1 < q → -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹) ≠ 0 := by
    intro q hq
    refine mul_ne_zero (neg_ne_zero.2 hI) ?_
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub]
    have h1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    exact Complex.ofReal_ne_zero.2 (by linarith)
  let Z : Set ℂˣ := {z | ∃ q : ℝ, 1 < q ∧ (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)}
  have hZ : Z.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => Units.mk0 _ (hzne ((k : ℝ) + 2) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith))) ?_ fun k => ⟨(k : ℝ) + 2, by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith, rfl⟩
    intro k l hkl
    have h1 := congrArg Units.val hkl
    simp only [Units.val_mk0] at h1
    have h2 := mul_left_cancel₀ (neg_ne_zero.2 hI) h1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
      at h2
    have h3 : ((k : ℝ) + 2) - ((k : ℝ) + 2)⁻¹ = ((l : ℝ) + 2) - ((l : ℝ) + 2)⁻¹ :=
      Complex.ofReal_injective h2
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hl : (0 : ℝ) < (l : ℝ) + 2 := by
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      linarith
    have h4 : ((k : ℝ) - l) * (1 + (((k : ℝ) + 2) * ((l : ℝ) + 2))⁻¹) = 0 := by
      field_simp
      field_simp at h3
      linarith
    have h5 : (1 : ℝ) + (((k : ℝ) + 2) * ((l : ℝ) + 2))⁻¹ ≠ 0 := by
      have : (0 : ℝ) < (((k : ℝ) + 2) * ((l : ℝ) + 2))⁻¹ := inv_pos.2 (mul_pos hk hl)
      linarith
    have h6 : (k : ℝ) - l = 0 := (mul_eq_zero.1 h4).resolve_right h5
    exact_mod_cast sub_eq_zero.1 h6
  let A : ℂˣ → Set ℂˣ := fun z => {a | ∃ (N : ℕ) (q : ℝ), 3 ≤ N ∧ 1 < q ∧
    (a : ℂ) = Complex.I * (q : ℂ) ^ (N - 1) ∧ (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)}
  have hA : ∀ z ∈ Z, (A z).Infinite := by
    rintro z ⟨q, hq, hz⟩
    have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => Units.mk0 (Complex.I * (q : ℂ) ^ (k + 2)) (mul_ne_zero hI
        (pow_ne_zero _ hq0))) ?_ fun k => ⟨k + 3, q, by omega, hq, rfl, hz⟩
    intro k l hkl
    have h1 := congrArg Units.val hkl
    simp only [Units.val_mk0] at h1
    have h2 := mul_left_cancel₀ hI h1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at h2
    have h3 : q ^ (k + 2) = q ^ (l + 2) := Complex.ofReal_injective h2
    have h4 := pow_right_injective₀ (by linarith : (0 : ℝ) < q) (by linarith : q ≠ 1) h3
    omega
  refine laurent_eq_zero_of_infinite_of_infinite hZ A hA ?_
  rintro z - a ⟨N, q, hN, hq, ha, hz⟩
  rw [map_sub, h N q a z hN hq ha hz, sub_self]

end Density

section Assembly

open scoped Manifold

open LaurentPolynomial Topology

/-- A permutation of the empty set of strands has no cycle. -/
theorem numCycles_fin_zero (σ : Equiv.Perm (Fin 0)) : Diagram.numCycles σ = 0 := by
  rw [Diagram.numCycles_eq_natCard]
  exact Nat.card_of_isEmpty

/-- A closure of the braid of a word is presented by the closure diagram of a word of the same
braid, and the permutation of the braid has as many cycles as the link has components. -/
theorem exists_word_isDiagramOf {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    ∃ w' : List (Fin (n - 1) × Bool),
      Braid.BraidGroup.mk n (FreeGroup.mk w') = Braid.BraidGroup.mk n (FreeGroup.mk w) ∧
      (Braid.closureDiagram w').IsDiagramOf (Braid.closureOrientation w') L ∧
      Diagram.numCycles
        (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w'))) = m := by
  obtain ⟨w', hw', hd⟩ := h.exists_isDiagramOf
  refine ⟨w', hw', hd, ?_⟩
  rw [← Braid.numComponents_closureDiagram]
  exact hd.numComponents_eq

/-- Every link in `ℝ³` is a closure of the braid of a word. -/
theorem exists_word_isClosure {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  obtain ⟨g, rfl⟩ := Braid.BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  exact ⟨n, w, hβ.of_isotopic h01.symm⟩

/-- The twist parameter of the orthogonal series is `q ^ (N - 1)`. -/
theorem vectorTwist_one (N : ℕ) (hN : 1 ≤ N) (q : ℂ) : vectorTwist 1 N q = q ^ (N - 1) := by
  unfold vectorTwist
  rw [Units.val_one, Int.cast_one, one_mul, ← zpow_natCast, Nat.cast_sub hN, Nat.cast_one]

/-- **The quantum invariant of `so_N` on a closed braid.**  For `a = i q ^ (N - 1)` and
`z = -i (q - q⁻¹)`, the invariant `Q_N` of a braid word `w` on `n + 1` strands is the quantum
dimension times `(-1) ^ (c + 1) a ^ (-e) Λ (D)`, where `Λ` is any function on diagrams with the
properties of Kauffman's invariant of regular isotopy, `D` is the closure diagram of `w`, `e` is
the exponent sum of `w`, and `c` is the number of cycles of the permutation of the braid. -/
theorem orthogonalInvariant_eq_of_isKauffmanLambda (N : ℕ) (hN : 1 ≤ N) (q : ℂ) (hq : q ≠ 0)
    (hz : q ^ 2 - 1 ≠ 0) (a z : ℂˣ) (ha : (a : ℂ) = Complex.I * q ^ (N - 1))
    (hz' : (z : ℂ) = -Complex.I * (q - q⁻¹)) {Λ : Diagram.PD → ℂ}
    (hΛ : LinkPoly.IsKauffmanLambda a (z : ℂ) Λ) (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    orthogonalInvariant N q (n + 1) w =
      (1 + (q ^ (N - 1) - (q ^ (N - 1))⁻¹) / (q - q⁻¹)) *
        ((-1) ^ (Diagram.numCycles (Braid.BraidGroup.toPerm (n + 1)
            (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) + 1) *
          (((a ^ (-wordExponent w) : ℂˣ) : ℂ) * Λ (Braid.closureDiagram w))) := by
  have hI : (-Complex.I) * (-Complex.I) = -1 := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have htw : vectorTwist 1 N q = q ^ (N - 1) := vectorTwist_one N hN q
  have hloop : vectorLoop 1 N q = 1 + (q ^ (N - 1) - (q ^ (N - 1))⁻¹) / (q - q⁻¹) := by
    unfold vectorLoop
    rw [htw]
  rw [← hloop]
  by_cases hL : vectorLoop 1 N q = 0
  · rw [hL, zero_mul, orthogonalInvariant,
      vectorFramedInvariant_eq_zero 1 N q hq hz (Or.inl rfl) (-Complex.I) hI hL, mul_zero]
  · have ha' : (a : ℂ) = -(-Complex.I * vectorTwist 1 N q) := by
      rw [htw, ha]
      ring
    have h1 := apply_closureDiagram_eq_vectorFramedInvariant 1 N q hq hz (Or.inl rfl)
      (-Complex.I) hI hL a z ha' hz'
      (fun hδ => BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda hδ hΛ) n w
    have hpar : (-1 : ℂ) ^ wordExponent w =
        (-1) ^ (n + 1 + Diagram.numCycles (Braid.BraidGroup.toPerm (n + 1)
          (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) := neg_one_zpow_wordExponent w
    have haz : ((a ^ (-wordExponent w) : ℂˣ) : ℂ) =
        Complex.I ^ (-wordExponent w) * q ^ (-(((N : ℤ) - 1) * wordExponent w)) := by
      rw [Units.val_zpow_eq_zpow_val, ha, mul_zpow, ← zpow_natCast q (N - 1), ← zpow_mul,
        Nat.cast_sub hN, Nat.cast_one]
      congr 2
      ring
    have hnI : (-Complex.I) ^ wordExponent w =
        (-1) ^ wordExponent w * Complex.I ^ wordExponent w := by
      rw [← neg_one_mul, mul_zpow]
    have hII : Complex.I ^ (-wordExponent w) * Complex.I ^ wordExponent w = 1 := by
      rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero]
    generalize Diagram.numCycles (Braid.BraidGroup.toPerm (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) = c at hpar ⊢
    have hsign : (-1 : ℂ) ^ (c + 1) * (-1) ^ n * (-1) ^ (n + 1 + c) = 1 := by
      rw [← pow_add, ← pow_add, show c + 1 + n + (n + 1 + c) = 2 * (c + n + 1) by ring, pow_mul]
      norm_num
    rw [orthogonalInvariant, h1, haz, hnI, hpar, Units.val_one, Int.cast_one, one_pow, one_mul]
    have hLL : vectorLoop 1 N q * (vectorLoop 1 N q)⁻¹ = 1 := mul_inv_cancel₀ hL
    generalize vectorFramedInvariant 1 N q (n + 1) w = V
    generalize Complex.I ^ (-wordExponent w) = x at hII ⊢
    generalize Complex.I ^ wordExponent w = y at hII ⊢
    generalize (vectorLoop 1 N q)⁻¹ = l' at hLL ⊢
    generalize q ^ (-(((N : ℤ) - 1) * wordExponent w)) = p
    linear_combination (-(p * V) * (x * y)) * hLL - (p * V) * hII -
      (p * V) * (vectorLoop 1 N q * l') * (x * y) * hsign

/-- A unit `z = -i (q - q⁻¹)` forces `q ^ 2 ≠ 1`. -/
theorem sq_sub_one_ne_zero_of_unit (q z : ℂˣ)
    (hz : (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)) : (q : ℂ) ^ 2 - 1 ≠ 0 := by
  intro h0
  apply z.ne_zero
  have h1 : (q : ℂ) - (q : ℂ)⁻¹ = ((q : ℂ) ^ 2 - 1) * (q : ℂ)⁻¹ := by
    have := q.ne_zero
    field_simp
  rw [hz, h1, h0, zero_mul, mul_zero]

/-- **The quantum invariant of `so_N` and the Kauffman polynomial.**  Let `F` be a function on
oriented diagrams with the properties of the Kauffman polynomial in the variables `a` and `z`.
For `a = i q ^ (N - 1)` and `z = -i (q - q⁻¹)`, the invariant `Q_N` of a braid word whose closure
is a link `L` with `m ≥ 1` components is the quantum dimension times `(-1) ^ (m + 1)` times the
value of `F` on any diagram of `L`. -/
theorem orthogonalInvariant_eq_of_isKauffmanF
    {F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]}
    (hF : LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F) (N : ℕ) (q a z : ℂˣ) (hN : 1 ≤ N)
    (ha : (a : ℂ) = Complex.I * (q : ℂ) ^ (N - 1))
    (hz : (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹))
    {m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {P : Diagram.PD} {o : P.Orientation} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hm : 1 ≤ m) (hP : P.IsDiagramOf o L)
    (hcl : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    orthogonalInvariant N (q : ℂ) n w =
      (1 + ((q : ℂ) ^ (N - 1) - ((q : ℂ) ^ (N - 1))⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) *
        ((-1) ^ (m + 1) * eval₂ (eval₂ (Int.castRingHom ℂ) z) a (F ⟨P, o⟩)) := by
  have hF' := hF
  obtain ⟨Λ₀, hΛ₀, hFΛ⟩ := LinkPoly.isKauffmanF_iff.1 hF
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hq2 : (q : ℂ) ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_unit q z hz
  obtain ⟨w', hw', hd, hc⟩ := exists_word_isDiagramOf hcl
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases n with _ | k
    · rw [numCycles_fin_zero] at hc
      omega
    · exact ⟨k, rfl⟩
  have hQ : orthogonalInvariant N (q : ℂ) (k + 1) w =
      orthogonalInvariant N (q : ℂ) (k + 1) w' := by
    rw [orthogonalInvariant_eq_invariant N (q : ℂ) hq0 hq2,
      orthogonalInvariant_eq_invariant N (q : ℂ) hq0 hq2, hw']
  have hchain : F ⟨P, o⟩ = F ⟨Braid.closureDiagram w', Braid.closureOrientation w'⟩ :=
    hF'.eq_of_planarChain (hP.planarChain hd)
  have hu : Units.map ((eval₂ (eval₂ (Int.castRingHom ℂ) z) a : ℤ[T;T⁻¹][T;T⁻¹] →+* ℂ) :
      ℤ[T;T⁻¹][T;T⁻¹] →* ℂ) (isUnit_T 1).unit = a := by
    ext
    rw [Units.coe_map]
    change eval₂ (eval₂ (Int.castRingHom ℂ) z) a (T 1) = a
    rw [eval₂_T, zpow_one]
  have hzz : eval₂ (eval₂ (Int.castRingHom ℂ) z) a (C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]) = (z : ℂ) := by
    rw [eval₂_C, eval₂_T, zpow_one]
  have hΛ : LinkPoly.IsKauffmanLambda a (z : ℂ)
      (fun D => eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ₀ D)) := by
    have h1 := hΛ₀.map (eval₂ (eval₂ (Int.castRingHom ℂ) z) a)
    rwa [hu, hzz] at h1
  rw [hQ, orthogonalInvariant_eq_of_isKauffmanLambda N hN q hq0 hq2 a z ha hz hΛ k w', hc, hchain,
    hFΛ _ _, map_mul, Braid.writhe_closureOrientation,
    ← wordExponent_eq_toAdd_exponentSum]
  congr 3
  have h1 : Units.map ((eval₂ (eval₂ (Int.castRingHom ℂ) z) a : ℤ[T;T⁻¹][T;T⁻¹] →+* ℂ) :
      ℤ[T;T⁻¹][T;T⁻¹] →* ℂ) ((isUnit_T 1).unit ^ (-wordExponent w')) =
        a ^ (-wordExponent w') := by
    rw [map_zpow, hu]
  rw [← h1]
  rfl

/-- The permutation of a braid whose closure is a link with `m` components has `m` cycles. -/
theorem numCycles_toPerm_of_isClosure {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    Diagram.numCycles
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = m := by
  obtain ⟨w', hw', -, hc⟩ := exists_word_isDiagramOf h
  rw [← hw']
  exact hc

/-- The invariant `Q_N` at `q = 1` is `N` to the number of cycles of the permutation of the
braid. -/
theorem orthogonalInvariant_one (N : ℕ) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    orthogonalInvariant N (1 : ℂ) n w =
      (N : ℂ) ^ Diagram.numCycles
        (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [orthogonalInvariant, one_zpow, one_mul, vectorFramedInvariant_one]

/-- The quantum dimension of the orthogonal series is not zero at real `q > 1`. -/
theorem one_add_div_ne_zero_of_one_lt (N : ℕ) (q : ℝ) (hq : 1 < q) :
    (1 + ((q : ℂ) ^ (N - 1) - ((q : ℂ) ^ (N - 1))⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) ≠ 0 := by
  have h1 : (1 + ((q : ℂ) ^ (N - 1) - ((q : ℂ) ^ (N - 1))⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) =
      ((1 + (q ^ (N - 1) - (q ^ (N - 1))⁻¹) / (q - q⁻¹) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h1]
  refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
  have hx : 1 ≤ q ^ (N - 1) := one_le_pow₀ hq.le
  have hx' : (q ^ (N - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hq' : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have h2 : 0 ≤ (q ^ (N - 1) - (q ^ (N - 1))⁻¹) / (q - q⁻¹) :=
    div_nonneg (by linarith) (by linarith)
  linarith

/-- For `q ≠ 0` with `q ^ 2 ≠ 1` the numbers `i q ^ (N - 1)` and `-i (q - q⁻¹)` are not zero. -/
theorem parameters_ne_zero (N : ℕ) {x : ℂ} (hx : x ≠ 0) (hx2 : x ^ 2 - 1 ≠ 0) :
    Complex.I * x ^ (N - 1) ≠ 0 ∧ -Complex.I * (x - x⁻¹) ≠ 0 := by
  refine ⟨mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ hx),
    mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) ?_⟩
  intro h0
  apply hx2
  have h1 : x ^ 2 - 1 = x * (x - x⁻¹) := by
    field_simp
  rw [h1, h0, mul_zero]

/-- **The Kauffman polynomial and the quantum invariants of the orthogonal Lie algebras**, for
every function on oriented diagrams with the defining properties of the Kauffman polynomial:
the quantum invariant of `so_N` is the quantum dimension times its Dubrovnik form at
`a = q ^ (N - 1)`, `z = q - q⁻¹`, and two links with at least one component have the same
value of the function if and only if they have the same invariants for all `N ≥ 3`. -/
theorem orthogonalInvariant_eq_kauffman_of
    {F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]}
    (hF : LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F) :
    (∀ (N : ℕ) (q a z : ℂˣ), 3 ≤ N → (a : ℂ) = Complex.I * (q : ℂ) ^ (N - 1) →
      (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹) →
      ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (P : Diagram.PD) (o : P.Orientation) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        1 ≤ m → P.IsDiagramOf o L →
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
        orthogonalInvariant N (q : ℂ) n w =
          (1 + ((q : ℂ) ^ (N - 1) - ((q : ℂ) ^ (N - 1))⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) *
            ((-1) ^ (m + 1) * eval₂ (eval₂ (Int.castRingHom ℂ) z) a (F ⟨P, o⟩))) ∧
    ∀ (m m' : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m')
      (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
      1 ≤ m → 1 ≤ m' → P.IsDiagramOf o L → P'.IsDiagramOf o' L' →
      (F ⟨P, o⟩ = F ⟨P', o'⟩ ↔
        ∀ (N : ℕ) (q : ℂˣ) (n n' : ℕ) (w : List (Fin (n - 1) × Bool))
          (w' : List (Fin (n' - 1) × Bool)), 3 ≤ N →
          Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
          Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L' →
          orthogonalInvariant N (q : ℂ) n w = orthogonalInvariant N (q : ℂ) n' w') := by
  refine ⟨?_, ?_⟩
  · intro N q a z hN ha hz m L P o n w hm hP hcl
    exact orthogonalInvariant_eq_of_isKauffmanF hF N q a z (by omega) ha hz hm hP hcl
  · intro m m' L L' P P' o o' hm hm' hP hP'
    constructor
    · intro hFF N q n n' w w' hN hcl hcl'
      have hmm : m = m' := by
        have hev : ∀ᶠ x in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ (m + 1) * orthogonalInvariant 3 x n w =
            (-1) ^ (m' + 1) * orthogonalInvariant 3 x n' w' := by
          refine (eventually_nhdsNE_sq_ne_one (q₀ := 1) (one_pow 2)).mono fun x hx => ?_
          obtain ⟨ha0, hz0⟩ := parameters_ne_zero 3 hx.1 hx.2
          have e1 := orthogonalInvariant_eq_of_isKauffmanF hF 3 (Units.mk0 x hx.1)
            (Units.mk0 _ ha0) (Units.mk0 _ hz0) (by omega) rfl rfl hm hP hcl
          have e2 := orthogonalInvariant_eq_of_isKauffmanF hF 3 (Units.mk0 x hx.1)
            (Units.mk0 _ ha0) (Units.mk0 _ hz0) (by omega) rfl rfl hm' hP' hcl'
          simp only [Units.val_mk0] at e1 e2
          rw [e1, e2, hFF]
          have s1 : (-1 : ℂ) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by
            rw [← mul_pow]
            norm_num
          have s2 : (-1 : ℂ) ^ (m' + 1) * (-1) ^ (m' + 1) = 1 := by
            rw [← mul_pow]
            norm_num
          generalize (1 + (x ^ (3 - 1) - (x ^ (3 - 1))⁻¹) / (x - x⁻¹)) = l
          generalize (eval₂ (eval₂ (Int.castRingHom ℂ) (Units.mk0 _ hz0)) (Units.mk0 _ ha0))
            (F ⟨P', o'⟩) = E
          linear_combination (l * E) * s1 - (l * E) * s2
        have h1 : (-1 : ℂ) ^ (m + 1) * orthogonalInvariant 3 1 n w =
            (-1) ^ (m' + 1) * orthogonalInvariant 3 1 n' w' :=
          eq_of_eventuallyEq_nhdsNE
            (f := fun x => (-1 : ℂ) ^ (m + 1) * orthogonalInvariant 3 x n w)
            (g := fun x => (-1 : ℂ) ^ (m' + 1) * orthogonalInvariant 3 x n' w')
            (continuousAt_const.mul (continuousAt_orthogonalInvariant 3 (one_pow 2) n w))
            (continuousAt_const.mul (continuousAt_orthogonalInvariant 3 (one_pow 2) n' w')) hev
        rw [orthogonalInvariant_one, orthogonalInvariant_one, numCycles_toPerm_of_isClosure hcl,
          numCycles_toPerm_of_isClosure hcl'] at h1
        have h2 := congrArg norm h1
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_neg, norm_one,
          one_pow, one_pow, one_mul, one_mul] at h2
        have h3 : ‖((3 : ℕ) : ℂ)‖ = 3 := by simp
        rw [h3] at h2
        exact pow_right_injective₀ (by norm_num) (by norm_num) h2
      subst hmm
      have key : ∀ x : ℂ, x ≠ 0 → x ^ 2 - 1 ≠ 0 →
          orthogonalInvariant N x n w = orthogonalInvariant N x n' w' := by
        intro x hx hx2
        obtain ⟨ha0, hz0⟩ := parameters_ne_zero N hx hx2
        have e1 := orthogonalInvariant_eq_of_isKauffmanF hF N (Units.mk0 x hx) (Units.mk0 _ ha0)
          (Units.mk0 _ hz0) (by omega) rfl rfl hm hP hcl
        have e2 := orthogonalInvariant_eq_of_isKauffmanF hF N (Units.mk0 x hx) (Units.mk0 _ ha0)
          (Units.mk0 _ hz0) (by omega) rfl rfl hm hP' hcl'
        simp only [Units.val_mk0] at e1 e2
        rw [e1, e2, hFF]
      by_cases hq2 : (q : ℂ) ^ 2 - 1 = 0
      · have hq1 : (q : ℂ) ^ 2 = 1 := by linear_combination hq2
        exact eq_of_eventuallyEq_nhdsNE (continuousAt_orthogonalInvariant N hq1 n w)
          (continuousAt_orthogonalInvariant N hq1 n' w')
          ((eventually_nhdsNE_sq_ne_one hq1).mono fun x hx => key x hx.1 hx.2)
      · exact key q q.ne_zero hq2
    · intro hQ
      obtain ⟨n, w, hcl⟩ := exists_word_isClosure L
      obtain ⟨n', w', hcl'⟩ := exists_word_isClosure L'
      have hmm : m = m' := by
        have h1 := hQ 3 1 n n' w w' le_rfl hcl hcl'
        rw [Units.val_one, orthogonalInvariant_one, orthogonalInvariant_one,
          numCycles_toPerm_of_isClosure hcl, numCycles_toPerm_of_isClosure hcl'] at h1
        have h2 : ((3 ^ m : ℕ) : ℂ) = ((3 ^ m' : ℕ) : ℂ) := by
          push_cast
          exact h1
        exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Nat.cast_injective h2)
      subst hmm
      refine laurent_eq_of_forall_eval₂_eq fun N q a z hN hq ha hz => ?_
      have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      have h1 := hQ N (Units.mk0 (q : ℂ) hq0) n n' w w' hN hcl hcl'
      rw [orthogonalInvariant_eq_of_isKauffmanF hF N (Units.mk0 (q : ℂ) hq0) a z (by omega) ha hz
          hm hP hcl,
        orthogonalInvariant_eq_of_isKauffmanF hF N (Units.mk0 (q : ℂ) hq0) a z (by omega) ha hz
          hm hP' hcl'] at h1
      have h2 := mul_left_cancel₀ (one_add_div_ne_zero_of_one_lt N q hq) h1
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2

end Assembly

section Dubrovnik

open scoped Manifold

open LaurentPolynomial

/-- **The twisting unit of a closed braid.**  On the closure diagram of a braid word the unit
that turns the Dubrovnik form into Kauffman's invariant is `(-1) ^ (c + 1) i ^ e`, where `c` is
the number of cycles of the permutation of the braid and `e` is the exponent sum of the word. -/
theorem twistUnit_closureDiagram {R : Type*} [CommRing R] {i : Rˣ} (hi : (i : R) * i = -1)
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    LinkPoly.twistUnit i (Braid.closureDiagram w) =
      (-1) ^ (Diagram.numCycles (Braid.BraidGroup.toPerm n
        (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 1) * i ^ wordExponent w := by
  rw [LinkPoly.twistUnit_eq hi (Braid.isPlanar_closureDiagram w) (Braid.closureOrientation w),
    Braid.numComponents_closureDiagram, wordExponent_eq_toAdd_exponentSum,
    ← Braid.writhe_closureOrientation, LinkPoly.writhe_eq_sub, zpow_sub, zpow_natCast,
    zpow_natCast, inv_pow, mul_assoc]

/-- **The framed invariant of a closed braid and the Dubrovnik form.**  Let `Λ` be a function on
diagrams with the properties of the Dubrovnik form of Kauffman's invariant of regular isotopy,
with parameters the twist `ε q ^ (N - ε)` of the vector representation and `q - q⁻¹`.  Then the
framed invariant of a braid word on `n + 1` strands is `ε ^ (n + 1)` times the loop value of the
vector representation times the value of `Λ` on the closure diagram of the word. -/
theorem vectorFramedInvariant_eq_of_isDubrovnik (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0)
    (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) (a z : ℂˣ) (ha : (a : ℂ) = vectorTwist ε N q)
    (hz' : (z : ℂ) = q - q⁻¹) {Λ : Diagram.PD → ℂ} (hΛ : LinkPoly.IsDubrovnik a (z : ℂ) Λ)
    (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    vectorFramedInvariant ε N q (n + 1) w =
      ((ε : ℤ) : ℂ) ^ (n + 1) * vectorLoop ε N q * Λ (Braid.closureDiagram w) := by
  by_cases hL : vectorLoop ε N q = 0
  · rw [hL, mul_zero, zero_mul]
    exact vectorFramedInvariant_eq_zero ε N q hq hz h Complex.I Complex.I_mul_I hL n w
  · have hθ : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) *
        (Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) = -1 := Complex.I_mul_I
    have hK := hΛ.isKauffmanLambda_twist hθ
    have hI : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    have ha' : ((Units.mk0 Complex.I Complex.I_ne_zero * a : ℂˣ) : ℂ) =
        -(-Complex.I * vectorTwist ε N q) := by
      rw [Units.val_mul, ha, Units.val_mk0]
      ring
    have hz'' : ((-(Units.mk0 Complex.I Complex.I_ne_zero * z) : ℂˣ) : ℂ) =
        -Complex.I * (q - q⁻¹) := by
      rw [Units.val_neg, Units.val_mul, hz', Units.val_mk0]
      ring
    have hK' : LinkPoly.IsKauffmanLambda (Units.mk0 Complex.I Complex.I_ne_zero * a)
        ((-(Units.mk0 Complex.I Complex.I_ne_zero * z) : ℂˣ) : ℂ)
        (fun D => (LinkPoly.twistUnit (Units.mk0 Complex.I Complex.I_ne_zero) D : ℂ) * Λ D) := by
      rw [Units.val_neg, Units.val_mul]
      exact hK
    have h1 := apply_closureDiagram_eq_vectorFramedInvariant ε N q hq hz h (-Complex.I) hI hL
      (Units.mk0 Complex.I Complex.I_ne_zero * a) (-(Units.mk0 Complex.I Complex.I_ne_zero * z))
      ha' hz'' (fun hδ => BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda hδ hK') n w
    have hpar : (-1 : ℂ) ^ wordExponent w =
        (-1) ^ (n + 1 + Diagram.numCycles (Braid.BraidGroup.toPerm (n + 1)
          (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) := neg_one_zpow_wordExponent w
    have hnI : (-Complex.I) ^ wordExponent w =
        (-1) ^ wordExponent w * Complex.I ^ wordExponent w := by
      rw [← neg_one_mul, mul_zpow]
    beta_reduce at h1
    rw [twistUnit_closureDiagram hθ, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Units.val_zpow_eq_zpow_val, Units.val_mk0, hnI, hpar] at h1
    generalize Diagram.numCycles (Braid.BraidGroup.toPerm (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) = c at h1
    have hsn : (-1 : ℂ) ^ n * (-1) ^ (n + 1 + c) = (-1) ^ (c + 1) := by
      rw [← pow_add, show n + (n + 1 + c) = 2 * n + (c + 1) by ring, pow_add, pow_mul]
      norm_num
    have hne : (-1 : ℂ) ^ (c + 1) * Complex.I ^ wordExponent w ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ Complex.I_ne_zero)
    have hε : ((ε : ℤ) : ℂ) ^ (n + 1) * ((ε : ℤ) : ℂ) ^ (n + 1) = 1 := by
      rw [← mul_pow, BMW.intCast_units_mul_self, one_pow]
    have hLL : vectorLoop ε N q * (vectorLoop ε N q)⁻¹ = 1 := mul_inv_cancel₀ hL
    have h2 : (-1 : ℂ) ^ (c + 1) * Complex.I ^ wordExponent w * Λ (Braid.closureDiagram w) =
        (-1 : ℂ) ^ (c + 1) * Complex.I ^ wordExponent w * ((vectorLoop ε N q)⁻¹ *
          (((ε : ℤ) : ℂ) ^ (n + 1) * vectorFramedInvariant ε N q (n + 1) w)) := by
      rw [h1]
      linear_combination (Complex.I ^ wordExponent w * (vectorLoop ε N q)⁻¹ *
        (((ε : ℤ) : ℂ) ^ (n + 1) * vectorFramedInvariant ε N q (n + 1) w)) * hsn
    rw [mul_left_cancel₀ hne h2]
    linear_combination (-vectorFramedInvariant ε N q (n + 1) w) * hLL -
      (vectorLoop ε N q * (vectorLoop ε N q)⁻¹ * vectorFramedInvariant ε N q (n + 1) w) * hε

/-- The number of crossings of a diagram has the parity of its writhe. -/
theorem neg_one_pow_numCrossings (D : Diagram.PD) (o : D.Orientation) :
    (-1 : ℂ) ^ D.numCrossings = (-1) ^ D.writhe o := by
  have h1 : (-1 : ℂ) ^ (Finset.univ.filter fun c => D.sign o c = -1).card *
      (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : (-1 : ℂ) ^ D.numCrossings =
      (-1) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card := by
    rw [← pow_add, LinkPoly.card_sign_add_card_sign D o]
  rw [LinkPoly.writhe_eq_sub, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_natCast,
    h2, eq_div_iff (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)), mul_assoc, h1, mul_one]

/-- A framed link over a closed braid with the vertical field is isotopic, as a framed link, to
the closed braid framed by the horizontal normals of its diagram. -/
theorem isotopic_horizontalFramed_of_isBlackboard {m : ℕ}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {D : Diagram.PlaneDiagram m}
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) :
    K.IsotopicB (Diagram.horizontalFramed K.toLink hD.deriv_horizontal) := by
  have e0 : K = Knot.FramedLink.blackboard K.toLink Diagram.vertical hD.vertical_ne_smul_deriv :=
    Knot.FramedLink.ext' (fun _ _ => rfl) fun i t => hb i t
  have e1 := hD.blackboard_isotopic_horizontalFramed
  rw [← e0] at e1
  exact e1

/-- **The invariant of `sp_{2N}` and the Dubrovnik form.**  Let `Λ` be a function on diagrams
with the properties of the Dubrovnik form of Kauffman's invariant of regular isotopy in the
variables `a` and `z`.  For `a = -q ^ (2 N + 1)` and `z = q - q⁻¹`, the framed invariant of the
vector representation of `sp_{2N}` on a braid word whose closure with the blackboard framing is
the framed link `L` with `m ≥ 1` components is `(-1) ^ (m + c) (1 + (a - a⁻¹) / z) Λ (P)` for
every code `P`, with `c` crossings, of a plane diagram whose blackboard framing presents `L`. -/
theorem vectorFramedInvariant_symplectic_eq_of_isDubrovnik
    {Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ)
    (N : ℕ) (q a z : ℂˣ) (ha : (a : ℂ) = -(q : ℂ) ^ (2 * N + 1))
    (hz : (z : ℂ) = (q : ℂ) - (q : ℂ)⁻¹)
    {m : ℕ} {L K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {P : Diagram.PD}
    {o : P.Orientation} {D : Diagram.PlaneDiagram m} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hm : 1 ≤ m) (hP : P.Presents o D) (hD : D.IsBlackboardProjectionOf K)
    (hKL : K.Equivalent L)
    (hcl : Braid.IsBlackboardClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    vectorFramedInvariant (-1) (2 * N) (q : ℂ) n w =
      (-1) ^ (m + P.numCrossings) * (1 + ((a : ℂ) - (a : ℂ)⁻¹) / (z : ℂ)) *
        eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ P) := by
  obtain ⟨w', K', hw', ⟨f, hf⟩, hb, hiso⟩ := hcl
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hq2 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h0
    apply z.ne_zero
    have h1 : (q : ℂ) - (q : ℂ)⁻¹ = ((q : ℂ) ^ 2 - 1) * (q : ℂ)⁻¹ := by
      field_simp
    rw [hz, h1, h0, zero_mul]
  have hproj' := hf.isProjectionOf_planeDiagram
  have hpres' : (Braid.closureDiagram w').Presents (Braid.closureOrientation w') hf.planeDiagram :=
    ⟨_, _, hf.isMarking hproj'⟩
  have hd' : (Braid.closureDiagram w').IsDiagramOf (Braid.closureOrientation w') L.toLink :=
    (Braid.IsClosedBraid.isDiagramOf ⟨f, hf⟩).of_isotopic hiso.toLink
  obtain ⟨σ, hσ⟩ := Knot.FramedLink.equivalent_iff.1 hKL
  have hd : P.IsDiagramOf o L.toLink := by
    have h1 : P.IsDiagramOf o (K.reindex σ).toLink :=
      ⟨D.reindex σ, hP.reindex σ, (K.reindex σ).toLink, Knot.Link.IsotopicB.refl _,
        hD.1.reindex σ⟩
    exact h1.of_isotopic hσ.toLink
  have hc : Diagram.numCycles (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w'))) = m := by
    rw [← Braid.numComponents_closureDiagram]
    exact hd'.numComponents_eq
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases n with _ | k
    · rw [numCycles_fin_zero] at hc
      omega
    · exact ⟨k, rfl⟩
  have hwr : P.writhe o = wordExponent w' := by
    rw [hP.writhe_eq, wordExponent_eq_toAdd_exponentSum, ← Braid.writhe_closureOrientation,
      hpres'.writhe_eq]
    refine hD.1.writhe_eq_of_framed_equivalent hD.2
      (K' := Diagram.horizontalFramed K'.toLink hproj'.deriv_horizontal)
      hproj' (fun i t => ⟨rfl, Diagram.inner_leftNormal_self _⟩) ?_
    exact hKL.trans
      (hiso.symm.trans (isotopic_horizontalFramed_of_isBlackboard hproj' hb)).equivalent
  -- the Dubrovnik form does not see the difference between the two diagrams
  have hF : LinkPoly.IsDubrovnikF (isUnit_T 1).unit (C (T 1))
      (fun X : (Σ D : Diagram.PD, D.Orientation) =>
        ((((isUnit_T 1).unit ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) *
          Λ X.1) := ⟨Λ, hΛ, fun _ _ _ => rfl⟩
  have hchain := hF.eq_of_planarChain (hd.planarChain hd')
  beta_reduce at hchain
  have hΛeq : Λ P = Λ (Braid.closureDiagram w') := by
    rw [Braid.writhe_closureOrientation, ← wordExponent_eq_toAdd_exponentSum, hwr] at hchain
    exact ((isUnit_T 1).unit ^ (-wordExponent w')).isUnit.mul_left_cancel hchain
  -- the complex values
  have hu : Units.map ((eval₂ (eval₂ (Int.castRingHom ℂ) z) a : ℤ[T;T⁻¹][T;T⁻¹] →+* ℂ) :
      ℤ[T;T⁻¹][T;T⁻¹] →* ℂ) (isUnit_T 1).unit = a := by
    ext
    rw [Units.coe_map]
    change eval₂ (eval₂ (Int.castRingHom ℂ) z) a (T 1) = a
    rw [eval₂_T, zpow_one]
  have hzz : eval₂ (eval₂ (Int.castRingHom ℂ) z) a (C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]) = (z : ℂ) := by
    rw [eval₂_C, eval₂_T, zpow_one]
  have hΛ' : LinkPoly.IsDubrovnik a (z : ℂ)
      (fun D => eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ D)) := by
    have h1 := hΛ.map (eval₂ (eval₂ (Int.castRingHom ℂ) z) a)
    rwa [hu, hzz] at h1
  have htw : vectorTwist (-1) (2 * N) (q : ℂ) = (a : ℂ) := by
    unfold vectorTwist
    rw [ha, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_inj,
      ← zpow_natCast]
    congr 1
  have hloop : vectorLoop (-1) (2 * N) (q : ℂ) = 1 + ((a : ℂ) - (a : ℂ)⁻¹) / (z : ℂ) := by
    unfold vectorLoop
    rw [htw, hz]
  have hV : vectorFramedInvariant (-1) (2 * N) (q : ℂ) (k + 1) w =
      vectorFramedInvariant (-1) (2 * N) (q : ℂ) (k + 1) w' :=
    vectorFramedInvariant_congr (-1) (2 * N) (q : ℂ) hq0 hq2 (Or.inr ⟨N, rfl⟩) hw'.symm
  rw [hV, vectorFramedInvariant_eq_of_isDubrovnik (-1) (2 * N) (q : ℂ) hq0 hq2
    (Or.inr ⟨N, rfl⟩) a z htw.symm hz hΛ' k w', hloop, hΛeq]
  congr 2
  -- the signs
  have hpar : (-1 : ℂ) ^ wordExponent w' =
      (-1) ^ (k + 1 + Diagram.numCycles (Braid.BraidGroup.toPerm (k + 1)
        (Braid.BraidGroup.mk (k + 1) (FreeGroup.mk w')))) := neg_one_zpow_wordExponent w'
  rw [hc] at hpar
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, pow_add (-1 : ℂ) m,
    neg_one_pow_numCrossings P o, hwr, hpar, ← pow_add,
    show m + (k + 1 + m) = 2 * m + (k + 1) by ring, pow_add (-1 : ℂ) (2 * m), pow_mul]
  norm_num

end Dubrovnik

end YangBaxter
