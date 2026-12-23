import Canon.Lemmas.QuantumGroup.GTL.LoopCartan
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The poles of the currents are among the zeros and poles of the eigenvalues

Let `a = ħ d_i`.  The exchange relation on common left and right eigenvectors shows that `q ± a`
is a zero or a pole of an eigenvalue of `ξ_i(u)` for each pole `q` of `x^±_i(u)`.  At a point `p`
which is neither a zero nor a pole of an eigenvalue the coefficients of `ξ_i(u)` are nilpotent and
twisted-commute with the algebra `B` of the node, so lie in its Jacobson radical.  As the weight
`2` part of the adjoint action of `sl(2)` is injective, so do the coefficients of `x^±_i(u)`, and
the commutation relation pushes all of them into every power of the radical, which is nilpotent.

## Main results

* `QuantumGroup.GTL.IsPoleBound.isUnit_xiCartan`: `ξ_i(u)` is invertible off the zeros and poles.
* `QuantumGroup.GTL.IsPoleBound.poles_xSeq_subset_eigenSet`: the poles of `x^±_i(u)` are among
  the zeros and poles of the eigenvalues of `ξ_i(u)`.
-/

noncomputable section

open Polynomial Finset LinearRecurrence Module

namespace QuantumGroup.GTL

open Yangian

universe u

section General

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}

/-- Commuting operators preserving a nonzero finite-dimensional subspace have a common
eigenvector in it. -/
theorem exists_jointEigenvector [FiniteDimensional ℂ V] (T : ι → Module.End ℂ V)
    (hT : ∀ k l, Commute (T k) (T l)) (W : Submodule ℂ V) (hW : W ≠ ⊥)
    (hinv : ∀ k, ∀ v ∈ W, T k v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ k, ∃ μ : ℂ, T k v = μ • v := by
  induction hn : finrank ℂ W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  subst hn
  by_cases hs : ∀ k, ∃ μ : ℂ, ∀ v ∈ W, T k v = μ • v
  · obtain ⟨v, hv, hv0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨v, hv, hv0, fun k => ⟨(hs k).choose, (hs k).choose_spec v hv⟩⟩
  push Not at hs
  obtain ⟨k, hk⟩ := hs
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T k).restrict (hinv k))
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  let W' := W ⊓ (T k).eigenspace μ
  have hx' : (x : V) ∈ W' := ⟨x.2, Module.End.mem_eigenspace_iff.2
    (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx))⟩
  have hlt : finrank ℂ W' < finrank ℂ W := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun he => ?_)
    obtain ⟨v, hv, hne⟩ := hk μ
    exact hne (Module.End.mem_eigenspace_iff.1 (inf_eq_left.1 he hv))
  obtain ⟨v, hv, hv0, hev⟩ := ih _ hlt W'
    (fun h => hx0 (Subtype.ext (by simpa using (h ▸ hx' : (x : V) ∈ (⊥ : Submodule ℂ V)))))
    (fun l w hw => ⟨hinv l w hw.1, Module.End.mem_eigenspace_iff.2 (by
      rw [← Module.End.mul_apply, (hT k l).eq, Module.End.mul_apply,
        Module.End.mem_eigenspace_iff.1 hw.2, map_smul])⟩) rfl
  exact ⟨v, hv.1, hv0, hev⟩

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

/-- Commuting elements which kill a nonzero element from the right kill one from the left. -/
theorem exists_mul_eq_zero_left (m : ι → A) (hm : ∀ k l, Commute (m k) (m l)) {N : A}
    (hN : N ≠ 0) (hNm : ∀ k, N * m k = 0) : ∃ x : A, x ≠ 0 ∧ ∀ k, m k * x = 0 := by
  classical
  let T : ι → Module.End ℂ A := fun k => LinearMap.mulLeft ℂ (m k)
  have hex : ∃ n, ∃ U : Submodule ℂ A, (∀ k, ∀ x ∈ U, m k * x ∈ U) ∧ (∃ x ∈ U, N * x ≠ 0) ∧
      finrank ℂ U = n :=
    ⟨_, ⊤, fun _ _ _ => Submodule.mem_top, ⟨1, Submodule.mem_top, by simpa using hN⟩, rfl⟩
  obtain ⟨U, hU, ⟨y, hy, hy0⟩, hn⟩ := Nat.find_spec hex
  have hnil : ∀ k, ∃ s, ∀ x ∈ U, m k ^ s * x = 0 := by
    intro k
    obtain ⟨g, hg, hg'⟩ := (minpoly ℂ (m k)).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (m k))) 0
    have hg0 : g.coeff 0 ≠ 0 := fun h => hg' (by simpa [X_dvd_iff] using h)
    set s := (minpoly ℂ (m k)).rootMultiplicity 0
    have hz : m k ^ s * aeval (m k) g = 0 := by
      have := congrArg (aeval (m k)) hg
      simpa using this.symm
    have hgy : ∀ f : ℂ[X], aeval (m k) f * y ∈ U := fun f => by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => rw [map_add, add_mul]; exact U.add_mem h₁ h₂
      | monomial j r =>
        rw [aeval_monomial, ← Algebra.smul_def, smul_mul_assoc]
        refine U.smul_mem r ?_
        clear * - hU hy
        induction j with
        | zero => simpa using hy
        | succ j ih => rw [pow_succ', mul_assoc]; exact hU k _ ih
    have hNg : N * aeval (m k) g = g.coeff 0 • N := by
      conv_lhs => rw [← X_mul_divX_add g]
      rw [map_add, map_mul, aeval_X, mul_add, ← mul_assoc, hNm, zero_mul, zero_add, aeval_C,
        ← Algebra.commutes, ← Algebra.smul_def]
    refine ⟨s, fun x hx => ?_⟩
    let U' := U ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (m k ^ s))
    have hle : finrank ℂ U ≤ finrank ℂ U' := by
      rw [hn]
      refine Nat.find_min' hex ⟨U', fun l z hz' => ⟨hU l z hz'.1, ?_⟩, ⟨aeval (m k) g * y,
        ⟨hgy g, by simp [← mul_assoc, hz]⟩, ?_⟩, rfl⟩
      · have hz2 : m k ^ s * z = 0 := hz'.2
        change m k ^ s * (m l * z) = 0
        rw [← mul_assoc, ((hm k l).pow_left s).eq, mul_assoc, hz2, mul_zero]
      · rw [← mul_assoc, hNg, smul_mul_assoc]
        exact smul_ne_zero hg0 hy0
    exact ((Submodule.eq_of_le_of_finrank_le (inf_le_left : U' ≤ U) hle).ge hx).2
  obtain ⟨v, hv, hv0, hev⟩ := exists_jointEigenvector T
    (fun k l => LinearMap.ext fun x => by simp [T, ← mul_assoc, (hm k l).eq]) U
    (fun h => hy0 (by rw [(Submodule.eq_bot_iff _).1 h y hy, mul_zero])) hU
  refine ⟨v, hv0, fun k => ?_⟩
  obtain ⟨μ, hμ⟩ := hev k
  obtain ⟨s, hs⟩ := hnil k
  have hμ' : m k * v = μ • v := hμ
  have hpow : ∀ j, m k ^ j * v = μ ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hμ', mul_smul_comm, ih, smul_smul, pow_succ']
  have h0 : μ ^ s • v = 0 := (hpow s).symm.trans (hs v hv)
  rw [hμ', (pow_eq_zero_iff'.1 ((smul_eq_zero.1 h0).resolve_right hv0)).1, zero_smul]

omit [FiniteDimensional ℂ A] in
/-- A scalar sequence times an element. -/
theorem evalSeq_smul_right (γ : ℕ → ℂ) (N : A) (f : ℂ[X]) :
    evalSeq (fun r => γ r • N) f = evalSeq γ f • N :=
  (map_evalSeq (LinearMap.toSpanSingleton ℂ A N) γ f).symm

omit [FiniteDimensional ℂ A] in
/-- An eigenvector of all terms is an eigenvector of all values. -/
theorem evalSeq_mul_of_forall {c : ℕ → A} {γ : ℕ → ℂ} {N : A} (h : ∀ r, c r * N = γ r • N)
    (f : ℂ[X]) : evalSeq c f * N = evalSeq γ f • N := by
  rw [← evalSeq_smul_right, ← funext h]
  exact map_evalSeq (LinearMap.mulRight ℂ N) c f

omit [FiniteDimensional ℂ A] in
/-- A right eigenvector of all terms is one of all values. -/
theorem mul_evalSeq_of_forall {c : ℕ → A} {δ : ℕ → ℂ} {N : A} (h : ∀ r, N * c r = δ r • N)
    (f : ℂ[X]) : N * evalSeq c f = evalSeq δ f • N := by
  rw [← evalSeq_smul_right, ← funext h]
  exact map_evalSeq (LinearMap.mulLeft ℂ N) c f

omit [FiniteDimensional ℂ A] in
/-- If all parts at a point vanish the point is no pole. -/
theorem IsAdapted.notMem_poles {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M}
    {P : Finset ℂ} {K : ℕ} (hc : IsAdapted c P K) {p : ℂ} (h : ∀ l, part c P K p l = 0) :
    p ∉ RationalSeries.poles c := by
  classical
  have had : IsAdapted c (P.erase p) K := fun g => by
    rw [hc.evalSeq_eq_sum]
    refine sum_eq_zero fun q hq => sum_eq_zero fun l hl => ?_
    rcases eq_or_ne q p with rfl | hqp
    · rw [h, smul_zero]
    · have hd : (X - C q) ^ K ∣ g * polesPoly (P.erase p) K := (Finset.dvd_prod_of_mem
        (fun x => (X - C x) ^ K) (Finset.mem_erase.2 ⟨hqp, hq⟩)).mul_left g
      rw [(X_sub_C_pow_dvd_iff _ q K).1 hd l (mem_range.1 hl), zero_smul]
  exact fun hp => Finset.notMem_erase p P (had.poles_subset hp)

end General

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]
  {ρ : Yangian C ħ →ₐ[ℂ] A}

section Relations

/-- The values of the `ξ_{i,r}` commute with them. -/
theorem evalSeq_xiSeq_commute (i : I) (r : ℕ) (f : ℂ[X]) :
    Commute (evalSeq (xiSeq ρ i) f) (xiSeq ρ i r) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow]
    exact (xiSeq_commute ρ i i n r).smul_left b

/-- The exchange relation between values of polynomials. -/
theorem evalSeq_exchange (ε : Bool) (i j : I) (f g : ℂ[X]) :
    evalSeq (xiSeq ρ i) (X * f) * evalSeq (xSeq ρ ε j) g -
          evalSeq (xiSeq ρ i) f * evalSeq (xSeq ρ ε j) (X * g) -
        (sgn ε * shift C ħ i j) • (evalSeq (xiSeq ρ i) f * evalSeq (xSeq ρ ε j) g) =
      evalSeq (xSeq ρ ε j) g * evalSeq (xiSeq ρ i) (X * f) -
          evalSeq (xSeq ρ ε j) (X * g) * evalSeq (xiSeq ρ i) f +
        (sgn ε * shift C ħ i j) • (evalSeq (xSeq ρ ε j) g * evalSeq (xiSeq ρ i) f) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [mul_add, map_add, add_mul, smul_add]
    linear_combination (norm := abel) h₁ + h₂
  | monomial n b =>
    simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_succ', map_smul,
      evalSeq_X_pow, smul_mul_assoc]
    rw [smul_comm _ b, smul_comm _ b, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_add]
    exact congrArg (b • ·) (evalSeq_exchange_xi ε i j g n)

/-- The weight relation for values of polynomials. -/
theorem xiSeq_zero_mul_evalSeq (ε : Bool) (i j : I) (g : ℂ[X]) :
    xiSeq ρ i 0 * evalSeq (xSeq ρ ε j) g = evalSeq (xSeq ρ ε j) g * xiSeq ρ i 0 +
      (sgn ε * C.pairing i j) • evalSeq (xSeq ρ ε j) g := by
  refine eq_add_of_sub_eq' ((map_evalSeq
    (LinearMap.mulLeft ℂ (xiSeq ρ i 0) - LinearMap.mulRight ℂ (xiSeq ρ i 0)) _ g).trans ?_)
  refine Eq.trans ?_ (map_evalSeq ((sgn ε * C.pairing i j : ℂ) • LinearMap.id)
    (xSeq ρ ε j) g).symm
  congr 2
  funext r
  simp [xiSeq_zero_mul_xSeq]

/-- The commutator of a value of `x^+_i` with `x^-_{i,0}`. -/
theorem evalSeq_commutator_right (i : I) (f : ℂ[X]) :
    evalSeq (xSeq ρ true i) f * xSeq ρ false i 0 - xSeq ρ false i 0 * evalSeq (xSeq ρ true i) f =
      evalSeq (xiSeq ρ i) f := by
  refine (map_evalSeq (LinearMap.mulRight ℂ (xSeq ρ false i 0) -
    LinearMap.mulLeft ℂ (xSeq ρ false i 0)) _ f).trans ?_
  congr 2
  funext r
  simp [xSeq_commutator]

/-- The commutator of `x^+_{i,0}` with a value of `x^-_i`. -/
theorem evalSeq_commutator_left (i : I) (f : ℂ[X]) :
    xSeq ρ true i 0 * evalSeq (xSeq ρ false i) f - evalSeq (xSeq ρ false i) f * xSeq ρ true i 0 =
      evalSeq (xiSeq ρ i) f := by
  refine (map_evalSeq (LinearMap.mulLeft ℂ (xSeq ρ true i 0) -
    LinearMap.mulRight ℂ (xSeq ρ true i 0)) _ f).trans ?_
  congr 2
  funext r
  simp [xSeq_commutator]

end Relations

variable [FiniteDimensional ℂ A]

/-- The shift of a node is not zero. -/
theorem sgn_mul_shift_ne_zero (hħ : ħ ≠ 0) (ε : Bool) (i : I) : sgn ε * shift C ħ i i ≠ 0 := by
  rw [shift_self]
  refine mul_ne_zero (by cases ε <;> simp [sgn]) (mul_ne_zero hħ ?_)
  exact Nat.cast_ne_zero.2 (C.d_pos i).ne'

/-- **A pole `q` of `x^±_i(u)` makes `q ± ħ d_i` zeros or poles of eigenvalues of `ξ_i(u)`.** -/
theorem pole_add_sub_mem_eigenSet (hħ : ħ ≠ 0) {ε : Bool} {i : I} {q : ℂ}
    (hq : q ∈ RationalSeries.poles (xSeq ρ ε i)) :
    q + sgn ε * shift C ħ i i ∈ eigenSet ρ i ∧ q - sgn ε * shift C ħ i i ∈ eigenSet ρ i := by
  classical
  set a := sgn ε * shift C ħ i i with ha
  have ha0 : a ≠ 0 := sgn_mul_shift_ne_zero hħ ε i
  set c : ℂ := sgn ε * C.pairing i i with hc
  have hca : ħ * c = 2 * a := by
    rw [hc, ha, shift]
    ring
  -- a nonzero top coefficient at `q`
  have hex : ∃ n, ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g (xSeq ρ ε i) ∧ g.natDegree = n :=
    let ⟨g, hg0, hg⟩ := exists_generating ρ ε i
    ⟨_, g, hg0, hg, rfl⟩
  obtain ⟨G, hG0, hG, hdeg⟩ := Nat.find_spec hex
  obtain ⟨G', hG'⟩ : X - Polynomial.C q ∣ G := dvd_iff_isRoot.2 (hq G hG)
  have hG'0 : G' ≠ 0 := fun h => hG0 (by rw [hG', h, mul_zero])
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℂ[X], evalSeq (xSeq ρ ε i) (h₀ * G') ≠ 0 := by
    by_contra hall
    push Not at hall
    have hlt : G'.natDegree < Nat.find hex := by
      rw [← hdeg, hG', natDegree_mul (X_sub_C_ne_zero q) hG'0, natDegree_X_sub_C]
      omega
    exact Nat.find_min hex hlt ⟨G', hG'0, isGeneratingPoly_iff.2 hall, rfl⟩
  set M := evalSeq (xSeq ρ ε i) (h₀ * G') with hMdef
  have hM : evalSeq (xSeq ρ ε i) (X * (h₀ * G')) = q • M := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, smul_eq_C_mul]
    rw [show X * (h₀ * G') - Polynomial.C q * (h₀ * G') = h₀ * G by rw [hG']; ring]
    exact isGeneratingPoly_iff.1 hG h₀
  -- a common left and right eigenvector
  let W : Submodule ℂ A := (⨅ f : ℂ[X], LinearMap.ker
      (LinearMap.mulLeft ℂ (evalSeq (xiSeq ρ i) ((X - Polynomial.C (q + a)) * f)) -
        LinearMap.mulRight ℂ (evalSeq (xiSeq ρ i) ((X - Polynomial.C (q - a)) * f)))) ⊓
    LinearMap.ker (LinearMap.mulLeft ℂ (xiSeq ρ i 0) - LinearMap.mulRight ℂ (xiSeq ρ i 0) -
      c • LinearMap.id)
  have hWmem : ∀ N, N ∈ W ↔ (∀ f, evalSeq (xiSeq ρ i) ((X - Polynomial.C (q + a)) * f) * N =
      N * evalSeq (xiSeq ρ i) ((X - Polynomial.C (q - a)) * f)) ∧
      xiSeq ρ i 0 * N = N * xiSeq ρ i 0 + c • N := fun N => by
    simp [W, sub_eq_iff_eq_add']
  have hMW : M ∈ W := by
    refine (hWmem M).2 ⟨fun f => ?_, xiSeq_zero_mul_evalSeq ε i i _⟩
    have := evalSeq_exchange (ρ := ρ) ε i i f (h₀ * G')
    rw [hM, ← ha, ← hMdef] at this
    simp only [sub_mul, add_mul, map_sub, map_add, ← smul_eq_C_mul, map_smul, smul_mul_assoc,
      mul_sub, mul_smul_comm] at this ⊢
    linear_combination (norm := skip) this
    match_scalars <;> ring
  let T : ℕ ⊕ ℕ → Module.End ℂ A := Sum.elim (fun r => LinearMap.mulLeft ℂ (xiSeq ρ i r))
    fun r => LinearMap.mulRight ℂ (xiSeq ρ i r)
  have hT : ∀ k l, Commute (T k) (T l) := by
    rintro (k | k) (l | l) <;> refine LinearMap.ext fun x => ?_
    · simp [T, ← mul_assoc, (xiSeq_commute ρ i i k l).eq]
    · simp [T, mul_assoc]
    · simp [T, mul_assoc]
    · simp [T, mul_assoc, (xiSeq_commute ρ i i k l).eq]
  obtain ⟨N, hNW, hN0, hN⟩ := exists_jointEigenvector T hT W
    (fun h => hh₀ ((Submodule.eq_bot_iff _).1 h M hMW)) (by
      rintro (r | r) N hN <;> obtain ⟨h₁, h₂⟩ := (hWmem N).1 hN <;>
        refine (hWmem _).2 ⟨fun f => ?_, ?_⟩
      · simp only [T, Sum.elim_inl, LinearMap.mulLeft_apply]
        rw [← mul_assoc, (evalSeq_xiSeq_commute i r _).eq, mul_assoc, h₁, mul_assoc]
      · simp only [T, Sum.elim_inl, LinearMap.mulLeft_apply]
        rw [← mul_assoc, (xiSeq_commute ρ i i 0 r).eq, mul_assoc, h₂, mul_add, mul_smul_comm,
          mul_assoc]
      · simp only [T, Sum.elim_inr, LinearMap.mulRight_apply]
        rw [← mul_assoc, h₁, mul_assoc, (evalSeq_xiSeq_commute i r _).eq, mul_assoc]
      · simp only [T, Sum.elim_inr, LinearMap.mulRight_apply]
        rw [← mul_assoc, h₂, add_mul, smul_mul_assoc, mul_assoc, mul_assoc,
          (xiSeq_commute ρ i i 0 r).eq])
  choose γ hγ using fun r => hN (.inl r)
  choose δ hδ using fun r => hN (.inr r)
  have hγ' : ∀ r, xiSeq ρ i r * N = γ r • N := hγ
  have hδ' : ∀ r, N * xiSeq ρ i r = δ r • N := hδ
  obtain ⟨hrel, hwt⟩ := (hWmem N).1 hNW
  have hr : ∀ f, evalSeq γ ((X - Polynomial.C (q + a)) * f) =
      evalSeq δ ((X - Polynomial.C (q - a)) * f) := fun f => by
    refine smul_left_injective ℂ hN0 ?_
    simp only [← evalSeq_mul_of_forall hγ', ← mul_evalSeq_of_forall hδ']
    exact hrel f
  have h0 : γ 0 - δ 0 = c := by
    refine smul_left_injective ℂ hN0 ?_
    simp only [sub_smul, ← hγ', ← hδ', hwt, add_sub_cancel_left]
  -- the two eigenvalues are eigenvalues on left eigenvectors
  obtain ⟨x, hx0, hx⟩ := exists_mul_eq_zero_left (fun r => xiSeq ρ i r - δ r • 1)
    (fun k l => ((xiSeq_commute ρ i i k l).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)) hN0
    (fun r => by simp [mul_sub, hδ'])
  have hδeig : ∀ r, xiSeq ρ i r * x = δ r • x := fun r => by
    simpa [sub_mul, sub_eq_zero] using hx r
  have hmemγ : ∀ z, z ∈ RationalSeries.poles γ ∨ 1 + ħ * RationalSeries.value γ z = 0 →
      z ∈ eigenSet ρ i := fun z hz => ⟨γ, N, hN0, hγ', hz⟩
  have hmemδ : ∀ z, z ∈ RationalSeries.poles δ ∨ 1 + ħ * RationalSeries.value δ z = 0 →
      z ∈ eigenSet ρ i := fun z hz => ⟨δ, x, hx0, hδeig, hz⟩
  -- adapted sets of the two eigenvalues
  obtain ⟨g, hg0, hg⟩ := exists_generating ρ true i
  have hξ : ∀ h : ℂ[X], evalSeq (xiSeq ρ i) (h * g) = 0 := fun h => by
    rw [← evalSeq_commutator_right, isGeneratingPoly_iff.1 hg h, zero_mul, mul_zero, sub_zero]
  obtain ⟨Qγ, Kγ, hQγ, hQγ'⟩ := exists_isAdapted (c := γ) ⟨g, hg0, isGeneratingPoly_iff.2 fun h =>
    smul_left_injective ℂ hN0 (by simp only [← evalSeq_mul_of_forall hγ', hξ, zero_mul, zero_smul])⟩
  obtain ⟨Qδ, Kδ, hQδ, hQδ'⟩ := exists_isAdapted (c := δ) ⟨g, hg0, isGeneratingPoly_iff.2 fun h =>
    smul_left_injective ℂ hN0 (by simp only [← mul_evalSeq_of_forall hδ', hξ, mul_zero, zero_smul])⟩
  have hγa := hQγ.mono (P' := Qγ ∪ Qδ) (K' := max Kγ Kδ) subset_union_left (le_max_left _ _)
  have hδa := hQδ.mono (P' := Qγ ∪ Qδ) (K' := max Kγ Kδ) subset_union_right (le_max_right _ _)
  have hval : ∀ u, u ∉ RationalSeries.poles γ → u ∉ RationalSeries.poles δ →
      ∃ f : ℂ[X], RationalSeries.value γ u = evalSeq γ f ∧ RationalSeries.value δ u = evalSeq δ f ∧
        evalSeq γ ((X - Polynomial.C u) * f) = -γ 0 ∧
        evalSeq δ ((X - Polynomial.C u) * f) = -δ 0 := by
    intro u hu hu'
    have hu'' : u ∉ Qγ ∪ Qδ := fun h => (Finset.mem_union.1 h).elim
      (fun h => hu (hQγ' ▸ Finset.mem_coe.2 h)) fun h => hu' (hQδ' ▸ Finset.mem_coe.2 h)
    have e : ∀ R : ℂ[X], (X - Polynomial.C u) * R = -(R * (Polynomial.C u - X) * 1) :=
      fun R => by ring
    refine ⟨resolvent (Qγ ∪ Qδ) (max Kγ Kδ) u, hγa.value_eq hu'', hδa.value_eq hu'', ?_, ?_⟩
    · rw [e, map_neg, hγa.evalSeq_resolvent_mul hu'', ← pow_zero X, evalSeq_X_pow]
    · rw [e, map_neg, hδa.evalSeq_resolvent_mul hu'', ← pow_zero X, evalSeq_X_pow]
  refine ⟨?_, ?_⟩
  · by_cases hu : q + a ∈ RationalSeries.poles γ
    · exact hmemγ _ (.inl hu)
    obtain ⟨G₁, hG₁, hG₁u⟩ : ∃ G₁ : ℂ[X], IsGeneratingPoly G₁ γ ∧ G₁.eval (q + a) ≠ 0 := by
      simpa [RationalSeries.poles] using hu
    have hu' : q + a ∉ RationalSeries.poles δ := fun hp => by
      have := hp ((X - Polynomial.C (q - a)) * G₁) (isGeneratingPoly_iff.2 fun h => by
        rw [mul_left_comm, ← hr, ← mul_assoc]
        exact isGeneratingPoly_iff.1 hG₁ _)
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, hG₁u, or_false] at this
      exact ha0 (by linear_combination this / 2)
    obtain ⟨f, -, hvδ, hfγ, hfδ⟩ := hval _ hu hu'
    refine hmemδ _ (.inr ?_)
    have e := hr f
    rw [hfγ, show X - Polynomial.C (q - a) = (X - Polynomial.C (q + a)) + Polynomial.C (2 * a) by
      simp only [map_add, map_sub, map_mul, map_ofNat]; ring, add_mul, map_add, hfδ,
      ← smul_eq_C_mul, map_smul, smul_eq_mul] at e
    refine (mul_right_inj' (mul_ne_zero two_ne_zero ha0)).1 ?_
    rw [hvδ]
    linear_combination -ħ * e - ħ * h0 - hca
  · by_cases hu' : q - a ∈ RationalSeries.poles δ
    · exact hmemδ _ (.inl hu')
    obtain ⟨G₁, hG₁, hG₁u⟩ : ∃ G₁ : ℂ[X], IsGeneratingPoly G₁ δ ∧ G₁.eval (q - a) ≠ 0 := by
      simpa [RationalSeries.poles] using hu'
    have hu : q - a ∉ RationalSeries.poles γ := fun hp => by
      have := hp ((X - Polynomial.C (q + a)) * G₁) (isGeneratingPoly_iff.2 fun h => by
        rw [mul_left_comm, hr, ← mul_assoc]
        exact isGeneratingPoly_iff.1 hG₁ _)
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, hG₁u, or_false] at this
      exact ha0 (by linear_combination -this / 2)
    obtain ⟨f, hvγ, -, hfγ, hfδ⟩ := hval _ hu hu'
    refine hmemγ _ (.inr ?_)
    have e := hr f
    rw [hfδ, show X - Polynomial.C (q + a) = (X - Polynomial.C (q - a)) - Polynomial.C (2 * a) by
      simp only [map_add, map_sub, map_mul, map_ofNat]; ring, sub_mul, map_sub, hfγ,
      ← smul_eq_C_mul, map_smul, smul_eq_mul] at e
    refine (mul_right_inj' (mul_ne_zero two_ne_zero ha0)).1 ?_
    rw [hvγ]
    linear_combination -ħ * e - ħ * h0 - hca

variable {P : I → Finset ℂ} {K : ℕ}

/-- Off the zeros and poles of the eigenvalues the coefficients of `ξ_i(u)` are nilpotent. -/
theorem IsPoleBound.isNilpotent_xiPart (h : IsPoleBound ρ P K) {i : I} {p : ℂ}
    (hp : p ∉ eigenSet ρ i) (l : ℕ) : IsNilpotent (xiPart ρ P K i p l) := by
  set z := xiPart ρ P K i p l
  set L : Module.End ℂ A := LinearMap.mulLeft ℂ z
  have hroot : ∀ μ, (minpoly ℂ L).IsRoot μ → μ = 0 := by
    intro μ hμ
    have hev := Module.End.hasEigenvalue_iff_isRoot.2 hμ
    obtain ⟨v, hv, hv0, hev'⟩ := exists_jointEigenvector
      (fun r => LinearMap.mulLeft ℂ (xiSeq ρ i r))
      (fun k k' => LinearMap.ext fun x => by simp [← mul_assoc, (xiSeq_commute ρ i i k k').eq])
      (L.eigenspace μ) hev (fun r w hw => by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        simp only [L, LinearMap.mulLeft_apply] at hw ⊢
        rw [← mul_assoc, show z * xiSeq ρ i r = xiSeq ρ i r * z from
          (evalSeq_xiSeq_commute i r _).eq, mul_assoc, hw, mul_smul_comm])
    choose γ hγ using hev'
    have hγ' : ∀ r, xiSeq ρ i r * v = γ r • v := hγ
    have hnp : p ∉ RationalSeries.poles γ := fun hγp => hp ⟨γ, v, hv0, hγ', .inl hγp⟩
    have hγa : IsAdapted γ (P i) K := fun g => smul_left_injective ℂ hv0 (by
      simp only [← evalSeq_mul_of_forall hγ', h.xiSeq_adapted i g, zero_mul, zero_smul])
    have e : z * v = μ • v := Module.End.mem_eigenspace_iff.1 hv
    rw [show z * v = part γ (P i) K p l • v from evalSeq_mul_of_forall hγ' _,
      hγa.part_eq_zero_of_notMem hnp l, zero_smul, eq_comm, smul_eq_zero] at e
    exact e.resolve_right hv0
  refine ⟨(minpoly ℂ L).roots.card, ?_⟩
  have hmap : ((minpoly ℂ L).roots.map fun μ => X - Polynomial.C μ) =
      Multiset.replicate (minpoly ℂ L).roots.card X := by
    rw [← Multiset.map_const']
    refine Multiset.map_congr rfl fun μ hμ => ?_
    rw [hroot μ ((Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral L))).1 hμ),
      map_zero, sub_zero]
  have hz : aeval L (minpoly ℂ L) = 0 := minpoly.aeval ℂ L
  rw [(IsAlgClosed.splits (minpoly ℂ L)).eq_prod_roots, hmap, Multiset.prod_replicate, map_mul,
    (minpoly.monic (Algebra.IsIntegral.isIntegral L)).leadingCoeff, map_one, map_one, one_mul,
    map_pow, aeval_X] at hz
  have := LinearMap.congr_fun hz 1
  rwa [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at this

variable (ρ) in
/-- The algebra generated by the currents of one node. -/
def nodeAlgebra (i : I) : Subalgebra ℂ A :=
  Algebra.adjoin ℂ (Set.range fun x : Bool × ℕ => xSeq ρ x.1 i x.2)

variable (ρ) in
/-- The currents in the algebra of their node. -/
def nodeX (i : I) (s : Bool) (r : ℕ) : nodeAlgebra ρ i :=
  ⟨xSeq ρ s i r, Algebra.subset_adjoin ⟨(s, r), rfl⟩⟩

variable (ρ) in
/-- The `ξ_{i,r}` in the algebra of their node. -/
def nodeXi (i : I) (r : ℕ) : nodeAlgebra ρ i :=
  nodeX ρ i true r * nodeX ρ i false 0 - nodeX ρ i false 0 * nodeX ρ i true r

omit [FiniteDimensional ℂ A] in
/-- The coercion of `nodeXi`. -/
theorem coe_nodeXi (i : I) (r : ℕ) : (nodeXi ρ i r : A) = xiSeq ρ i r := by
  simp [nodeXi, nodeX, xSeq_commutator]

omit [FiniteDimensional ℂ A] in
/-- The values in the node algebra. -/
theorem coe_evalSeq_nodeX (i : I) (s : Bool) (f : ℂ[X]) :
    ((evalSeq (nodeX ρ i s) f : nodeAlgebra ρ i) : A) = evalSeq (xSeq ρ s i) f :=
  map_evalSeq (nodeAlgebra ρ i).val.toLinearMap _ f

omit [FiniteDimensional ℂ A] in
/-- The values of the `ξ` in the node algebra. -/
theorem coe_evalSeq_nodeXi (i : I) (f : ℂ[X]) :
    ((evalSeq (nodeXi ρ i) f : nodeAlgebra ρ i) : A) = evalSeq (xiSeq ρ i) f := by
  refine (map_evalSeq (nodeAlgebra ρ i).val.toLinearMap _ f).trans ?_
  exact congrArg (fun c => evalSeq c f) (funext (coe_nodeXi i))

section Quotient

variable {i : I} {Q : Type*} [Ring Q] [Algebra ℂ Q] (φ : nodeAlgebra ρ i →ₐ[ℂ] Q)

omit [FiniteDimensional ℂ A] in
/-- The adjoint action of the triple of a node is injective in weight two: the coefficients of
`x^±_i` vanish where those of `ξ_i` do. -/
theorem map_evalSeq_nodeX_eq_zero [FiniteDimensional ℂ Q] {f : ℂ[X]}
    (hf : φ (evalSeq (nodeXi ρ i) f) = 0) (s : Bool) : φ (evalSeq (nodeX ρ i s) f) = 0 := by
  set E := φ (nodeX ρ i true 0)
  set F := φ (nodeX ρ i false 0)
  set H := φ (nodeXi ρ i 0)
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hpair : (C.pairing i i : ℂ) = 2 * C.d i := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  have hw : ∀ (ε : Bool) (g : ℂ[X]), H * φ (evalSeq (nodeX ρ i ε) g) =
      φ (evalSeq (nodeX ρ i ε) g) * H +
        (sgn ε * (2 * C.d i)) • φ (evalSeq (nodeX ρ i ε) g) := fun ε g => by
    rw [← map_mul, ← map_mul, ← map_smul, ← map_add]
    refine congrArg φ (Subtype.ext ?_)
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add, SetLike.val_smul, coe_evalSeq_nodeX,
      coe_nodeXi, xiSeq_zero_mul_evalSeq, hpair]
  have hE : H * E = E * H + (2 * C.d i : ℂ) • E := by
    have := hw true (X ^ 0)
    simp only [evalSeq_X_pow] at this
    simpa [sgn] using this
  have hF : H * F = F * H - (2 * C.d i : ℂ) • F := by
    have := hw false (X ^ 0)
    simp only [evalSeq_X_pow] at this
    simpa [sgn, sub_eq_add_neg] using this
  have hEF : E * F - F * E = H := by
    simp only [E, F, H, ← map_mul, ← map_sub]
    exact congrArg φ (Subtype.ext (by simp [coe_nodeXi, nodeX, xSeq_commutator]))
  let ad : Q → Module.End ℂ Q := fun y => LinearMap.mulLeft ℂ y - LinearMap.mulRight ℂ y
  have jac : ∀ y z v : Q, ad y (ad z v) = ad z (ad y v) + ad (y * z - z * y) v := fun y z v => by
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    noncomm_ring
  have adsmul : ∀ (r : ℂ) (y v : Q), ad (r • y) v = r • ad y v := fun r y v => by
    simp [ad, smul_sub]
  set t : ℂ := (C.d i : ℂ)⁻¹
  have ht : t * (2 * C.d i) = 2 := by simp [t]; field_simp
  have triple : IsTriple (ad E) (t • ad F) (t • ad H) := by
    constructor <;> intro v <;> simp only [LinearMap.smul_apply, map_smul]
    · rw [jac H E, sub_eq_iff_eq_add'.2 hE, adsmul, smul_add, smul_smul, ht]
    · rw [jac H F, show H * F - F * H = (-(2 * C.d i) : ℂ) • F by rw [hF, neg_smul]; abel,
        adsmul, smul_add, smul_add]
      match_scalars <;> first | ring1 | linear_combination -t * ht
    · rw [jac E F, hEF, smul_add]
  have hzero : ∀ y : Q, t • y = 0 → y = 0 := fun y hy =>
    (smul_eq_zero.1 hy).resolve_left (inv_ne_zero hd)
  cases s
  · refine triple.swap.injective_ef (ν := 2) two_pos ?_ ?_
    · have := hw false f
      simp only [sgn, Bool.false_eq_true, if_false, neg_mul, one_mul, neg_smul] at this
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, ad, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, this]
      rw [add_sub_cancel_left, smul_neg, neg_neg, smul_smul, ht]
      norm_num
    · have : ad E (φ (evalSeq (nodeX ρ i false) f)) = 0 := by
        simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, E,
          ← map_mul, ← map_sub]
        rw [← hf]
        exact congrArg φ (Subtype.ext (by
          simp [nodeX, coe_evalSeq_nodeX, coe_evalSeq_nodeXi, evalSeq_commutator_left]))
      rw [this, map_zero]
  · refine triple.injective_ef (ν := 2) two_pos ?_ ?_
    · have := hw true f
      simp only [sgn, if_true, one_mul] at this
      simp only [LinearMap.smul_apply, ad, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, this]
      rw [add_sub_cancel_left, smul_smul, ht]
      norm_num
    · have : ad F (φ (evalSeq (nodeX ρ i true) f)) = 0 := by
        rw [← neg_eq_zero]
        simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          neg_sub]
        simp only [F, ← map_mul, ← map_sub]
        rw [← hf]
        exact congrArg φ (Subtype.ext (by
          simp [nodeX, coe_evalSeq_nodeX, coe_evalSeq_nodeXi, evalSeq_commutator_right]))
      simp [this]

omit [FiniteDimensional ℂ A] in
/-- Where no pole is a translate by `ħ d_i`, the top coefficient of `ξ_i` twisted-commutes with
the algebra of the node. -/
theorem IsPoleBound.exists_mul_eq (h : IsPoleBound ρ P K) {p : ℂ} (hp : p ∈ P i)
    (hne : ∀ s, p - sgn s * shift C ħ i i ∉ RationalSeries.poles (xSeq ρ s i)) {m : ℕ}
    (hm : φ (part (nodeXi ρ i) (P i) K p (m + 1)) = 0) (b : nodeAlgebra ρ i) :
    ∃ b', φ (part (nodeXi ρ i) (P i) K p m) * φ b =
      φ b' * φ (part (nodeXi ρ i) (P i) K p m) := by
  classical
  set z := φ (part (nodeXi ρ i) (P i) K p m)
  let S : Subalgebra ℂ (nodeAlgebra ρ i) :=
    { carrier := {b | ∃ b', z * φ b = φ b' * z}
      mul_mem' := by
        rintro b c ⟨b', hb⟩ ⟨c', hc⟩
        exact ⟨b' * c', by rw [map_mul, ← mul_assoc, hb, mul_assoc, hc, ← mul_assoc, map_mul]⟩
      add_mem' := by
        rintro b c ⟨b', hb⟩ ⟨c', hc⟩
        exact ⟨b' + c', by rw [map_add, mul_add, hb, hc, map_add, add_mul]⟩
      algebraMap_mem' := fun r => ⟨algebraMap ℂ _ r, by
        rw [AlgHom.commutes, Algebra.commutes]⟩ }
  have hcoe : ∀ (s : Bool) q l, ((part (nodeX ρ i s) (P i) K q l : nodeAlgebra ρ i) : A) =
      xPart ρ P K s i q l := fun s q l => coe_evalSeq_nodeX i s _
  have hpart : ∀ s q, q ∈ P i → ∀ n l, K ≤ l + n → part (nodeX ρ i s) (P i) K q l ∈ S := by
    intro s q hq n
    induction n with
    | zero => exact fun l hl => by rw [part_eq_zero fun _ => by omega]; exact zero_mem S
    | succ n ih =>
      intro l hl
      by_cases hpole : q ∈ RationalSeries.poles (xSeq ρ s i)
      swap
      · have e : part (nodeX ρ i s) (P i) K q l = 0 :=
          Subtype.ext ((hcoe s q l).trans ((h s i).part_eq_zero_of_notMem hpole l))
        rw [e]
        exact zero_mem S
      set a := sgn s * shift C ħ i i with ha
      set X₀ := part (nodeX ρ i s) (P i) K q l
      set X₁ := part (nodeX ρ i s) (P i) K q (l + 1)
      have hX : (p - q - a) • X₀ - X₁ ∈ S := by
        refine ⟨(p - q + a) • X₀ - X₁, ?_⟩
        have e := evalSeq_exchange (ρ := ρ) s i i (interp (P i) K p m) (interp (P i) K q l)
        rw [(h.xiSeq_adapted i).evalSeq_X_mul_interp hp, (h s i).evalSeq_X_mul_interp hq,
          ← ha] at e
        have e' : (part (nodeXi ρ i) (P i) K p m) * ((p - q - a) • X₀ - X₁) +
            part (nodeXi ρ i) (P i) K p (m + 1) * X₀ =
            ((p - q + a) • X₀ - X₁) * part (nodeXi ρ i) (P i) K p m +
              X₀ * part (nodeXi ρ i) (P i) K p (m + 1) := by
          refine Subtype.ext ?_
          simp only [part, X₀, X₁, MulMemClass.coe_mul, AddMemClass.coe_add,
            AddSubgroupClass.coe_sub, SetLike.val_smul, coe_evalSeq_nodeX, coe_evalSeq_nodeXi]
          simp only [part, mul_sub, sub_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
            at e ⊢
          linear_combination (norm := module) e
        have e'' := congrArg φ e'
        simpa only [map_add, map_mul, hm, zero_mul, mul_zero, add_zero] using e''
      have hc : p - q - a ≠ 0 := fun h0 => hne s (by
        rw [← ha, show p - a = q by linear_combination h0]
        exact hpole)
      have hX₁ : X₁ ∈ S := ih (l + 1) (by omega)
      have := S.smul_mem (add_mem hX hX₁) (p - q - a)⁻¹
      rwa [sub_add_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hgen : ∀ s r, nodeX ρ i s r ∈ S := fun s r => by
    have had : IsAdapted (nodeX ρ i s) (P i) K := fun g =>
      Subtype.ext ((coe_evalSeq_nodeX i s _).trans (h s i g))
    rw [had.apply_eq_sum r]
    exact sum_mem fun q hq => sum_mem fun l _ => S.smul_mem (hpart s q hq K l (by omega)) _
  have hall : ∀ x (hx : x ∈ nodeAlgebra ρ i), (⟨x, hx⟩ : nodeAlgebra ρ i) ∈ S := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨⟨s, r⟩, rfl⟩ := hx; exact hgen s r
    | algebraMap r => exact S.algebraMap_mem r
    | add x y hx' hy' h₁ h₂ => exact S.add_mem h₁ h₂
    | mul x y hx' hy' h₁ h₂ => exact S.mul_mem h₁ h₂
  exact hall b b.2

end Quotient

/-- **The poles of `x^±_i(u)` are among the zeros and poles of the eigenvalues of `ξ_i(u)`.** -/
theorem IsPoleBound.poles_xSeq_subset_eigenSet (h : IsPoleBound ρ P K) (hħ : ħ ≠ 0) (s : Bool)
    (i : I) : RationalSeries.poles (xSeq ρ s i) ⊆ eigenSet ρ i := by
  intro p hps
  by_contra hp
  have hpP : p ∈ P i := (h s i).poles_subset hps
  have hne : ∀ t, p - sgn t * shift C ħ i i ∉ RationalSeries.poles (xSeq ρ t i) := fun t ht =>
    hp (by simpa using (pole_add_sub_mem_eigenSet hħ ht).1)
  set J := Ring.jacobson (nodeAlgebra ρ i)
  have : IsArtinianRing (nodeAlgebra ρ i) := IsArtinianRing.of_finite ℂ _
  obtain ⟨n, hn⟩ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  set Ξ := fun l => part (nodeXi ρ i) (P i) K p l
  set X' := fun (t : Bool) l => part (nodeX ρ i t) (P i) K p l
  have hxi : ∀ k l, K ≤ l + k → Ξ l ∈ J := by
    intro k
    induction k with
    | zero =>
      intro l hl
      rw [show Ξ l = 0 from part_eq_zero fun _ => by omega]
      exact zero_mem J
    | succ k ih =>
      intro l hl
      let φ := Ideal.Quotient.mkₐ ℂ J
      have hφ : φ (Ξ (l + 1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (ih (l + 1) (by omega))
      obtain ⟨N, hN⟩ := h.isNilpotent_xiPart hp l
      have hΞN : Ξ l ^ N = 0 := Subtype.ext (by
        rw [SubmonoidClass.coe_pow, show ((Ξ l : nodeAlgebra ρ i) : A) = xiPart ρ P K i p l from
          coe_evalSeq_nodeXi i _, hN]
        rfl)
      have hpow : ∀ (j : ℕ) b, ∃ b', φ (Ξ l) ^ j * φ b = φ b' * φ (Ξ l) ^ j := by
        intro j
        induction j with
        | zero => exact fun b => ⟨b, by simp⟩
        | succ j ihj =>
          intro b
          obtain ⟨b', hb'⟩ := h.exists_mul_eq φ hpP hne hφ b
          obtain ⟨b'', hb''⟩ := ihj b'
          exact ⟨b'', by rw [pow_succ, mul_assoc, hb', ← mul_assoc, hb'', mul_assoc, ← pow_succ]⟩
      have hnil : ∀ y, IsNilpotent (y * Ξ l) := by
        intro y
        have hyj : ∀ j, ∃ b', φ (y * Ξ l) ^ j = φ b' * φ (Ξ l) ^ j := by
          intro j
          induction j with
          | zero => exact ⟨1, by simp⟩
          | succ j ihj =>
            obtain ⟨b', hb'⟩ := ihj
            obtain ⟨b'', hb''⟩ := hpow j y
            exact ⟨b' * b'', by
              rw [pow_succ, hb', map_mul, mul_assoc, ← mul_assoc (φ (Ξ l) ^ j), hb'', mul_assoc,
                ← pow_succ, ← mul_assoc, map_mul]⟩
        obtain ⟨b', hb'⟩ := hyj N
        have hJ : (y * Ξ l) ^ N ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 (by
          change φ ((y * Ξ l) ^ N) = 0
          rw [map_pow, hb', ← map_pow, hΞN, map_zero, mul_zero])
        refine ⟨N * n, ?_⟩
        rw [pow_mul]
        have := Ideal.pow_mem_pow hJ n
        rw [hn] at this
        exact this
      rw [show J = Ideal.jacobson ⊥ from Ideal.jacobson_bot.symm, Ideal.mem_jacobson_iff]
      intro y
      obtain ⟨u, hu⟩ := (hnil y).isUnit_one_add
      refine ⟨↑u⁻¹, (Submodule.mem_bot _).2 ?_⟩
      have := u.inv_mul
      rw [hu, mul_add, mul_one, ← mul_assoc] at this
      rw [← this]
      abel
  have hall : ∀ k, ∀ t l, X' t l ∈ J ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro t l
      rw [Submodule.pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.1 (map_evalSeq_nodeX_eq_zero (Ideal.Quotient.mkₐ ℂ J)
        (Ideal.Quotient.eq_zero_iff_mem.2 (hxi K l (by omega))) t)
    | succ k ih =>
      intro t l
      have hcomm : Ξ l = X' true l * X' false 0 - X' false 0 * X' true l := by
        refine Subtype.ext ?_
        simp only [Ξ, X', part, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, coe_evalSeq_nodeX,
          coe_evalSeq_nodeXi]
        exact ((h.xPart_commutator i i p p l 0).trans (if_pos ⟨rfl, rfl⟩)).symm
      have hmul : ∀ x ∈ J ^ (k + 1), ∀ y ∈ J ^ (k + 1), x * y ∈ J ^ (k + 1 + 1) := by
        intro x hx y hy
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul hx (Ideal.pow_le_self (Nat.succ_ne_zero k) hy)
      refine Ideal.Quotient.eq_zero_iff_mem.1 (map_evalSeq_nodeX_eq_zero
        (Ideal.Quotient.mkₐ ℂ (J ^ (k + 1 + 1))) (Ideal.Quotient.eq_zero_iff_mem.2 ?_) t)
      change Ξ l ∈ J ^ (k + 1 + 1)
      rw [hcomm]
      exact sub_mem (hmul _ (ih true l) _ (ih false 0)) (hmul _ (ih false 0) _ (ih true l))
  refine (h s i).notMem_poles (fun l => ?_) hps
  have hle : J ^ (n + 1) ≤ J ^ n := Ideal.pow_le_pow_right n.le_succ
  have h0 := hle (hall n s l)
  rw [hn] at h0
  exact (coe_evalSeq_nodeX (ρ := ρ) i s _).symm.trans (congrArg Subtype.val
    (show X' s l = 0 from (Submodule.mem_bot _).1 h0))

section Unit

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  {ρ : Yangian C ħ →ₐ[ℂ] A}

/-- **Off the zeros and poles of its eigenvalues `ξ_i(u)` is invertible.** -/
theorem IsPoleBound.isUnit_xiCartan (h : IsPoleBound ρ P K) {i : I} {u : ℂ} (hu : u ∉ P i)
    (hu' : u ∉ eigenSet ρ i) : IsUnit (xiCartan ρ P K i u) := by
  set c := xiCartan ρ P K i u with hc
  by_contra hunit
  have hinj : ¬ Function.Injective (LinearMap.mulLeft ℂ c) := fun hinj => hunit (by
    obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.1 hinj 1
    exact IsUnit.of_mul_eq_one d hd)
  obtain ⟨z, hz, hz0⟩ : ∃ z, c * z = 0 ∧ z ≠ 0 := by
    simpa [injective_iff_map_eq_zero] using hinj
  obtain ⟨v, hv, hv0, hev⟩ := exists_jointEigenvector
    (fun r => LinearMap.mulLeft ℂ (xiSeq ρ i r))
    (fun k k' => LinearMap.ext fun x => by simp [← mul_assoc, (xiSeq_commute ρ i i k k').eq])
    (LinearMap.ker (LinearMap.mulLeft ℂ (c : A)))
    (fun hb => hz0 (Subtype.ext ((Submodule.eq_bot_iff _).1 hb z (congrArg Subtype.val hz))))
    (fun r w hw => by
      simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hw ⊢
      rw [← mul_assoc, show (c : A) * xiSeq ρ i r = xiSeq ρ i r * c from
        (cartan_commute ρ c (xiElt ρ i r)).eq, mul_assoc, hw, mul_zero])
  choose γ hγ using hev
  have hγ' : ∀ r, xiSeq ρ i r * v = γ r • v := hγ
  have hγa : IsAdapted γ (P i) K := fun g => smul_left_injective ℂ hv0 (by
    simp only [← evalSeq_mul_of_forall hγ', h.xiSeq_adapted i g, zero_mul, zero_smul])
  refine hu' ⟨γ, v, hv0, hγ', .inr (smul_left_injective ℂ hv0 ?_)⟩
  have hcv : (c : A) * v = 0 := hv
  rw [hc, coe_xiCartan, xiVal, show (∑ p ∈ P i, ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ •
      xiPart ρ P K i p l) = evalSeq (xiSeq ρ i) (resolvent (P i) K u) from
    (evalSeq_resolvent _ u).symm, add_mul, one_mul, smul_mul_assoc,
    evalSeq_mul_of_forall hγ'] at hcv
  simpa [add_smul, hγa.value_eq hu, mul_smul] using hcv

end Unit

end QuantumGroup.GTL
