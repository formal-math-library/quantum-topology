/-
Lusztig's braid operators on a quantum group: the Serre relations of their values and the
resulting algebra automorphisms.
-/
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.QuantumGroup.Reducibility.Vanishing
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.QuantumGroup.Triangular

/-!
# Lusztig's braid operators `T_i` on `U_q(𝔤)`

For a Cartan datum of finite type and `q` not a root of unity, the values `Uq.braidE i j`,
`Uq.braidF i j` and `K_(s_i μ)` of Lusztig's braid operator `T_i` on the generators of
`U_q(𝔤)` (with torus the root lattice) satisfy all the defining relations, so that `T_i` is an
algebra endomorphism `Uq.braidHom`, and in fact an automorphism `Uq.braid`.  The relations other
than the quantum Serre relations are `Uq.isPreRep_braid`; this file proves the Serre relations
and the bijectivity.

## Main results

* `Words.qSerre_e_eq_zero_of_isPreRep`, `Words.qSerre_f_eq_zero_of_isPreRep`: operators on a
  finite-dimensional space that satisfy the relations of `U_q(𝔤)` other than the Serre relations
  satisfy the Serre relations as well, because the Serre elements lie in the radical of the form
  on words.
* `Uq.eq_zero_of_mem_posPart_of_forall_rep`, `Uq.eq_zero_of_mem_negPart_of_forall_rep`: the
  finite-dimensional representations separate the elements of `U⁺` and of `U⁻`.
* `IsString.twAd_mul_qString_eq_zero`: the Serre relation between `f K` and the top of a string,
  in the setting of the string lemmas.
* `Uq.qSerre_braidE`, `Uq.qSerre_braidF`: the values of `T_i` satisfy the quantum Serre
  relations.  For the pair `(i, l)` this is the string computation; for a pair `(j, i)` the
  first twisted commutator is a multiple of a string element, so that the Serre element lies in
  `U⁺` (or `U⁻`), as it does for the pairs `(j, l)` without `i`; there it vanishes because it
  vanishes in every finite-dimensional representation.
* `Uq.isRep_braid`, `Uq.braidHom` with `Uq.braidHom_E`, `Uq.braidHom_F`, `Uq.braidHom_K`: the
  algebra endomorphism `T_i`.
* `IsString.twAd_mul_qString`, `Uq.exists_braidHom_qString_E`, `Uq.exists_braidHom_qString_F`:
  `T_i` takes the `s`-th element of the string of `E_j` under `E_i` with the inverse twists
  `q_i^(-a_ij - 2u)` to a nonzero multiple of the element of index `-a_ij - s` of the string
  with the twists `q_i^(a_ij + 2u)`, and likewise for the `F`s.
* `Uq.bijective_braidHom`, `Uq.braid`: `T_i` is an algebra automorphism.  With the
  anti-automorphism `σ` that fixes the `E_j`, `F_j` and inverts the `K_μ`, the composite
  `T_i ∘ σ T_i σ` rescales the generators `E_j`, `F_j` and fixes the `K_μ`, so it is bijective,
  and so is its conjugate `σ T_i σ ∘ T_i` by `σ`.
* `Uq.braid_symm_K`, `Uq.braid_symm_E_self`, `Uq.braid_symm_F_self`, `Uq.exists_braid_symm_E`,
  `Uq.exists_braid_symm_F`, `Uq.braid_symm_E_mem_posPart`, `Uq.braid_symm_F_mem_negPart`: the
  values of the inverse of `T_i` on the generators.
-/

namespace QuantumGroup

open Triangular

namespace Words

section TwistedEval

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- Evaluation turns iterated twisted commutators of left multiplications by letters into
iterated twisted commutators of the values of the letters. -/
theorem eval_twAd_consL (a : I → A) (i j : I) (ts : List k) (y : List I →₀ k) :
    eval a (twAd (consL i : Module.End k (List I →₀ k)) ts (consL j) y) =
      twAd (a i) ts (a j) * eval a y := by
  induction ts generalizing y with
  | nil => rw [twAd_nil, twAd_nil, eval_consL]
  | cons t ts ih =>
    rw [twAd_cons, twAd_cons, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply, map_sub, map_smul, eval_consL, ih, ih, eval_consL, sub_mul,
      smul_mul_assoc, mul_assoc, mul_assoc]

end TwistedEval

section FiniteDimensional

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V]
  {e f : I → Module.End k V} {g : Λ → Module.End k V}
  [Fintype I] [DecidableEq I] [FiniteDimensional k V]

/-- In a finite-dimensional representation of the relations of `U_q(𝔤)` other than the Serre
relations, for a datum of finite type and `q` not a root of unity, the raising operators
satisfy the quantum Serre relations: the Serre element of the span of words lies in the
radical of the form. -/
theorem qSerre_e_eq_zero_of_isPreRep (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hR : ∀ i, ∃ wt : Λ →+ ℤ, wt (R.root i) ≠ 0) (h : IsPreRep (preDatum q R) e f g)
    {i j : I} (hij : i ≠ j) : qSerre k (q ^ C.d i) (C.serreExp i j) (e i) (e j) = 0 := by
  set D := Uq.serreDatum k q R with hD
  set s : List I →₀ k := D.serre i j (fOp k k i) (fOp k k j) (Finsupp.single [] 1) with hs
  have h1 : s ∈ radical q C :=
    serreSub_le_radical q R hq hR (serreSub_gen_mem D hij [] (Finsupp.single [] 1))
  have h2 : s ∈ wt k (0 + ((serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)).length •
      ({i} : Multiset I) + {j})) :=
    (isHomogOp_twAd (isHomogOp_fOp i) (isHomogOp_fOp j) _).apply_mem (single_mem_wt [] 1)
  have h3 := eval_e_eq_zero_of_mem_radical hC hq h h2 h1
  have h4 : eval e s = D.serre i j (e i) (e j) := by
    have := eval_twAd_consL e i j (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j))
      (Finsupp.single [] (1 : k))
    rw [eval_single, List.map_nil, List.prod_nil, one_smul, mul_one] at this
    exact this
  rw [← Uq.serreDatum_serre (k := k) (q := q) (R := R) hij, ← h4, h3]

/-- The lowering operators of such a representation satisfy the quantum Serre relations. -/
theorem qSerre_f_eq_zero_of_isPreRep (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hR : ∀ i, ∃ wt : Λ →+ ℤ, wt (R.root i) ≠ 0) (h : IsPreRep (preDatum q R) e f g)
    {i j : I} (hij : i ≠ j) : qSerre k (q ^ C.d i) (C.serreExp i j) (f i) (f j) = 0 :=
  qSerre_e_eq_zero_of_isPreRep hC hq hR h.swap hij

end FiniteDimensional

section Range

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The values of the combinations of words at a family `a` are closed under multiplication. -/
theorem exists_eval_eq_mul (a : I → A) (x y : List I →₀ k) :
    ∃ z : List I →₀ k, eval a z = eval a x * eval a y := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, zero_mul]⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨z₁, hz₁⟩ := h₁
    obtain ⟨z₂, hz₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [map_add, map_add, hz₁, hz₂, add_mul]⟩
  | single w c =>
    induction w with
    | nil => exact ⟨c • y, by rw [map_smul, eval_single, List.map_nil, List.prod_nil,
        smul_mul_assoc, one_mul]⟩
    | cons j w ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨consL j z, ?_⟩
      rw [eval_consL, hz, eval_single, eval_single, List.map_cons, List.prod_cons,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc]

/-- Every element of the subalgebra generated by a family `a` is the value at `a` of a
combination of words. -/
theorem exists_eval_eq_of_mem_adjoin (a : I → A) {x : A}
    (hx : x ∈ Algebra.adjoin k (Set.range a)) : ∃ y : List I →₀ k, eval a y = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨Finsupp.single [i] 1, by simp⟩
  | algebraMap r =>
    exact ⟨Finsupp.single [] r, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact exists_eval_eq_mul a x' y'

end Range

end Words

section Generic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- Multiplying all the twists by a scalar multiplies the first one. -/
theorem map_mul_serreTwists (c p a : k) (m : ℕ) :
    (serreTwists c p m).map (· * a) = serreTwists (c * a) p m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [serreTwists_succ, List.map_cons, ih, serreTwists_succ]
    congr 1
    ring

/-- Iterated twisted commutators of elements of a subalgebra lie in the subalgebra. -/
theorem twAd_mem (S : Subalgebra k A) {x z : A} (hx : x ∈ S) (hz : z ∈ S) (ts : List k) :
    twAd x ts z ∈ S := by
  induction ts with
  | nil => exact hz
  | cons t ts ih =>
    rw [twAd_cons]
    exact S.sub_mem (S.mul_mem hx ih) (S.smul_mem (S.mul_mem ih hx) t)

/-- The right-handed iterated twisted commutator with twists `ρ, ρ p, …` is a multiple of the
left-handed one with the inverse twists. -/
theorem twAdR_serreTwists_eq_smul {ρ ρ' p p' : k} (hρ : ρ * ρ' = 1) (hp : p * p' = 1) (x z : A)
    (m : ℕ) :
    twAdR x (serreTwists ρ p m) z =
      (∏ u ∈ Finset.range m, -(ρ * p ^ u)) • twAd x (serreTwists ρ' p' m) z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p ^ m * p' ^ m = 1 := by rw [← mul_pow, hp, one_pow]
    have h2 : ρ * p ^ m * (ρ' * p' ^ m) = 1 := by
      linear_combination (p ^ m * p' ^ m) * hρ + h1
    have h3 : (∏ u ∈ Finset.range m, -(ρ * p ^ u)) * -(ρ * p ^ m) * (ρ' * p' ^ m) =
        -∏ u ∈ Finset.range m, -(ρ * p ^ u) := by
      linear_combination (-∏ u ∈ Finset.range m, -(ρ * p ^ u)) * h2
    rw [serreTwists_succ, twAdR_cons, ih, serreTwists_succ, twAd_cons, Finset.prod_range_succ,
      smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, smul_smul, h3]
    module

/-- A linear map that reverses products carries iterated twisted commutators to right-handed
ones. -/
theorem map_twAd_of_map_mul_rev {B : Type*} [Ring B] [Algebra k B] (σ : A →ₗ[k] B)
    (hσ : ∀ x y, σ (x * y) = σ y * σ x) (x z : A) (ts : List k) :
    σ (twAd x ts z) = twAdR (σ x) ts (σ z) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [twAd_cons, twAdR_cons, map_sub, map_smul, hσ, hσ, ih]

namespace IsString

variable {p p' ρ ρ' c : k} {x f K K' z : A}

/-- **The Serre relation between `f K` and the top of a string.**  The iterated twisted
commutator of `f K` with twists `ρ, ρ p, …, ρ p^r` kills the `r`-th element of the raising
string of `z`. -/
theorem twAd_mul_qString_eq_zero (h : IsString p p' ρ ρ' c x f K K' z) (r : ℕ) :
    twAd (f * K) (serreTwists ρ p (r + 1)) (qString ρ p x z r) = 0 := by
  have h1 : p ^ r * p' ^ r = 1 := by rw [← mul_pow, h.p_mul, one_pow]
  have h2 : ρ * p ^ r * (ρ' * p' ^ r) = 1 := by
    linear_combination (p ^ r * p' ^ r) * h.ρ_mul + h1
  have h3 : ρ * (ρ' * p' ^ r) = 1 * p' ^ r := by
    linear_combination (p' ^ r) * h.ρ_mul
  have h4 : p' * p = 1 := by rw [mul_comm, h.p_mul]
  rw [twAd_mul_right h.K_f (h.K_mul_qString r) h2, map_mul_serreTwists, h3,
    twAd_perm _ _ (serreTwists_perm 1 p' p h4 r), h.twAd_f_qString_eq_zero, zero_mul, smul_zero]

/-- The first twisted commutator of the `r`-th element of a raising string with `f K`, for the
twist `ρ` with `ρ² p^r = 1`, is a multiple of the previous element of the string. -/
theorem exists_qString_mul_mul_sub (h : IsString p p' ρ ρ' c x f K K' z) (r : ℕ)
    (hr : ρ * (ρ * p ^ r) = 1) :
    ∃ a : k, qString ρ p x z r * (f * K) - ρ • (f * K * qString ρ p x z r) =
      a • qString ρ p x z (r - 1) := by
  cases r with
  | zero =>
    refine ⟨0, ?_⟩
    have h0 : z * f = f * z + 0 * K' := by rw [zero_mul, add_zero, h.z_f]
    rw [qString_zero, zero_smul]
    refine mul_mul_sub_smul_mul_mul h0 h.K_z ?_ h.K'_mul
    rw [pow_zero, mul_one] at hr
    exact hr
  | succ r =>
    refine ⟨stringCoeff ρ ρ' p p' c (r + 1), ?_⟩
    have h0 := h.qString_succ_mul_f r
    rw [← smul_mul_assoc] at h0
    exact mul_mul_sub_smul_mul_mul h0 (h.K_mul_qString (r + 1)) hr h.K'_mul

/-- **Lowering the top of a string by `f K`.**  For `ρ² p^r = 1`, the iterated twisted
commutator of `f K` with the inverse twists `ρ', ρ' p', …, ρ' p'^(s-1)` takes the `r`-th element
of the raising string of `z` to a multiple of its `(r - s)`-th element. -/
theorem twAd_mul_qString (h : IsString p p' ρ ρ' c x f K K' z) {r : ℕ}
    (hr : ρ * (ρ * p ^ r) = 1) {s : ℕ} (hs : s ≤ r) :
    twAd (f * K) (serreTwists ρ' p' s) (qString ρ p x z r) =
      ((∏ u ∈ Finset.range s, (ρ * p ^ r * p' ^ u)) *
        ∏ u ∈ Finset.range s, -stringCoeff ρ ρ' p p' c (r - s + u + 1)) •
        qString ρ p x z (r - s) := by
  have h1 : p ^ r * p' ^ r = 1 := by rw [← mul_pow, h.p_mul, one_pow]
  have h2 : ρ * p ^ r * (ρ' * p' ^ r) = 1 := by
    linear_combination (p ^ r * p' ^ r) * h.ρ_mul + h1
  have h3 : ρ' * (ρ' * p' ^ r) = 1 := by
    linear_combination (-(ρ' * ρ' * p' ^ r)) * hr +
      ((ρ * ρ' + 1) * (p ^ r * p' ^ r)) * h.ρ_mul + h1
  have h4 : K' ^ s * K ^ s = 1 := by
    have hc : Commute K' K := by
      show K' * K = K * K'
      rw [h.K'_mul, h.K_mul]
    rw [← hc.mul_pow, h.K'_mul, one_pow]
  have h5 : qString ρ p x z r = qString ρ p x z (r - s + s) := by rw [Nat.sub_add_cancel hs]
  rw [twAd_mul_right h.K_f (h.K_mul_qString r) h2, map_mul_serreTwists, h3, length_serreTwists]
  conv_lhs => rw [h5, h.twAd_f_qString s (r - s)]
  rw [smul_mul_assoc, mul_assoc, h4, mul_one, smul_smul]

end IsString

end Generic

section Scalars

variable {k : Type*} [Field k]

/-- The scalars of the commutators of the elements of the string of `E_j` under `E_i` with
`F_i` do not vanish below the top of the string, when `v` is not a root of unity. -/
theorem stringCoeff_succ_ne_zero {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {a : ℤ} {r t : ℕ}
    (ha : a = -(r : ℤ)) (ht : t < r) :
    stringCoeff ((v ^ a : kˣ) : k) ((v ^ (-a) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k)
      ((v ^ (-2 : ℤ) : kˣ) : k) (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹) (t + 1) ≠ 0 := by
  have hp : ((v ^ (2 : ℤ) : kˣ) : k) * ((v ^ (-2 : ℤ) : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  have hρ : ((v ^ a : kˣ) : k) * ((v ^ (-a) : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  have h1 := stringCoeff_succ_mul (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹) hp hρ t
  intro h0
  rw [h0, zero_mul] at h1
  have hc : ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ ≠ 0 := by
    have := KBinomial.sub_inv_ne_zero hv
    rw [← Units.val_inv_eq_inv_val] at this
    exact inv_ne_zero this
  have hS : ∑ a ∈ Finset.range (t + 1), ((v ^ (2 : ℤ) : kˣ) : k) ^ a ≠ 0 := by
    intro hS
    have h2 := mul_geom_sum ((v ^ (2 : ℤ) : kˣ) : k) (t + 1)
    rw [hS, mul_zero] at h2
    have h3 : (v ^ (2 : ℤ)) ^ (t + 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.mp h2.symm
    rw [← zpow_natCast, ← zpow_mul] at h3
    have h4 : v ^ (2 * (t + 1)) = 1 := by
      rw [← zpow_natCast]
      convert h3 using 2
      push_cast
      ring
    exact hv _ (by omega) h4
  have hT : (1 : k) - ((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ t * ((v ^ a : kˣ) : k) ≠
      0 := by
    intro hT
    have h3 : v ^ a * (v ^ (2 : ℤ)) ^ t * v ^ a = 1 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
      exact (sub_eq_zero.mp hT).symm
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add, ha] at h3
    have h4 : v ^ (2 * (r - t)) = 1 := by
      rw [← inv_inj, inv_one, ← zpow_natCast, ← zpow_neg]
      convert h3 using 2
      omega
    exact hv _ (by omega) h4
  rcases mul_eq_zero.mp h1.symm with h5 | h5
  · rcases mul_eq_zero.mp (neg_eq_zero.mp h5) with h6 | h6
    · exact hc h6
    · exact hS h6
  · exact hT h5

end Scalars

namespace Uq

section Faithful

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- **Finite-dimensional representations separate the elements of the positive part**, for a
datum of finite type and `q` not a root of unity. -/
theorem eq_zero_of_mem_posPart_of_forall_rep (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ posPart k q (RootDatum.rootLattice C))
    (h : ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V), ρ x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := Words.exists_eval_eq_of_mem_adjoin _ hx
  exact eval_E_eq_zero_of_forall_rep hC hq h

/-- **Finite-dimensional representations separate the elements of the negative part**, for a
datum of finite type and `q` not a root of unity. -/
theorem eq_zero_of_mem_negPart_of_forall_rep (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ negPart k q (RootDatum.rootLattice C))
    (h : ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V), ρ x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := Words.exists_eval_eq_of_mem_adjoin _ hx
  have h1 : chevalleyHom k q (RootDatum.rootLattice C)
      (Words.eval (E k q (RootDatum.rootLattice C)) y) =
      Words.eval (F k q (RootDatum.rootLattice C)) y := by
    rw [Words.map_eval]
    simp only [chevalleyHom_E]
  have h2 : Words.eval (E k q (RootDatum.rootLattice C)) y = 0 := by
    refine eval_E_eq_zero_of_forall_rep hC hq fun V _ _ _ ρ => ?_
    have h3 := h V (ρ.comp (chevalleyHom k q (RootDatum.rootLattice C)))
    rw [AlgHom.comp_apply, Words.map_eval] at h3
    simp only [chevalleyHom_F] at h3
    exact h3
  rw [← h1, h2, map_zero]

end Faithful

section Serre

open Finsupp

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

omit [DecidableEq I] in
/-- The exponent of the quantum Serre relation for the pair `(i, j)` is `-a_ij + 1`. -/
theorem serreExp_eq_toNat_add_one {i j : I} (hij : i ≠ j) :
    C.serreExp i j = (-C.cartan i j).toNat + 1 := by
  have := C.cartan_nonpos i j hij
  unfold CartanDatum.serreExp
  omega

omit [DecidableEq I] in
/-- The first twist of the quantum Serre relation for the pair `(i, j)` is `q_i ^ (a_ij)`. -/
theorem one_sub_toNat_add_one {i j : I} (hij : i ≠ j) :
    (1 : ℤ) - ((-C.cartan i j).toNat + 1 : ℕ) = C.cartan i j := by
  have := C.cartan_nonpos i j hij
  omega

omit [DecidableEq I] in
/-- The twist `ρ = q_i ^ (a_ij)` of the string of `E_j` under `E_i` and its length `r = -a_ij`
satisfy `ρ² (q_i²)^r = 1`. -/
theorem zpow_cartan_mul_self {i j : I} (hij : i ≠ j) :
    (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) * ((((q ^ C.d i) ^ C.cartan i j : kˣ) : k) *
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) ^ (-C.cartan i j).toNat) = 1 := by
  have h := C.cartan_nonpos i j hij
  generalize q ^ C.d i = v
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast (v ^ (2 : ℤ)),
    ← zpow_mul, ← zpow_add, ← zpow_add, Int.toNat_of_nonneg (neg_nonneg.mpr h)]
  have : C.cartan i j + (C.cartan i j + 2 * -C.cartan i j) = 0 := by ring
  rw [this, zpow_zero, Units.val_one]

omit [DecidableEq I] in
/-- The elements of the string of `E_j` under `E_i` lie in the positive part. -/
theorem stringE_mem_posPart (i j : I) (m : ℕ) :
    stringE k q C i j m ∈ posPart k q (RootDatum.rootLattice C) :=
  twAd_mem (posPart k q (RootDatum.rootLattice C)) (Algebra.subset_adjoin ⟨i, rfl⟩)
    (Algebra.subset_adjoin ⟨j, rfl⟩) _

omit [DecidableEq I] in
/-- The elements of the string of `F_j` under `F_i` lie in the negative part. -/
theorem stringF_mem_negPart (i j : I) (m : ℕ) :
    stringF k q C i j m ∈ negPart k q (RootDatum.rootLattice C) :=
  twAd_mem (negPart k q (RootDatum.rootLattice C)) (Algebra.subset_adjoin ⟨i, rfl⟩)
    (Algebra.subset_adjoin ⟨j, rfl⟩) _

/-- The value of `T_i` on `E_j`, `j ≠ i`, lies in the positive part. -/
theorem braidE_mem_posPart {i j : I} (hj : j ≠ i) :
    braidE k q C i j ∈ posPart k q (RootDatum.rootLattice C) := by
  rw [braidE, if_neg hj]
  exact Subalgebra.smul_mem _ (stringE_mem_posPart i j _) _

/-- The value of `T_i` on `F_j`, `j ≠ i`, lies in the negative part. -/
theorem braidF_mem_negPart {i j : I} (hj : j ≠ i) :
    braidF k q C i j ∈ negPart k q (RootDatum.rootLattice C) := by
  rw [braidF, if_neg hj]
  exact Subalgebra.smul_mem _ (stringF_mem_negPart i j _) _

/-- The quantum Serre relation between the values of `T_i` on `E_i` and on `E_l`, `l ≠ i`. -/
theorem qSerre_braidE_self_left {i l : I} (hil : i ≠ l) :
    qSerre k (q ^ C.d i) (C.serreExp i l) (braidE k q C i i) (braidE k q C i l) = 0 := by
  rw [qSerre_eq_twAd, serreExp_eq_toNat_add_one hil, one_sub_toNat_add_one hil, braidE,
    if_pos rfl, braidE, if_neg (Ne.symm hil), ← neg_one_smul k (F k q _ i * K k q _ _),
    twAd_smul_smul, stringE, (isString_E hil).twAd_mul_qString_eq_zero, smul_zero]

/-- The quantum Serre relation between the values of `T_i` on `F_i` and on `F_l`, `l ≠ i`. -/
theorem qSerre_braidF_self_left {i l : I} (hil : i ≠ l) :
    qSerre k (q ^ C.d i) (C.serreExp i l) (braidF k q C i i) (braidF k q C i l) = 0 := by
  rw [qSerre_eq_twAd, serreExp_eq_toNat_add_one hil, one_sub_toNat_add_one hil, braidF,
    if_pos rfl, braidF, if_neg (Ne.symm hil), (isString_E hil).K'_x, ← neg_smul,
    twAd_smul_smul, stringF, (isString_F hil).twAd_mul_qString_eq_zero, smul_zero]

/-- The quantum Serre element of the values of `T_i` on `E_j`, `j ≠ i`, and on `E_i` lies in
the positive part: its first twisted commutator is a multiple of an element of the string of
`E_j` under `E_i`. -/
theorem qSerre_braidE_self_right_mem {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d j) (C.serreExp j i) (braidE k q C i j) (braidE k q C i i) ∈
      posPart k q (RootDatum.rootLattice C) := by
  obtain ⟨a, ha⟩ := (isString_E (k := k) (q := q) (C := C) hij).exists_qString_mul_mul_sub _
    (zpow_cartan_mul_self hij)
  have h1 := zpow_d_cartan_comm (q := q) (C := C) i j 1
  rw [one_mul, one_mul] at h1
  rw [qSerre_eq_twAd, serreExp_eq_toNat_add_one (Ne.symm hij), one_sub_toNat_add_one (Ne.symm hij),
    h1, twAd_serreTwists_succ']
  refine twAd_mem _ (braidE_mem_posPart (Ne.symm hij)) ?_ _
  have h2 : braidE k q C i j * braidE k q C i i -
      (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) • (braidE k q C i i * braidE k q C i j) =
      (-(qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹ * a) •
        stringE k q C i j ((-C.cartan i j).toNat - 1) := by
    rw [mul_smul, stringE, ← ha, braidE, if_neg (Ne.symm hij), braidE, if_pos rfl, stringE]
    simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, neg_smul, smul_sub,
      sub_neg_eq_add]
    rw [smul_comm (((q ^ C.d i) ^ C.cartan i j : kˣ) : k)]
  rw [h2]
  exact Subalgebra.smul_mem _ (stringE_mem_posPart i j _) _

/-- The quantum Serre element of the values of `T_i` on `F_j`, `j ≠ i`, and on `F_i` lies in
the negative part: its first twisted commutator is a multiple of an element of the string of
`F_j` under `F_i`. -/
theorem qSerre_braidF_self_right_mem {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d j) (C.serreExp j i) (braidF k q C i j) (braidF k q C i i) ∈
      negPart k q (RootDatum.rootLattice C) := by
  obtain ⟨a, ha⟩ := (isString_F (k := k) (q := q) (C := C) hij).exists_qString_mul_mul_sub _
    (zpow_cartan_mul_self hij)
  have h1 := zpow_d_cartan_comm (q := q) (C := C) i j 1
  rw [one_mul, one_mul] at h1
  rw [qSerre_eq_twAd, serreExp_eq_toNat_add_one (Ne.symm hij), one_sub_toNat_add_one (Ne.symm hij),
    h1, twAd_serreTwists_succ']
  refine twAd_mem _ (braidF_mem_negPart (Ne.symm hij)) ?_ _
  have h2 : braidF k q C i j * braidF k q C i i -
      (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) • (braidF k q C i i * braidF k q C i j) =
      (-((-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat *
        (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹) *
        (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) * a) •
        stringF k q C i j ((-C.cartan i j).toNat - 1) := by
    rw [mul_smul, stringF, ← ha, braidF, if_neg (Ne.symm hij), braidF, if_pos rfl, stringF,
      (isString_E hij).K'_x]
    simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, neg_smul, smul_sub,
      sub_neg_eq_add, mul_smul]
    rw [smul_comm (((q ^ C.d i) ^ C.cartan i j : kˣ) : k)]
    module
  rw [h2]
  exact Subalgebra.smul_mem _ (stringF_mem_negPart i j _) _

end Serre

section SerreRep

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- **The values of `T_i` on the `E_j` satisfy the quantum Serre relations**, for a datum of
finite type and `q` not a root of unity: for the pair `(i, l)` by the string computation, and
for the other pairs because the Serre element lies in the positive part and vanishes in every
finite-dimensional representation. -/
theorem qSerre_braidE (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    {j l : I} (hjl : j ≠ l) :
    qSerre k (q ^ C.d j) (C.serreExp j l) (braidE k q C i j) (braidE k q C i l) = 0 := by
  by_cases hj : j = i
  · subst hj
    exact qSerre_braidE_self_left hjl
  · refine eq_zero_of_mem_posPart_of_forall_rep hC hq ?_ fun V _ _ _ ρ => ?_
    · by_cases hl : l = i
      · subst hl
        exact qSerre_braidE_self_right_mem (Ne.symm hj)
      · rw [qSerre_eq_twAd]
        exact twAd_mem _ (braidE_mem_posPart hj) (braidE_mem_posPart hl) _
    · rw [map_qSerre]
      exact Words.qSerre_e_eq_zero_of_isPreRep hC hq
        (fun i => LatticeDatum.exists_weight_root_ne_zero C i)
        (Words.isPreRep_map ρ (isPreRep_braid hq i)) hjl

/-- **The values of `T_i` on the `F_j` satisfy the quantum Serre relations**, for a datum of
finite type and `q` not a root of unity. -/
theorem qSerre_braidF (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    {j l : I} (hjl : j ≠ l) :
    qSerre k (q ^ C.d j) (C.serreExp j l) (braidF k q C i j) (braidF k q C i l) = 0 := by
  by_cases hj : j = i
  · subst hj
    exact qSerre_braidF_self_left hjl
  · refine eq_zero_of_mem_negPart_of_forall_rep hC hq ?_ fun V _ _ _ ρ => ?_
    · by_cases hl : l = i
      · subst hl
        exact qSerre_braidF_self_right_mem (Ne.symm hj)
      · rw [qSerre_eq_twAd]
        exact twAd_mem _ (braidF_mem_negPart hj) (braidF_mem_negPart hl) _
    · rw [map_qSerre]
      exact Words.qSerre_f_eq_zero_of_isPreRep hC hq
        (fun i => LatticeDatum.exists_weight_root_ne_zero C i)
        (Words.isPreRep_map ρ (isPreRep_braid hq i)) hjl

open Triangular in
/-- **The values of `T_i` satisfy all the relations of `U_q(𝔤)`.** -/
theorem isRep_braid (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    IsRep (serreDatum k q (RootDatum.rootLattice C)) (braidE k q C i) (braidF k q C i)
      (fun μ => K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) where
  toIsPreRep := isPreRep_braid hq i
  serre_e j l hjl := by
    rw [serreDatum_serre hjl]
    exact qSerre_braidE hC hq i hjl
  serre_f j l hjl := by
    rw [serreDatum_serre hjl]
    exact qSerre_braidF hC hq i hjl

variable (k q) in
/-- **Lusztig's braid operator `T_i`** on `U_q(𝔤)`, as an algebra endomorphism: it sends `K_μ`
to `K_(s_i μ)`, `E_i` to `-F_i K_i`, `F_i` to `-K_i⁻¹ E_i` and `E_j`, `F_j` for `j ≠ i` to the
normalised tops of their strings under `E_i`, `F_i`. -/
noncomputable def braidHom (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  liftOfIsRep (isRep_braid hC hq i)

/-- The value of `T_i` on `E_j`. -/
@[simp] theorem braidHom_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i j : I) :
    braidHom k q hC hq i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j :=
  liftOfIsRep_E _ j

/-- The value of `T_i` on `F_j`. -/
@[simp] theorem braidHom_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i j : I) :
    braidHom k q hC hq i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j :=
  liftOfIsRep_F _ j

/-- The value of `T_i` on `K_μ`. -/
@[simp] theorem braidHom_K (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (μ : I →₀ ℤ) :
    braidHom k q hC hq i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) :=
  liftOfIsRep_K _ μ

end SerreRep

section Inverse

open Finsupp

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- **The braid operator on the strings with inverse twists.**  `T_i` takes the `s`-th element
of the string of `E_j` under `E_i` with the inverse twists `q_i^(-a_ij - 2u)` to a nonzero
multiple of the element of index `-a_ij - s` of the string with twists `q_i^(a_ij + 2u)`. -/
theorem exists_braidHom_qString_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) {s : ℕ} (hs : s ≤ (-C.cartan i j).toNat) :
    ∃ c : k, c ≠ 0 ∧ braidHom k q hC hq i (qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k)
        (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) (E k q (RootDatum.rootLattice C) i)
        (E k q (RootDatum.rootLattice C) j) s) =
      c • stringE k q C i j ((-C.cartan i j).toNat - s) := by
  have hv := pow_d_ne_one (C := C) hq i
  have har : C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) := by
    have := C.cartan_nonpos i j hij
    omega
  refine Exists.intro ?c (And.intro ?hne ?heq)
  case heq =>
    rw [stringE, qString, map_twAd, braidHom_E, braidHom_E, braidE, if_pos rfl, braidE,
      if_neg (Ne.symm hij), ← neg_one_smul k (F k q _ i * K k q _ _), twAd_smul_smul,
      length_serreTwists, stringE,
      (isString_E hij).twAd_mul_qString (zpow_cartan_mul_self hij) hs, smul_smul]
  case hne =>
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (inv_ne_zero (KBinomial.qFactorial_ne_zero hv _))) (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun u _ => mul_ne_zero (mul_ne_zero (Units.ne_zero _)
        (pow_ne_zero _ (Units.ne_zero _))) (pow_ne_zero _ (Units.ne_zero _))
    · refine Finset.prod_ne_zero_iff.mpr fun u hu => neg_ne_zero.mpr ?_
      exact stringCoeff_succ_ne_zero hv har (by have := Finset.mem_range.mp hu; omega)

/-- **The braid operator on the strings with inverse twists**, for the `F`s: `T_i` takes the
`s`-th element of the string of `F_j` under `F_i` with the inverse twists to a nonzero multiple
of the element of index `-a_ij - s` of the string with the twists `q_i^(a_ij + 2u)`. -/
theorem exists_braidHom_qString_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) {s : ℕ} (hs : s ≤ (-C.cartan i j).toNat) :
    ∃ c : k, c ≠ 0 ∧ braidHom k q hC hq i (qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k)
        (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) (F k q (RootDatum.rootLattice C) i)
        (F k q (RootDatum.rootLattice C) j) s) =
      c • stringF k q C i j ((-C.cartan i j).toNat - s) := by
  have hv := pow_d_ne_one (C := C) hq i
  have har : C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) := by
    have := C.cartan_nonpos i j hij
    omega
  refine Exists.intro ?c (And.intro ?hne ?heq)
  case heq =>
    rw [stringF, qString, map_twAd, braidHom_F, braidHom_F, braidF, if_pos rfl, braidF,
      if_neg (Ne.symm hij), (isString_E hij).K'_x, ← neg_smul, twAd_smul_smul,
      length_serreTwists, stringF,
      (isString_F hij).twAd_mul_qString (zpow_cartan_mul_self hij) hs, smul_smul]
  case hne =>
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _)))
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _)))
        (inv_ne_zero (KBinomial.qFactorial_ne_zero hv _)))) (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun u _ => mul_ne_zero (mul_ne_zero (Units.ne_zero _)
        (pow_ne_zero _ (Units.ne_zero _))) (pow_ne_zero _ (Units.ne_zero _))
    · refine Finset.prod_ne_zero_iff.mpr fun u hu => neg_ne_zero.mpr ?_
      exact stringCoeff_succ_ne_zero hv har (by have := Finset.mem_range.mp hu; omega)

end Inverse

section Bijective

open Finsupp

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

omit [Fintype I] [DecidableEq I] in
/-- The anti-automorphism `σ` takes the string of `E_j` under `E_i` to a multiple of the string
with the inverse twists. -/
theorem sigma_stringE {i j : I} (hij : i ≠ j) (m : ℕ) :
    sigma k q _ (stringE k q C i j m) =
      (∏ u ∈ Finset.range m, -((((q ^ C.d i) ^ C.cartan i j : kˣ) : k) *
        (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) ^ u)) •
        qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
          (E k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) j) m := by
  rw [stringE, qString, map_twAd_of_map_mul_rev _ sigma_mul, sigma_E, sigma_E,
    twAdR_serreTwists_eq_smul (isString_E (k := k) (q := q) hij).ρ_mul
      (isString_E (k := k) (q := q) hij).p_mul, qString]

omit [Fintype I] [DecidableEq I] in
/-- The anti-automorphism `σ` takes the string of `F_j` under `F_i` to a multiple of the string
with the inverse twists. -/
theorem sigma_stringF {i j : I} (hij : i ≠ j) (m : ℕ) :
    sigma k q _ (stringF k q C i j m) =
      (∏ u ∈ Finset.range m, -((((q ^ C.d i) ^ C.cartan i j : kˣ) : k) *
        (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) ^ u)) •
        qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
          (F k q (RootDatum.rootLattice C) i) (F k q (RootDatum.rootLattice C) j) m := by
  rw [stringF, qString, map_twAd_of_map_mul_rev _ sigma_mul, sigma_F, sigma_F,
    twAdR_serreTwists_eq_smul (isString_E (k := k) (q := q) hij).ρ_mul
      (isString_E (k := k) (q := q) hij).p_mul, qString]

/-- `T_i σ T_i σ` fixes `E_i`. -/
theorem braidHom_sigma_braidE_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) :
    braidHom k q hC hq i (sigma k q _ (braidE k q C i i)) = E k q (RootDatum.rootLattice C) i := by
  have h1 : C.rootLatticeReflection i (-single i 1) = single i 1 := by
    rw [map_neg, C.rootLatticeReflection_single_self i 1, ← single_neg, neg_neg]
  rw [braidE, if_pos rfl, map_neg, sigma_mul, sigma_K, sigma_F, map_neg, map_mul, braidHom_K,
    braidHom_F, h1, braidF, if_pos rfl, mul_neg, neg_neg, ← mul_assoc, K_mul_K, ← single_add]
  simp

/-- `T_i σ T_i σ` fixes `F_i`. -/
theorem braidHom_sigma_braidF_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) :
    braidHom k q hC hq i (sigma k q _ (braidF k q C i i)) = F k q (RootDatum.rootLattice C) i := by
  have h1 : C.rootLatticeReflection i (-single i (-1)) = single i (-1) := by
    rw [← single_neg, neg_neg, C.rootLatticeReflection_single_self i 1]
  rw [braidF, if_pos rfl, map_neg, sigma_mul, sigma_K, sigma_E, map_neg, map_mul, braidHom_K,
    braidHom_E, h1, braidE, if_pos rfl, neg_mul, neg_neg, mul_assoc, K_mul_K, ← single_add]
  simp

/-- `T_i σ T_i σ` rescales `E_j`, `j ≠ i`. -/
theorem exists_braidHom_sigma_braidE (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) :
    ∃ a : k, a ≠ 0 ∧ braidHom k q hC hq i (sigma k q _ (braidE k q C i j)) =
      a • E k q (RootDatum.rootLattice C) j := by
  obtain ⟨c, hc, h⟩ := exists_braidHom_qString_E hC hq hij (le_refl (-C.cartan i j).toNat)
  have hv := pow_d_ne_one (C := C) hq i
  refine Exists.intro ?a (And.intro ?hne ?heq)
  case heq =>
    rw [braidE, if_neg (Ne.symm hij), map_smul, sigma_stringE hij, map_smul, map_smul,
      h, Nat.sub_self, stringE, qString_zero, smul_smul, smul_smul]
  case hne =>
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (KBinomial.qFactorial_ne_zero hv _)) ?_) hc
    exact Finset.prod_ne_zero_iff.mpr fun u _ => neg_ne_zero.mpr
      (mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)))

/-- `T_i σ T_i σ` rescales `F_j`, `j ≠ i`. -/
theorem exists_braidHom_sigma_braidF (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) :
    ∃ a : k, a ≠ 0 ∧ braidHom k q hC hq i (sigma k q _ (braidF k q C i j)) =
      a • F k q (RootDatum.rootLattice C) j := by
  obtain ⟨c, hc, h⟩ := exists_braidHom_qString_F hC hq hij (le_refl (-C.cartan i j).toNat)
  have hv := pow_d_ne_one (C := C) hq i
  refine Exists.intro ?a (And.intro ?hne ?heq)
  case heq =>
    rw [braidF, if_neg (Ne.symm hij), map_smul, sigma_stringF hij, map_smul, map_smul,
      h, Nat.sub_self, stringF, qString_zero, smul_smul, smul_smul]
  case hne =>
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
      (Units.ne_zero _))) (inv_ne_zero (KBinomial.qFactorial_ne_zero hv _))) ?_) hc
    exact Finset.prod_ne_zero_iff.mpr fun u _ => neg_ne_zero.mpr
      (mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)))

variable (k q) in
/-- The conjugate `σ T_i σ` of the braid operator `T_i` by the anti-automorphism `σ`: an algebra
endomorphism, which turns out to be the inverse of `T_i` up to a rescaling of the generators. -/
noncomputable def braidHomConj (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  AlgHom.ofLinearMap
    (sigma k q (RootDatum.rootLattice C) ∘ₗ (braidHom k q hC hq i).toLinearMap ∘ₗ
      sigma k q (RootDatum.rootLattice C))
    (by simp [sigma_one]) (fun x y => by simp [sigma_mul])

/-- The conjugate of `T_i` by `σ`, on elements. -/
theorem braidHomConj_apply (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (x : Uq k q (RootDatum.rootLattice C)) :
    braidHomConj k q hC hq i x = sigma k q _ (braidHom k q hC hq i (sigma k q _ x)) :=
  rfl

/-- The composite `T_i ∘ σ T_i σ` rescales the generators `E_j`, `F_j` and fixes the `K_μ`; hence
it is bijective. -/
theorem bijective_braidHom_comp_braidHomConj (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Function.Bijective ((braidHom k q hC hq i).comp (braidHomConj k q hC hq i)) := by
  have hE : ∀ j, ∃ a : k, braidHom k q hC hq i (sigma k q _ (braidE k q C i j)) =
      a • E k q (RootDatum.rootLattice C) j := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact ⟨1, by rw [braidHom_sigma_braidE_self, one_smul]⟩
    · obtain ⟨a, -, h⟩ := exists_braidHom_sigma_braidE hC hq (Ne.symm hj)
      exact ⟨a, h⟩
  have hF : ∀ j, ∃ b : k, braidHom k q hC hq i (sigma k q _ (braidF k q C i j)) =
      b • F k q (RootDatum.rootLattice C) j := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact ⟨1, by rw [braidHom_sigma_braidF_self, one_smul]⟩
    · obtain ⟨b, -, h⟩ := exists_braidHom_sigma_braidF hC hq (Ne.symm hj)
      exact ⟨b, h⟩
  choose a ha using hE
  choose b hb using hF
  refine bijective_of_smul hq _ a b (fun j => ?_) (fun j => ?_) (fun μ => ?_)
  · rw [AlgHom.comp_apply, braidHomConj_apply, sigma_E, braidHom_E, ha]
  · rw [AlgHom.comp_apply, braidHomConj_apply, sigma_F, braidHom_F, hb]
  · rw [AlgHom.comp_apply, braidHomConj_apply, sigma_K, braidHom_K, sigma_K, braidHom_K,
      map_neg, C.rootLatticeReflection_rootLatticeReflection, neg_neg]

/-- **The braid operator `T_i` is bijective**, for a datum of finite type and `q` not a root of
unity: both `T_i ∘ σ T_i σ` and its conjugate `σ T_i σ ∘ T_i` by `σ` are bijective. -/
theorem bijective_braidHom (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Function.Bijective (braidHom k q hC hq i) := by
  have h1 := bijective_braidHom_comp_braidHomConj hC hq i
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h2 : ∀ z, (braidHom k q hC hq i).comp (braidHomConj k q hC hq i) (sigma k q _ z) =
        braidHom k q hC hq i (sigma k q _ (braidHom k q hC hq i z)) := fun z => by
      rw [AlgHom.comp_apply, braidHomConj_apply, sigma_sigma]
    have h3 : sigma k q _ x = sigma k q _ y := h1.1 (by rw [h2, h2, hxy])
    have h4 := congrArg (sigma k q (RootDatum.rootLattice C)) h3
    rwa [sigma_sigma, sigma_sigma] at h4
  · obtain ⟨x, hx⟩ := h1.2 y
    exact ⟨braidHomConj k q hC hq i x, hx⟩

variable (k q) in
/-- **Lusztig's braid automorphism `T_i`** of `U_q(𝔤)`, for a datum of finite type and `q` not a
root of unity: the algebra automorphism with `T_i K_μ = K_(s_i μ)`, `T_i E_i = -F_i K_i`,
`T_i F_i = -K_i⁻¹ E_i` and, for `j ≠ i`, `T_i E_j` and `T_i F_j` the normalised tops of the
strings of `E_j` under `E_i` and of `F_j` under `F_i`. -/
noncomputable def braid (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  AlgEquiv.ofBijective (braidHom k q hC hq i) (bijective_braidHom hC hq i)

/-- The braid automorphism is the braid operator. -/
@[simp] theorem braid_apply (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (x : Uq k q (RootDatum.rootLattice C)) : braid k q hC hq i x = braidHom k q hC hq i x :=
  rfl

/-- The value of the braid automorphism `T_i` on `E_j`. -/
theorem braid_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i j : I) :
    braid k q hC hq i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j :=
  braidHom_E hC hq i j

/-- The value of the braid automorphism `T_i` on `F_j`. -/
theorem braid_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i j : I) :
    braid k q hC hq i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j :=
  braidHom_F hC hq i j

/-- The value of the braid automorphism `T_i` on `K_μ`. -/
theorem braid_K (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (μ : I →₀ ℤ) :
    braid k q hC hq i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) :=
  braidHom_K hC hq i μ

/-- The inverse of the braid automorphism `T_i` on `K_μ`. -/
theorem braid_symm_K (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (μ : I →₀ ℤ) :
    (braid k q hC hq i).symm (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) := by
  rw [AlgEquiv.symm_apply_eq, braid_K, C.rootLatticeReflection_rootLatticeReflection]

/-- The inverse of the braid automorphism `T_i` on `E_i`: `T_i⁻¹ E_i = -K_i⁻¹ F_i`. -/
theorem braid_symm_E_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    (braid k q hC hq i).symm (E k q (RootDatum.rootLattice C) i) =
      -(K k q (RootDatum.rootLattice C) (single i (-1)) * F k q (RootDatum.rootLattice C) i) := by
  rw [AlgEquiv.symm_apply_eq, braid_apply, ← braidHom_sigma_braidE_self hC hq i, braidE,
    if_pos rfl, map_neg, sigma_mul, sigma_K, sigma_F, ← single_neg]

/-- The inverse of the braid automorphism `T_i` on `F_i`: `T_i⁻¹ F_i = -E_i K_i`. -/
theorem braid_symm_F_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    (braid k q hC hq i).symm (F k q (RootDatum.rootLattice C) i) =
      -(E k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1)) := by
  rw [AlgEquiv.symm_apply_eq, braid_apply, ← braidHom_sigma_braidF_self hC hq i, braidF,
    if_pos rfl, map_neg, sigma_mul, sigma_K, sigma_E, ← single_neg, neg_neg]

/-- The inverse of the braid automorphism `T_i` on `E_j`, `j ≠ i`: a nonzero multiple of the
top of the string of `E_j` under `E_i` with the inverse twists. -/
theorem exists_braid_symm_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i j : I}
    (hij : i ≠ j) :
    ∃ c : k, c ≠ 0 ∧ (braid k q hC hq i).symm (E k q (RootDatum.rootLattice C) j) =
      c • qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
        (E k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) j)
        (-C.cartan i j).toNat := by
  obtain ⟨c, hc, h⟩ := exists_braidHom_qString_E hC hq hij (le_refl (-C.cartan i j).toNat)
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [AlgEquiv.symm_apply_eq, map_smul, braid_apply, h, Nat.sub_self, stringE, qString_zero,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The inverse of the braid automorphism `T_i` on `F_j`, `j ≠ i`: a nonzero multiple of the
top of the string of `F_j` under `F_i` with the inverse twists. -/
theorem exists_braid_symm_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i j : I}
    (hij : i ≠ j) :
    ∃ c : k, c ≠ 0 ∧ (braid k q hC hq i).symm (F k q (RootDatum.rootLattice C) j) =
      c • qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
        (F k q (RootDatum.rootLattice C) i) (F k q (RootDatum.rootLattice C) j)
        (-C.cartan i j).toNat := by
  obtain ⟨c, hc, h⟩ := exists_braidHom_qString_F hC hq hij (le_refl (-C.cartan i j).toNat)
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [AlgEquiv.symm_apply_eq, map_smul, braid_apply, h, Nat.sub_self, stringF, qString_zero,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The inverse of the braid automorphism `T_i` takes `E_j`, `j ≠ i`, into the positive
part. -/
theorem braid_symm_E_mem_posPart (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) :
    (braid k q hC hq i).symm (E k q (RootDatum.rootLattice C) j) ∈
      posPart k q (RootDatum.rootLattice C) := by
  obtain ⟨c, -, h⟩ := exists_braid_symm_E hC hq hij
  rw [h]
  exact Subalgebra.smul_mem _ (twAd_mem (posPart k q (RootDatum.rootLattice C))
    (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩) _) _

/-- The inverse of the braid automorphism `T_i` takes `F_j`, `j ≠ i`, into the negative
part. -/
theorem braid_symm_F_mem_negPart (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) :
    (braid k q hC hq i).symm (F k q (RootDatum.rootLattice C) j) ∈
      negPart k q (RootDatum.rootLattice C) := by
  obtain ⟨c, -, h⟩ := exists_braid_symm_F hC hq hij
  rw [h]
  exact Subalgebra.smul_mem _ (twAd_mem (negPart k q (RootDatum.rootLattice C))
    (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩) _) _

end Bijective

end Uq

end QuantumGroup
