import Canon.Lemmas.JonesRep.UnitaryLift
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Invariant subspaces of a set normalised by twists

Let a set `T` of unitary matrices have only the scalars as commutant, each of them of order the
prime `r` up to a scalar and killed by a polynomial of degree less than `r`. A commutative
star-closed algebra normalised by `T` is then fixed by it (an eigenvector of a conjugation that
is not fixed shifts the eigenvalues of the twist cyclically and is nilpotent and normal), so it
consists of scalars. So a star-closed set `W` normalised by `T` has no invariant subspace that
its commutant keeps, and a non-zero element of the commutant kills no non-zero element of the
double commutant.

## Main results

* `WRT.LarsenWang.eq_top_of_invariant`
* `WRT.LarsenWang.eq_zero_of_mul_eq_zero`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}

/-- A normal matrix that turns a twist of order `r` up to a scalar, killed by a polynomial of
degree less than `r`, into a multiple by a primitive `r`-th root of unity is zero. -/
lemma eq_zero_of_conj_eq_smul {t w : Matrix n n ℂ} (ht : star t * t = 1) {c : ℂ} (hc : c ≠ 0)
    (htr : t ^ r = c • 1) {p : ℂ[X]} (hp : p ≠ 0) (hdeg : p.natDegree < r) (hpt : aeval t p = 0)
    (hw : star w * w = w * star w) {μ : ℂ} (hμ : IsPrimitiveRoot μ r)
    (h : t * w * star t = μ • w) : w = 0 := by
  have hswap : t * w = μ • (w * t) := by
    rw [← smul_mul_assoc, ← h, mul_assoc _ (star t), ht, mul_one]
  have hpow : ∀ j : ℕ, t * w ^ j = μ ^ j • (w ^ j * t) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc _ t, hswap,
        mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]
  -- a power of `w` moves the polynomials in `t`
  have haev : ∀ (j : ℕ) (q : ℂ[X]),
      aeval t q * w ^ j = w ^ j * aeval t (q.comp (C (μ ^ j) * Polynomial.X)) := by
    intro j q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_mul, hp, hq, add_comp, map_add, mul_add]
    | monomial k a =>
      have hk : ∀ k : ℕ, t ^ k * w ^ j = (μ ^ j) ^ k • (w ^ j * t ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_assoc, hpow, mul_smul_comm, ← mul_assoc, ih,
            smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, ← pow_succ']
      simp only [monomial_comp, mul_pow, map_mul, map_pow, aeval_monomial, aeval_C, aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, hk,
        _root_.smul_pow, one_pow, mul_comm a]
  -- the polynomials that the top power kills form the whole ring
  let I : Ideal ℂ[X] :=
    { carrier := {q | w ^ (r - 1) * aeval t q = 0}
      add_mem' := fun {a b} (ha : _ = 0) (hb : _ = 0) => by
        show _ = 0; rw [map_add, mul_add, ha, hb, add_zero]
      zero_mem' := by show _ = 0; rw [map_zero, mul_zero]
      smul_mem' := fun a b (hb : _ = 0) => by
        show _ = 0
        rw [smul_eq_mul, mul_comm a b, map_mul, ← mul_assoc, hb, zero_mul] }
  have hI : ∀ j < r, p.comp (C (μ ^ j) * Polynomial.X) ∈ I := by
    intro j hj
    show _ = 0
    rw [show r - 1 = (r - 1 - j) + j by omega, pow_add, mul_assoc, ← haev, hpt, zero_mul,
      mul_zero]
  have hone : (1 : ℂ[X]) ∈ I := by
    have hgen := Submodule.IsPrincipal.span_singleton_generator I
    set g := Submodule.IsPrincipal.generator I
    have hgI : g ∈ I := Submodule.IsPrincipal.generator_mem I
    have hdvd : ∀ q ∈ I, g ∣ q := fun q hq => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 hq
    have hXr : Polynomial.X ^ r - C c ∈ I := by
      show _ = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, htr, sub_self,
        mul_zero]
    by_contra h1
    have hgu : ¬IsUnit g := fun hu => h1 (by
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      rw [← hv]; exact I.mul_mem_left v hgI)
    have hg0 : g ≠ 0 := fun h0 => by
      have h' := hdvd _ hXr
      rw [h0, zero_dvd_iff] at h'
      exact (monic_X_pow_sub_C c (by omega : r ≠ 0)).ne_zero h'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g fun h0 => hgu (isUnit_iff_degree_eq_zero.2 h0)
    have hz0 : z ≠ 0 := by
      intro h0
      have := hz.dvd (hdvd _ hXr)
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, h0, zero_pow (by omega : r ≠ 0)] at this
      exact hc (by linear_combination -this)
    have hroot : ∀ j < r, p.IsRoot (μ ^ j * z) := fun j hj => by
      have := hz.dvd (hdvd _ (hI j hj))
      simpa [IsRoot, eval_comp] using this
    have hcard : ((Finset.range r).image fun j => μ ^ j * z) ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 ((mem_roots hp).2 (hroot j (Finset.mem_range.1 hj)))
    have h2 := Finset.card_le_card hcard
    rw [Finset.card_image_of_injOn (fun i hi j hj e =>
      hμ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (mul_right_cancel₀ hz0 e)),
      Finset.card_range] at h2
    have := (Multiset.toFinset_card_le _).trans (card_roots' p)
    omega
  -- a normal nilpotent matrix is zero
  have hnil : w ^ (r - 1) = 0 := by
    have h' : w ^ (r - 1) * aeval t (1 : ℂ[X]) = 0 := hone
    rwa [map_one, mul_one] at h'
  have key : ∀ k : ℕ, w ^ (k + 1) = 0 → w = 0 := by
    intro k
    induction k with
    | zero => intro h; rwa [pow_one] at h
    | succ k ih =>
      intro h
      refine ih ?_
      rw [pow_succ'] at h ⊢
      rw [pow_succ'] at h
      exact JonesRep.mul_eq_zero_of_mul_mul_eq_zero hw h
  exact key (r - 1) (by rw [pow_succ, hnil, zero_mul])

variable {T : Set (Matrix n n ℂ)}

/-- A commutative star-closed subspace closed under products and normalised by the twists consists
of scalars, if the twists have only the scalars as commutant. -/
lemma exists_eq_smul_one_of_invariant (hr : r.Prime) (hT : ∀ t ∈ T, star t * t = 1)
    (hirr : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ c : ℂ, M = c • 1)
    (hord : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ t ^ r = c • 1)
    (hpoly : ∀ t ∈ T, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree < r ∧ aeval t p = 0)
    {Z : Submodule ℂ (Matrix n n ℂ)} (hcomm : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x)
    (hstar : ∀ x ∈ Z, star x ∈ Z) (hconj : ∀ t ∈ T, ∀ x ∈ Z, t * x * star t ∈ Z)
    {z : Matrix n n ℂ} (hz : z ∈ Z) : ∃ c : ℂ, z = c • 1 := by
  refine hirr z fun t ht => ?_
  obtain ⟨c, hc, htr⟩ := hord t ht
  obtain ⟨p, hp, hdeg, hpt⟩ := hpoly t ht
  have hr0 : r ≠ 0 := hr.ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr0
  -- the conjugates of `z` and their discrete Fourier components
  let F : ℕ → Matrix n n ℂ := fun i => t ^ i * z * star (t ^ i)
  have hFs : ∀ i, t * F i * star t = F (i + 1) := fun i => by
    simp only [F, pow_succ', star_mul, mul_assoc]
  have hFZ : ∀ i, F i ∈ Z := by
    intro i
    induction i with
    | zero => simpa [F] using hz
    | succ i ih => rw [← hFs]; exact hconj t ht _ ih
  have hFr : F r = F 0 := by
    have h1 : star c * c = 1 ∨ Subsingleton (Matrix n n ℂ) := by
      rcases subsingleton_or_nontrivial (Matrix n n ℂ) with h | h
      · exact Or.inr h
      refine Or.inl ?_
      have h2 : star (t ^ r) * t ^ r = 1 := by
        have hcm : Commute (star t) t := (hT t ht).trans (mul_eq_one_comm.1 (hT t ht)).symm
        rw [star_pow, ← hcm.mul_pow, hT t ht, one_pow]
      rw [htr, star_smul, star_one, smul_mul_smul_comm, one_mul] at h2
      exact smul_left_injective ℂ one_ne_zero (h2.trans (one_smul ℂ 1).symm)
    rcases h1 with h1 | h1
    · simp only [F, htr, star_smul, star_one, pow_zero, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm, smul_smul, h1, one_smul]
    · exact Subsingleton.elim _ _
  let w : ℕ → Matrix n n ℂ := fun j => ∑ i ∈ Finset.range r, (ζ ^ (i * j))⁻¹ • F i
  have hwc : ∀ j, t * w j * star t = ζ ^ j • w j := by
    intro j
    let G : ℕ → Matrix n n ℂ := fun i => (ζ ^ (i * j))⁻¹ • F i
    have hG : G r = G 0 := by
      simp only [G, hFr, pow_zero, inv_one, pow_mul, hζ.pow_eq_one, one_pow]
    have hshift : ∑ i ∈ Finset.range r, G (i + 1) = ∑ i ∈ Finset.range r, G i := by
      have h1 := Finset.sum_range_succ' G r
      rw [Finset.sum_range_succ, hG] at h1
      exact (add_right_cancel h1).symm
    rw [show w j = ∑ i ∈ Finset.range r, G i from rfl, Finset.mul_sum, Finset.sum_mul,
      ← hshift, Finset.smul_sum]
    simp only [G, mul_smul_comm, smul_mul_assoc, hFs, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [add_mul, one_mul, pow_add, mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero hr0)), mul_one]
  have hwZ : ∀ j, w j ∈ Z := fun j => Z.sum_mem fun i _ => Z.smul_mem _ (hFZ i)
  have hwz : ∀ j ∈ Finset.range r, j ≠ 0 → w j = 0 := fun j hj h0 =>
    eq_zero_of_conj_eq_smul (hT t ht) hc htr hp hdeg hpt (hcomm _ (hstar _ (hwZ j)) _ (hwZ j))
      (hζ.pow_of_coprime j (Nat.Coprime.symm (hr.coprime_iff_not_dvd.2 fun hd =>
        h0 (Nat.eq_zero_of_dvd_of_lt hd (Finset.mem_range.1 hj))))) (hwc j)
  -- so `r z` is the fixed component
  have hsum : ∑ j ∈ Finset.range r, w j = (r : ℂ) • z := by
    rw [Finset.sum_comm,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hr.pos) fun i hi h0 => ?_]
    · simp [F, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
    · rw [← Finset.sum_smul]
      convert zero_smul ℂ (F i)
      have hne : (ζ ^ i)⁻¹ ≠ 1 := by
        rw [ne_eq, inv_eq_one]
        exact fun h => h0 (hζ.pow_inj (Finset.mem_range.1 hi) hr.pos (by rw [h, pow_zero]))
      have hg := geom_sum_mul ((ζ ^ i)⁻¹) r
      rw [show ((ζ ^ i)⁻¹) ^ r = 1 by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
        one_pow, inv_one], sub_self, mul_eq_zero] at hg
      rw [← hg.resolve_right (sub_ne_zero.2 hne)]
      exact Finset.sum_congr rfl fun x _ => by rw [pow_mul, inv_pow]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hr.pos) hwz] at hsum
  have hfix : t * ((r : ℂ) • z) * star t = (r : ℂ) • z := by
    rw [← hsum, hwc 0, pow_zero, one_smul]
  rw [mul_smul_comm, smul_mul_assoc] at hfix
  have hfix' := smul_right_injective _ (Nat.cast_ne_zero.2 hr0) hfix
  calc z * t = t * z * star t * t := by rw [hfix']
    _ = t * z := by rw [mul_assoc, hT t ht, mul_one]

variable {W : Set (Matrix n n ℂ)}

/-- A non-zero subspace invariant under a star-closed set normalised by the twists and under its
commutant is everything. -/
theorem eq_top_of_invariant (hr : r.Prime) (hT : ∀ t ∈ T, star t * t = 1)
    (hirr : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ c : ℂ, M = c • 1)
    (hord : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ t ^ r = c • 1)
    (hpoly : ∀ t ∈ T, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree < r ∧ aeval t p = 0)
    (hstar : ∀ x ∈ W, star x ∈ W) (hconj : ∀ t ∈ T, ∀ x ∈ W, t * x * star t ∈ W)
    (hconj' : ∀ t ∈ T, ∀ x ∈ W, star t * x * t ∈ W)
    {K : Submodule ℂ (n → ℂ)} (hK : K ≠ ⊥) (hKW : ∀ x ∈ W, ∀ v ∈ K, x *ᵥ v ∈ K)
    (hKC : ∀ c, (∀ x ∈ W, c * x = x * c) → ∀ v ∈ K, c *ᵥ v ∈ K) : K = ⊤ := by
  let C : Set (Matrix n n ℂ) := {c | ∀ x ∈ W, c * x = x * c}
  let Z : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {z | z ∈ C ∧ ∀ c ∈ C, z * c = c * z}
      add_mem' := fun {a b} ha hb => ⟨fun x hx => by rw [add_mul, mul_add, ha.1 x hx, hb.1 x hx],
        fun c hc => by rw [add_mul, mul_add, ha.2 c hc, hb.2 c hc]⟩
      zero_mem' := ⟨fun x _ => by rw [zero_mul, mul_zero], fun c _ => by rw [zero_mul, mul_zero]⟩
      smul_mem' := fun s a ha => ⟨fun x hx => by rw [smul_mul_assoc, mul_smul_comm, ha.1 x hx],
        fun c hc => by rw [smul_mul_assoc, mul_smul_comm, ha.2 c hc]⟩ }
  have hCstar : ∀ c ∈ C, star c ∈ C := fun c hc x hx => by
    have h := congrArg star (hc _ (hstar x hx))
    rw [star_mul, star_mul, star_star] at h
    exact h.symm
  have hZstar : ∀ z ∈ Z, star z ∈ Z := fun z hz => ⟨hCstar z hz.1, fun c hc => by
    have h := congrArg star (hz.2 _ (hCstar c hc))
    rw [star_mul, star_mul, star_star] at h
    exact h.symm⟩
  have hZconj : ∀ t ∈ T, ∀ z ∈ Z, t * z * star t ∈ Z := by
    intro t ht z hz
    have h1 := hT t ht
    have h2 : t * star t = 1 := mul_eq_one_comm.1 h1
    have key : ∀ a b : Matrix n n ℂ, (t * a * star t) * b = t * (a * (star t * b * t)) * star t ∧
        b * (t * a * star t) = t * ((star t * b * t) * a) * star t := fun a b => by
      constructor
      · calc (t * a * star t) * b = t * a * (star t * b) * (t * star t) := by
              rw [h2, mul_one]; simp only [mul_assoc]
          _ = t * (a * (star t * b * t)) * star t := by simp only [mul_assoc]
      · calc b * (t * a * star t) = (t * star t) * (b * t) * (a * star t) := by
              rw [h2, one_mul]; simp only [mul_assoc]
          _ = t * ((star t * b * t) * a) * star t := by simp only [mul_assoc]
    refine ⟨fun x hx => ?_, fun c hc => ?_⟩
    · rw [(key z x).1, (key z x).2, hz.1 _ (hconj' t ht x hx)]
    · have hc' : star t * c * t ∈ C := fun x hx => by
        have h := hc _ (hconj t ht x hx)
        calc star t * c * t * x = star t * (c * (t * x * star t)) * t := by
              simp only [mul_assoc, h1, mul_one]
          _ = star t * (t * x * star t * c) * t := by rw [h]
          _ = x * (star t * c * t) := by simp only [← mul_assoc, h1, one_mul]
      rw [(key z c).1, (key z c).2, hz.2 _ hc']
  -- the orthogonal projection to `K`
  let K' : Submodule ℂ (EuclideanSpace ℂ n) :=
    K.map (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.toLinearMap
  let P : Matrix n n ℂ := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm K'.starProjection
  have hmem : ∀ v : EuclideanSpace ℂ n, v ∈ K' ↔ WithLp.ofLp v ∈ K := fun v => by
    simp [K', Submodule.mem_map_equiv]
  have hPv : ∀ v : n → ℂ, P *ᵥ v = WithLp.ofLp (K'.starProjection (WithLp.toLp 2 v)) := fun v => by
    rw [← Matrix.ofLp_toEuclideanCLM P (WithLp.toLp 2 v)]
    simp [P]
  have hPmem : ∀ v, P *ᵥ v ∈ K := fun v => by
    rw [hPv, ← hmem]; exact Submodule.starProjection_apply_mem _ _
  have hPfix : ∀ v ∈ K, P *ᵥ v = v := fun v hv => by
    rw [hPv, Submodule.starProjection_eq_self_iff.2 ((hmem _).2 hv)]
  have hPs : star P = P := by
    rw [← map_star, (isSelfAdjoint_starProjection K').star_eq]
  have hinv : ∀ x : Matrix n n ℂ, (∀ v ∈ K, x *ᵥ v ∈ K) → P * x * P = x * P := fun x hx => by
    refine Matrix.ext_iff_mulVec.2 fun v => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hPfix _ (hx _ (hPmem v))]
  have hcommP : ∀ x : Matrix n n ℂ, (∀ v ∈ K, x *ᵥ v ∈ K) → (∀ v ∈ K, star x *ᵥ v ∈ K) →
      P * x = x * P := fun x hx hx' => by
    have h1 := hinv x hx
    have h2 := congrArg star (hinv _ hx')
    simp only [star_mul, star_star, hPs, ← mul_assoc] at h2
    rw [← h2, h1]
  have hPC : P ∈ C := fun x hx => hcommP x (hKW x hx) (hKW _ (hstar x hx))
  have hPZ : P ∈ Z := ⟨hPC, fun c hc => hcommP c (hKC c hc) (hKC _ (hCstar c hc))⟩
  obtain ⟨s, hs⟩ := exists_eq_smul_one_of_invariant hr hT hirr hord hpoly
    (fun x (hx : x ∈ C ∧ ∀ c ∈ C, x * c = c * x) y (hy : y ∈ C ∧ ∀ c ∈ C, y * c = c * y) =>
      hx.2 y hy.1) hZstar hZconj hPZ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have h1 := hPfix v hv
  rw [hs, smul_mulVec, one_mulVec] at h1
  have hs1 : s = 1 := smul_left_injective ℂ hv0 (h1.trans (one_smul ℂ v).symm)
  refine Submodule.eq_top_iff'.2 fun w => ?_
  have h2 := hPmem w
  rwa [hs, hs1, one_smul, one_mulVec] at h2

/-- A non-zero element of the commutant of a star-closed set normalised by the twists kills no
non-zero matrix that commutes with this commutant. -/
theorem eq_zero_of_mul_eq_zero (hr : r.Prime) (hT : ∀ t ∈ T, star t * t = 1)
    (hirr : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ c : ℂ, M = c • 1)
    (hord : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ t ^ r = c • 1)
    (hpoly : ∀ t ∈ T, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree < r ∧ aeval t p = 0)
    (hstar : ∀ x ∈ W, star x ∈ W) (hconj : ∀ t ∈ T, ∀ x ∈ W, t * x * star t ∈ W)
    (hconj' : ∀ t ∈ T, ∀ x ∈ W, star t * x * t ∈ W)
    {p Y : Matrix n n ℂ} (hp : ∀ x ∈ W, p * x = x * p) (hp0 : p ≠ 0)
    (hY : ∀ c, (∀ x ∈ W, c * x = x * c) → Y * c = c * Y) (h : Y * p = 0) : Y = 0 := by
  let K : Submodule ℂ (n → ℂ) := Submodule.span ℂ
    {u | ∃ c, (∀ x ∈ W, c * x = x * c) ∧ ∃ v, u = (c * p) *ᵥ v}
  have hK : K = ⊤ := by
    refine eq_top_of_invariant hr hT hirr hord hpoly hstar hconj hconj' ?_ (fun x hx v hv => ?_)
      fun d hd v hv => ?_
    · intro h0
      refine hp0 (Matrix.ext_iff_mulVec.2 fun v => ?_)
      have hm : p *ᵥ v ∈ K :=
        Submodule.subset_span ⟨1, fun x _ => by rw [one_mul, mul_one], v, by rw [one_mul]⟩
      rw [h0, Submodule.mem_bot] at hm
      rw [hm, zero_mulVec]
    · induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨c, hc, v, rfl⟩ := hu
        refine Submodule.subset_span ⟨c, hc, x *ᵥ v, ?_⟩
        rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← hc x hx, mul_assoc, ← hp x hx,
          ← mul_assoc]
      | zero => rw [mulVec_zero]; exact K.zero_mem
      | add a b _ _ ha hb => rw [mulVec_add]; exact K.add_mem ha hb
      | smul s a _ ha => rw [mulVec_smul]; exact K.smul_mem _ ha
    · induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨c, hc, v, rfl⟩ := hu
        refine Submodule.subset_span ⟨d * c, fun x hx => ?_, v, by rw [mulVec_mulVec, mul_assoc]⟩
        rw [mul_assoc, hc x hx, ← mul_assoc, hd x hx, mul_assoc]
      | zero => rw [mulVec_zero]; exact K.zero_mem
      | add a b _ _ ha hb => rw [mulVec_add]; exact K.add_mem ha hb
      | smul s a _ ha => rw [mulVec_smul]; exact K.smul_mem _ ha
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  have hv : v ∈ K := hK ▸ Submodule.mem_top
  rw [zero_mulVec]
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨c, hc, v, rfl⟩ := hu
    rw [mulVec_mulVec, ← mul_assoc, hY c hc, mul_assoc, h, mul_zero, zero_mulVec]
  | zero => rw [mulVec_zero]
  | add a b _ _ ha hb => rw [mulVec_add, ha, hb, add_zero]
  | smul s a _ ha => rw [mulVec_smul, ha, smul_zero]

end WRT.LarsenWang
