import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Zeros of a banded coefficient at a root of unity

A polynomial in the parameter and in the variables of the points that does not vanish at the origin
for the generic parameter vanishes, at a root of unity of large order `4 r`, on at most `O(r^(d-1))`
of the points of a box of size `O(r)` in `ℤ^d`.
-/

noncomputable section

open MvPolynomial Finset

namespace Canon.BandedFamily

variable {ι : Type*} [Fintype ι]

/-- Fixing the parameter does not raise the degree of a polynomial. -/
lemma totalDegree_fixParameter_le (A : ℂ) (G : MvPolynomial (Option ι) ℂ) :
    (aeval (fun v : Option ι => v.elim (C A) (X : ι → MvPolynomial ι ℂ)) G).totalDegree ≤
      G.totalDegree := by
  conv_lhs => rw [← support_sum_monomial_coeff G, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  simp only [Option.elim_none, Option.elim_some, ← map_pow, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_option]
  exact le_add_left (Finset.sum_le_sum fun i _ => by simp [totalDegree_X_pow])

/-- A non-zero polynomial vanishes on few points of the torus of `4 r`-th roots of unity. -/
lemma card_zero_residues_le [DecidableEq ι] {A : ℂ} {N : ℕ} (hA : IsPrimitiveRoot A N)
    {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    Finset.card
        {m ∈ Fintype.piFinset fun _ : ι => Finset.range N | eval (fun i => A ^ m i) p = 0} * N ≤
      p.totalDegree * N ^ Fintype.card ι := by
  set ψ := Fintype.equivFin ι with hψ
  set S := (Finset.range N).image fun j => A ^ j with hS
  have hcard : S.card = N := by
    rw [hS, card_image_of_injOn fun i hi j hj h =>
      hA.pow_inj (mem_range.1 hi) (mem_range.1 hj) h, card_range]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  have hp' : rename ψ p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ ψ.injective)).2 hp
  have hz := schwartz_zippel_totalDegree hp' S
  rw [hcard, div_le_div_iff₀ (by positivity) (by exact_mod_cast hN)] at hz
  refine le_trans (Nat.mul_le_mul_right N ?_) (le_trans (Nat.cast_le (α := ℚ≥0) |>.1 (by
    push_cast; exact hz)) (Nat.mul_le_mul_right _ ?_))
  · refine card_le_card_of_injOn (fun m k => A ^ m (ψ.symm k)) (fun m hm => ?_)
      fun m hm m' hm' h => ?_
    · obtain ⟨h₁, h₂⟩ := mem_filter.1 hm
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k =>
        mem_image_of_mem _ (Fintype.mem_piFinset.1 h₁ _), ?_⟩
      rw [eval_rename]
      simpa [Function.comp_def] using h₂
    · funext i
      have h₁ := Fintype.mem_piFinset.1 (mem_filter.1 hm).1 i
      have h₂ := Fintype.mem_piFinset.1 (mem_filter.1 hm').1 i
      exact hA.pow_inj (mem_range.1 h₁) (mem_range.1 h₂) (by simpa using congr_fun h (ψ i))
  · exact totalDegree_rename_le _ _

/-- A non-zero polynomial vanishes at few points `A ^ b` with `b` in a box of size `O(r)`. -/
lemma card_zero_points_le [DecidableEq ι] (G : MvPolynomial (Option ι) ℂ)
    (hG : aeval (point (RatFunc.X : RatFunc ℂ) (0 : ι → ℤ)) G ≠ 0) (C₀ : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂ, IsPrimitiveRoot A (4 * r) →
      ∀ Z : Finset (ι → ℤ), (∀ b ∈ Z, (∀ i, |b i| ≤ C₀ * r) ∧ aeval (point A b) G = 0) →
        Z.card * (4 * r) ≤
          (2 * C₀ + 3) ^ Fintype.card ι * G.totalDegree * (4 * r) ^ Fintype.card ι := by
  classical
  set g : Polynomial ℂ :=
    aeval (fun v : Option ι => v.elim Polynomial.X fun _ => (1 : Polynomial ℂ)) G
    with hgdef
  have hg : g ≠ 0 := fun h => hG <| by
    have : (Polynomial.aeval (RatFunc.X : RatFunc ℂ)).comp
        (aeval fun v : Option ι => v.elim Polynomial.X fun _ => (1 : Polynomial ℂ)) =
          aeval (point (RatFunc.X : RatFunc ℂ) (0 : ι → ℤ)) := by
      refine MvPolynomial.algHom_ext fun v => ?_
      cases v <;> simp [point]
    rw [← this, AlgHom.comp_apply, ← hgdef, h, map_zero]
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, ∀ r ≥ r₀, ∀ A : ℂ, IsPrimitiveRoot A (4 * r) → ¬ g.IsRoot A := by
    refine ⟨(g.roots.toFinset.sup fun a => orderOf a) + 1, fun r hr A hA hroot => ?_⟩
    have h := Finset.le_sup (f := fun a : ℂ => orderOf a)
      (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg).2 hroot))
    rw [← hA.eq_orderOf] at h
    omega
  refine ⟨r₀ + 1, fun r hr A hA Z hZ => ?_⟩
  set p := aeval (fun v : Option ι => v.elim (C A) (X : ι → MvPolynomial ι ℂ)) G with hpdef
  have heval : ∀ x : ι → ℂ, eval x p = aeval (fun v : Option ι => v.elim A x) G := fun x => by
    have : (aeval x).comp (aeval fun v : Option ι => v.elim (C A) (X : ι → MvPolynomial ι ℂ)) =
        aeval fun v : Option ι => v.elim A x := by
      refine MvPolynomial.algHom_ext fun v => ?_
      cases v <;> simp
    rw [← this, AlgHom.comp_apply, ← hpdef, aeval_eq_eval]
  have hp : p ≠ 0 := fun h => hr₀ r (by omega) A hA <| by
    have : (Polynomial.aeval A).comp
        (aeval fun v : Option ι => v.elim Polynomial.X fun _ => (1 : Polynomial ℂ)) =
        aeval fun v : Option ι => v.elim A fun _ => (1 : ℂ) := by
      refine MvPolynomial.algHom_ext fun v => ?_
      cases v <;> simp
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, hgdef, ← AlgHom.comp_apply, this,
      ← heval, h, map_zero]
  set N := 4 * r with hN
  have hN0 : 0 < N := by omega
  set Z₀ := (Fintype.piFinset fun _ : ι => Finset.range N).filter
    fun m => eval (fun i => A ^ m i) p = 0 with hZ₀
  set Q := Fintype.piFinset fun _ : ι => Finset.Icc (-((C₀ : ℤ) + 1)) ((C₀ : ℤ) + 1) with hQ
  have hA0 : A ≠ 0 := hA.ne_zero (by omega)
  have hsub : Z ⊆ (Z₀ ×ˢ Q).image fun mq => fun i => (mq.1 i : ℤ) + (N : ℤ) * mq.2 i := by
    intro b hb
    obtain ⟨hb₁, hb₂⟩ := hZ b hb
    have hmod : ∀ i, A ^ ((b i % (N : ℤ)).toNat) = A ^ b i := fun i => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      conv_rhs => rw [← Int.emod_add_mul_ediv (b i) N, zpow_add₀ hA0, zpow_mul, zpow_natCast,
        hA.pow_eq_one, one_zpow, mul_one]
    refine mem_image.2 ⟨(fun i => (b i % (N : ℤ)).toNat, fun i => b i / (N : ℤ)),
      mem_product.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, ?_⟩,
        Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_⟩, funext fun i => ?_⟩
    · show (b i % (N : ℤ)).toNat < N
      have := Int.emod_lt_of_pos (b i) (show (0 : ℤ) < N by omega)
      have := Int.emod_nonneg (b i) (show (N : ℤ) ≠ 0 by omega)
      omega
    · rw [heval]
      simp only [hmod]
      exact hb₂
    · have h := abs_le.1 (hb₁ i)
      have hr' : (C₀ : ℤ) * r ≤ ((C₀ : ℤ) + 1) * N := by
        rw [hN]; push_cast; nlinarith [Int.natCast_nonneg C₀, Int.natCast_nonneg r]
      exact ⟨Int.le_ediv_of_mul_le (by omega) (by linarith), Int.ediv_le_of_le_mul (by omega)
        (by linarith)⟩
    · have := Int.emod_add_mul_ediv (b i) N
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      linarith
  have hcardQ : Q.card = (2 * C₀ + 3) ^ Fintype.card ι := by
    rw [hQ, Fintype.card_piFinset, Finset.prod_const, card_univ, Int.card_Icc]
    congr 1
    omega
  calc Z.card * N ≤ Finset.card (Z₀ ×ˢ Q) * N :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_image_le)
    _ = Q.card * (Z₀.card * N) := by rw [card_product]; ring
    _ ≤ Q.card * (p.totalDegree * N ^ Fintype.card ι) :=
        Nat.mul_le_mul_left _ (card_zero_residues_le hA hp)
    _ ≤ Q.card * (G.totalDegree * N ^ Fintype.card ι) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (totalDegree_fixParameter_le A G))
    _ = _ := by rw [hcardQ, mul_assoc]

end Canon.BandedFamily

end
