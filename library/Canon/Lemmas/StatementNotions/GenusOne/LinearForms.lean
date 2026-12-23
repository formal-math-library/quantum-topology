import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Few linear forms without a common zero on a fibre

Let `R` be an algebra of finite type over an infinite field and `x` projective coordinates of a
point over a larger field.  The closure of the point is projective over `R`, with the charts
`R[xⱼ / xᵢ]`.  If its fibre over a prime `p` has dimension `e`, then `e + 1` general linear forms in
the `xᵢ` have no common zero on the fibre, so that near `p` they generate all forms of large degree.

## Main results

* `StatementNotions.GenusOne.exists_forms_ringKrullDim_add_le`: general linear forms.
* `StatementNotions.GenusOne.exists_linear_forms`
-/

universe u

namespace StatementNotions.GenusOne

/-- **General linear forms**: on finitely many affine schemes at once, each further form lowers the
dimension of the common zeros in given closed subsets, of which `Q` selects the points. -/
theorem exists_forms_ringKrullDim_add_le {k V T : Type*} [Field k] [Infinite k] [AddCommGroup V]
    [Module k V] [Finite T] {A : T → Type*} [∀ t, CommRing (A t)] [∀ t, Algebra k (A t)]
    [∀ t, IsNoetherianRing (A t)] (L : ∀ t, V →ₗ[k] A t) (hL : ∀ t, ∃ v, L t v = 1)
    {Q : ∀ t, Ideal (A t) → Prop} (I : ∀ t, Ideal (A t)) {D : WithBot ℕ∞}
    (hQ : ∀ t q q', I t ≤ q' → q' ≤ q → Q t q → Q t q') (hI : ∀ t q, Q t q → I t ≤ q)
    (h : ∀ t (q : Ideal (A t)), q.IsPrime → Q t q → ringKrullDim (A t ⧸ q) ≤ D) (l : ℕ) :
    ∃ v : Fin l → V, ∀ t (q : Ideal (A t)), q.IsPrime → Q t q → (∀ j, L t (v j) ∈ q) →
      ringKrullDim (A t ⧸ q) + l ≤ D := by
  induction l with
  | zero => exact ⟨Fin.elim0, fun t q hq hQq _ => by simpa using h t q hq hQq⟩
  | succ l ih =>
    obtain ⟨v, hv⟩ := ih
    let J t := I t ⊔ Ideal.span (Set.range fun j => L t (v j))
    have hfin t : Finite (J t).minimalPrimes := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
    obtain ⟨w, hw⟩ : ∃ w, ∀ t, ∀ q ∈ (J t).minimalPrimes, L t w ∉ q := by
      by_contra! H
      obtain ⟨⟨t, q⟩, hq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
        (p := fun i : Σ t, (J t).minimalPrimes => (i.2.1.restrictScalars k).comap (L i.1))
        (Set.eq_univ_of_forall fun w => by
          obtain ⟨t, q, hq, h⟩ := H w
          exact Set.mem_iUnion.2 ⟨⟨t, q, hq⟩, h⟩)
      obtain ⟨v, hv⟩ := hL t
      exact q.2.1.1.ne_top ((Ideal.eq_top_iff_one _).2 (hv ▸ (hq ▸ Submodule.mem_top :
        v ∈ (q.1.restrictScalars k).comap (L t))))
    refine ⟨Fin.snoc v w, fun t q hq hQq hqv => ?_⟩
    have hJ : J t ≤ q := sup_le (hI t q hQq) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by
      simpa using hqv j.castSucc))
    obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le hJ
    have := hq'.1.1
    have h1 : ringKrullDim (A t ⧸ q) + 1 ≤ ringKrullDim (A t ⧸ q') :=
      ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
        (Ideal.Quotient.factor_surjective hle) (r := Ideal.Quotient.mk q' (L t w))
        (mem_nonZeroDivisors_of_ne_zero fun h => hw t q' hq' (Ideal.Quotient.eq_zero_iff_mem.1 h))
        (Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using hqv (Fin.last l)))
    have h2 := hv t q' hq'.1.1 (hQ t q q' (le_sup_left.trans hq'.1.2) hle hQq) fun j =>
      hq'.1.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    calc ringKrullDim (A t ⧸ q) + (l + 1 : ℕ) = ringKrullDim (A t ⧸ q) + 1 + l := by
          push_cast; rw [add_assoc, add_comm 1]
      _ ≤ _ := (add_le_add_left h1 _).trans h2

/-- **Nakayama at a prime** `p`: a finite module is generated near `p` if it is so modulo `p`. -/
theorem exists_smul_mem_of_forall_smul_mem_sup {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {p : Ideal R} [p.IsPrime] {N U : Submodule R M} (hN : N.FG) {a : R} (ha : a ∉ p)
    (h : ∀ w ∈ N, a • w ∈ p • N ⊔ U) : ∃ b ∉ p, ∀ w ∈ N, b • w ∈ U := by
  let N' := N.map U.mkQ
  have hfin : Module.Finite R N' := Module.Finite.iff_fg.2 (hN.map _)
  have hr : LinearMap.range (algebraMap R (Module.End R N') a) ≤ p • ⊤ := by
    rintro _ ⟨⟨_, w, hw, rfl⟩, rfl⟩
    obtain ⟨s, hs, u, hu, hsu⟩ := Submodule.mem_sup.1 (h w hw)
    have h1 : U.mkQ (a • w) ∈ (p • (⊤ : Submodule R N')).map N'.subtype := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top, ← Submodule.map_smul'', ← hsu, map_add,
        show U.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero _).2 hu, add_zero]
      exact Submodule.mem_map_of_mem hs
    obtain ⟨x, hx, hxw⟩ := h1
    rwa [← (Subtype.ext hxw : x = algebraMap R (Module.End R N') a ⟨U.mkQ w, w, hw, rfl⟩)]
  obtain ⟨P, hP, -, hPp, h0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R _ p hr
  refine ⟨P.eval a, fun hb => ?_, fun w hw => ?_⟩
  · rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at hb
    refine ha (‹p.IsPrime›.mem_of_pow_mem _ ((Submodule.add_mem_iff_right _ (sum_mem fun i hi =>
      p.mul_mem_right _ (Ideal.pow_le_self ?_ (hPp i)))).1 hb))
    have := Finset.mem_range.1 hi
    omega
  · rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h0
    exact (Submodule.Quotient.mk_eq_zero U).1
      (congrArg Subtype.val (LinearMap.congr_fun h0 ⟨U.mkQ w, w, hw, rfl⟩))

/-- **Nilpotence on a cone**: if powers of the generators go to a submodule stable under products,
so do all products of sufficiently many generators. -/
theorem exists_forall_smul_mem_of_pow {R K ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Finite ι] {x : ι → K} {U : ℕ → Submodule R K}
    (hU : ∀ m, U m * Submodule.span R (Set.range x) ≤ U (m + 1)) {a : R} {N : ℕ}
    (h : ∀ i, a • x i ^ (N + 1) ∈ U N) :
    ∃ m, ∀ w ∈ Submodule.span R (Set.range x) ^ (m + 1), a • w ∈ U m := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι * N, fun w hw => ?_⟩
  rw [Submodule.span_pow] at hw
  refine (Submodule.span_le.2 fun w hw => ?_ :
    _ ≤ (U (Fintype.card ι * N)).comap (LinearMap.lsmul R K a)) hw
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hw
  choose g hg using fun t => (f t).2
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := N) g (by simp)
  obtain ⟨s, hs, hsN⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hi)
  have h1 {u : K} (hu : u ∈ U N) (t : Finset (Fin (Fintype.card ι * N + 1))) :
      u * ∏ l ∈ t, (f l : K) ∈ U (N + t.card) := by
    induction t using Finset.induction_on with
    | empty => simpa using hu
    | insert l t hl ih =>
      rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl, mul_comm (f l : K), ← mul_assoc]
      exact hU _ (Submodule.mul_mem_mul ih (Submodule.subset_span (f l).2))
  have h2 := s.card_add_card_compl
  rw [hsN, Fintype.card_fin] at h2
  have h3 := h1 (h i) sᶜ
  rw [show N + sᶜ.card = Fintype.card ι * N by omega, smul_mul_assoc] at h3
  have h4 : ∏ l ∈ s, (f l : K) = x i ^ (N + 1) := (Finset.prod_eq_pow_card fun l hl => by
    rw [← hg, (Finset.mem_filter.1 (hs hl)).2]).trans (congrArg (x i ^ ·) hsN)
  rwa [← h4, s.prod_mul_prod_compl, ← List.prod_ofFn] at h3

section Chart

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {x : ι → K} {i : ι} (hi : x i ≠ 0)

include hi

/-- The functions on a chart are homogeneous fractions. -/
theorem exists_pow_mul_mem_pow {y : K} (hy : y ∈ Algebra.adjoin R (Set.range fun j => x j / x i)) :
    ∃ N, x i ^ N * y ∈ Submodule.span R (Set.range x) ^ N := by
  let M := Submodule.span R (Set.range x)
  have hx (n : ℕ) : x i ^ n ∈ M ^ n := Submodule.pow_mem_pow _
    (Submodule.subset_span (Set.mem_range_self i)) n
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨1, ?_⟩
    rw [pow_one, pow_one, mul_div_cancel₀ _ hi]
    exact Submodule.subset_span ⟨j, rfl⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨N, hN⟩ := hy
    obtain ⟨N', hN'⟩ := hy'
    refine ⟨N + N', ?_⟩
    rw [mul_add, pow_add, pow_add]
    refine add_mem ?_ ?_
    · rw [mul_right_comm]
      exact Submodule.mul_mem_mul hN (hx N')
    · rw [mul_assoc]
      exact Submodule.mul_mem_mul (hx N) hN'
  | mul y y' _ _ hy hy' =>
    obtain ⟨N, hN⟩ := hy
    obtain ⟨N', hN'⟩ := hy'
    exact ⟨N + N', by rw [pow_add, pow_add, mul_mul_mul_comm]; exact Submodule.mul_mem_mul hN hN'⟩

/-- Functions that vanish at the common zeros of linear forms on a fibre are homogeneous fractions
of the ideal of these zeros. -/
theorem exists_pow_mul_mem_sup (p : Ideal R) {κ : Type*} {z : κ → K}
    {v : κ → Algebra.adjoin R (Set.range fun j => x j / x i)} (hv : ∀ l, (v l : K) = z l / x i)
    {y : Algebra.adjoin R (Set.range fun j => x j / x i)}
    (hy : y ∈ p.map (algebraMap R _) ⊔ Ideal.span (Set.range v)) :
    ∃ N, ∀ j ≥ N, x i ^ (j + 1) * (y : K) ∈ p • Submodule.span R (Set.range x) ^ (j + 1) ⊔
      Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ j := by
  let M := Submodule.span R (Set.range x)
  let U (N : ℕ) : Submodule R K := p • M ^ (N + 1) + Submodule.span R (Set.range z) * M ^ N
  have hU (N j : ℕ) : U N * M ^ j = U (N + j) := by
    rw [add_mul, smul_mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_right_comm N 1 j]
  have hmul {w y : K} {N j : ℕ} (hw : x i ^ j * w ∈ M ^ j) (hy : x i ^ (N + 1) * y ∈ U N) :
      x i ^ (N + j + 1) * (w * y) ∈ U (N + j) := by
    rw [← hU, show x i ^ (N + j + 1) * (w * y) = x i ^ (N + 1) * y * (x i ^ j * w) by ring]
    exact Submodule.mul_mem_mul hy hw
  have hx (j : ℕ) : x i ^ j * 1 ∈ M ^ j := by
    rw [mul_one]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self i)) j
  rw [Ideal.map, ← Ideal.span_union] at hy
  suffices H : ∃ N, x i ^ (N + 1) * (y : K) ∈ U N by
    obtain ⟨N, hN⟩ := H
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact one_mul (y : K) ▸ hmul (hx j) hN
  induction hy using Submodule.span_induction with
  | mem y hy =>
    refine ⟨0, ?_⟩
    rw [zero_add, pow_one]
    obtain ⟨b, hb, rfl⟩ | ⟨l, rfl⟩ := hy
    · refine Submodule.mem_sup_left ?_
      rw [zero_add, pow_one, mul_comm]
      exact (Algebra.smul_def b (x i)) ▸
        Submodule.smul_mem_smul hb (Submodule.subset_span (Set.mem_range_self i))
    · refine Submodule.mem_sup_right ?_
      rw [hv, mul_div_cancel₀ _ hi, pow_zero, mul_one]
      exact Submodule.subset_span (Set.mem_range_self l)
  | zero => exact ⟨0, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨N, hN⟩ := hy
    obtain ⟨N', hN'⟩ := hy'
    refine ⟨N + N', ?_⟩
    have h := add_mem (hmul (hx N') hN) (add_comm N N' ▸ hmul (hx N) hN')
    rwa [one_mul, one_mul, ← mul_add] at h
  | smul w y _ hy =>
    obtain ⟨N, hN⟩ := hy
    obtain ⟨j, hj⟩ := exists_pow_mul_mem_pow hi w.2
    exact ⟨N + j, hmul hj hN⟩

end Chart

section Fibre

variable {k : Type u} [Field k] [Infinite k] {R K : Type u} {ι : Type*} [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [Field K] [Algebra R K] [Algebra k K] [IsScalarTower k R K] [Finite ι]
  {x : ι → K} (p : Ideal R) [p.IsPrime] (e : ℕ)
  (h : ∀ i, x i ≠ 0 → ∀ q : Ideal (Algebra.adjoin R (Set.range fun j => x j / x i)), q.IsPrime →
    q.comap (algebraMap R _) = p → ringKrullDim (_ ⧸ q) ≤ ringKrullDim (R ⧸ p) + e)

include h

/-- Linear forms without a common zero on a fibre, on the charts. -/
theorem exists_smul_pow_mem_sup : ∃ z : Fin (e + 1) → K,
    (∀ j, z j ∈ Submodule.span k (Set.range x)) ∧ ∃ a ∉ p, ∀ i, ∃ N, ∀ j ≥ N,
      a • x i ^ (j + 1) ∈ p • Submodule.span R (Set.range x) ^ (j + 1) ⊔
        Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ j := by
  classical
  have := Fintype.ofFinite ι
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  -- the charts
  let A (t : {i // x i ≠ 0}) := Algebra.adjoin R (Set.range fun j => x j / x t)
  have hfin t : Algebra.FiniteType R (A t) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  have hN t : IsNoetherianRing (A t) := Algebra.FiniteType.isNoetherianRing R (A t)
  let y t (j : ι) : A t := ⟨x j / x t, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let L t : (ι → k) →ₗ[k] A t := Fintype.linearCombination k (y t)
  obtain ⟨v, hv⟩ := exists_forms_ringKrullDim_add_le L (fun t => ⟨Pi.single t 1,
      (Fintype.linearCombination_apply_single k (y t) t.1 1).trans
        ((one_smul k _).trans (Subtype.ext (div_self t.2)))⟩)
    (Q := fun t q => q.comap (algebraMap R (A t)) = p) (fun t => p.map (algebraMap R (A t)))
    (fun t q q' hp hle hq => le_antisymm ((Ideal.comap_mono hle).trans hq.le)
      (Ideal.map_le_iff_le_comap.1 hp)) (fun t q hq => Ideal.map_le_iff_le_comap.2 hq.ge)
    (fun t q hq hqp => h t t.2 q hq hqp) (e + 1)
  let z j := Fintype.linearCombination k x (v j)
  have hz t j : (L t (v j) : K) = z j / x t := by
    simp [L, z, y, Fintype.linearCombination_apply, Finset.sum_mul, div_eq_mul_inv]
  -- the forms have no common zero on the fibre
  have h1 t : ∃ a ∉ p, algebraMap R (A t) a ∈
      p.map (algebraMap R (A t)) ⊔ Ideal.span (Set.range fun j => L t (v j)) := by
    by_contra! H
    obtain ⟨q, hq, hJ, hS⟩ := Ideal.exists_le_prime_disjoint _
      (p.primeCompl.map (algebraMap R (A t))) (Set.disjoint_left.2 fun w hw => by
        rintro ⟨a, ha, rfl⟩
        exact H a ha hw)
    have hqp : q.comap (algebraMap R (A t)) = p := le_antisymm (fun a ha => by
      by_contra hap
      exact Set.disjoint_left.1 hS ha ⟨a, hap, rfl⟩)
      (Ideal.map_le_iff_le_comap.1 (le_sup_left.trans hJ))
    have h2 := hv t q hq hqp fun j => hJ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    have h3 : Algebra.FiniteType k (A t) := .trans ‹_› (hfin t)
    obtain ⟨m, hm, hm'⟩ :=
      Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := R ⧸ p)
    obtain ⟨n, hn, hn'⟩ :=
      Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A t ⧸ q)
    have h4 := trdeg_le_of_injective
      (Ideal.quotientMapₐ q (IsScalarTower.toAlgHom k R (A t)) hqp.ge)
      (Ideal.quotientMap_injective' (H := hqp.ge) hqp.le)
    rw [hm, hn, Nat.cast_le] at h4
    rw [hm', hn'] at h2
    norm_cast at h2
    omega
  choose a ha ha' using h1
  refine ⟨z, fun j => sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
    ∏ t, a t, fun hb => ?_, fun i => ?_⟩
  · obtain ⟨t, -, ht⟩ := Ideal.IsPrime.prod_mem_iff.1 hb
    exact ha t ht
  · by_cases hi : x i = 0
    · exact ⟨0, fun j _ => by
        rw [hi, zero_pow (Nat.succ_ne_zero _), smul_zero]
        exact zero_mem _⟩
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_sup hi p (hz ⟨i, hi⟩) (Ideal.mem_of_dvd _
      (map_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_univ _))) (ha' ⟨i, hi⟩))
    refine ⟨N, fun j hj => ?_⟩
    have h2 := (Algebra.smul_def (∏ t, a t) (x i ^ (j + 1))).trans (mul_comm _ _)
    exact h2 ▸ hN j hj

/-- **Few linear forms without a common zero on a fibre**: if the fibre over a prime `p` of the
closure of a point with projective coordinates `x` has dimension at most `e`, then `e + 1` linear
forms have no common zero on it. -/
theorem exists_linear_forms : ∃ z : Fin (e + 1) → K,
    (∀ j, z j ∈ Submodule.span k (Set.range x)) ∧ ∃ a ∉ p, ∃ m : ℕ,
      ∀ w ∈ Submodule.span R (Set.range x) ^ (m + 1),
        a • w ∈ Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ m := by
  have := Fintype.ofFinite ι
  obtain ⟨z, hz, b, hb, hN⟩ := exists_smul_pow_mem_sup (k := k) p e h
  choose N hN using hN
  let U (N : ℕ) : Submodule R K := p • Submodule.span R (Set.range x) ^ (N + 1) ⊔
      Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ N
  obtain ⟨m, hm⟩ := exists_forall_smul_mem_of_pow (U := U) (fun m =>
    ((Submodule.sup_mul _ _ _).trans (congrArg₂ (· ⊔ ·) (by rw [smul_mul_assoc, ← pow_succ])
      (by rw [mul_assoc, ← pow_succ]))).le) fun i => hN i _ (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨c, hc, hcm⟩ := exists_smul_mem_of_forall_smul_mem_sup
    ((Submodule.fg_span (Set.finite_range x)).pow (m + 1)) hb hm
  exact ⟨z, hz, c, hc, m, hcm⟩

end Fibre

end StatementNotions.GenusOne
