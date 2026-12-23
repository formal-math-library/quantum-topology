import Canon.Lemmas.RingTheory.Filtered.SymbolHomology
import Canon.Lemmas.RingTheory.FreeResolutionDual.RegularLocal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Integer

/-!
# Transposed resolutions over a regular ring

Let an exact sequence of free modules over a regular ring `S` be given by matrices. At a prime
`q` the transposed sequence is exact in the places beyond the height of `q`; if `q` is a minimal
prime of the support of the cokernel, it is exact below the height and not exact at it. This is
the statement for the regular local ring `S_q`, with denominators cleared.
-/

namespace FilteredAlgebra

open Matrix

variable {S : Type*} [CommRing S] (q : Ideal S) [q.IsPrime]
  {ι κ μ : Type*} [Fintype ι] [Fintype κ]

/-- The local ring at the prime. -/
abbrev LocalAt : Type _ := Localization.AtPrime q

omit [Fintype κ] in
theorem exists_smul_eq_of_map_eq (x y : ι → S)
    (h : ∀ i, algebraMap S (LocalAt q) (x i) = algebraMap S (LocalAt q) (y i)) : ∃ s ∉ q, s • x =
        s • y := by
  classical
  choose c hc using fun i => (IsLocalization.eq_iff_exists q.primeCompl (LocalAt q)).1 (h i)
  refine ⟨((∏ i, c i : q.primeCompl) : S), (∏ i, c i).2, funext fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Submonoid.coe_finsetProd]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, mul_assoc, hc i]

omit [Fintype ι] [Fintype κ] in
theorem exists_smul_eq_map [Finite ι] (v : ι → (LocalAt q)) :
    ∃ (w : ι → S) (s : S), s ∉ q ∧ ∀ i, algebraMap S (LocalAt q) s * v i = algebraMap S (LocalAt
        q) (w i) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl v
  choose w hw using hb
  exact ⟨w, b, b.2, fun i => by rw [hw i, Algebra.smul_def]⟩

variable {q}

omit [Fintype κ] in
theorem map_vecMul_algebraMap (x : ι → S) (a : Matrix ι κ S) (j : κ) :
    algebraMap S (LocalAt q) ((x ᵥ* a) j) = ((fun i => algebraMap S (LocalAt q) (x i)) ᵥ* a.map
        (algebraMap S (LocalAt q))) j :=
  RingHom.map_vecMul _ a x j

/-- Localisation keeps a sequence of matrices exact. -/
theorem exact_vecMulLinear_map [Fintype μ] {a : Matrix ι κ S} {b : Matrix κ μ S}
    (h : LinearMap.range a.vecMulLinear = LinearMap.ker b.vecMulLinear) :
    Function.Exact (a.map (algebraMap S (LocalAt q))).vecMulLinear
      (b.map (algebraMap S (LocalAt q))).vecMulLinear := by
  intro v
  simp only [Matrix.vecMulLinear_apply, Set.mem_range]
  constructor
  · intro hv
    obtain ⟨w, s, hs, hw⟩ := exists_smul_eq_map q v
    have hwb : ∀ j, algebraMap S (LocalAt q) ((w ᵥ* b) j) = algebraMap S (LocalAt q) ((0 : μ → S)
        j) := fun j => by
      rw [map_vecMul_algebraMap, show (fun i => algebraMap S (LocalAt q) (w i)) = algebraMap S
          (LocalAt q) s • v from
        funext fun i => (hw i).symm, Matrix.smul_vecMul, hv, smul_zero, Pi.zero_apply,
        Pi.zero_apply, map_zero]
    obtain ⟨t, ht, htw⟩ := exists_smul_eq_of_map_eq q _ _ hwb
    rw [smul_zero, ← Matrix.smul_vecMul] at htw
    obtain ⟨u, hu⟩ := h.ge (LinearMap.mem_ker.2 htw : t • w ∈ LinearMap.ker b.vecMulLinear)
    rw [Matrix.vecMulLinear_apply] at hu
    have hst : IsUnit (algebraMap S (LocalAt q) (t * s)) :=
      IsLocalization.map_units (LocalAt q) (⟨t * s, fun hm => (‹q.IsPrime›.mem_or_mem hm).elim ht
          hs⟩ :
        q.primeCompl)
    refine ⟨fun i => (↑hst.unit⁻¹ : (LocalAt q)) * algebraMap S (LocalAt q) (u i), ?_⟩
    rw [show (fun i => (↑hst.unit⁻¹ : (LocalAt q)) * algebraMap S (LocalAt q) (u i)) =
      (↑hst.unit⁻¹ : (LocalAt q)) • fun i => algebraMap S (LocalAt q) (u i) from rfl,
          Matrix.smul_vecMul]
    funext j
    have e : algebraMap S (LocalAt q) (t * w j) = algebraMap S (LocalAt q) (t * s) * v j := by
      rw [map_mul, map_mul, ← hw j, mul_assoc]
    rw [Pi.smul_apply, ← map_vecMul_algebraMap, hu, Pi.smul_apply, smul_eq_mul, smul_eq_mul, e,
      ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  · rintro ⟨y, rfl⟩
    have hab : a * b = 0 := by
      classical
      refine funext fun i => ?_
      have := h.le ⟨Pi.single i 1, rfl⟩
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
        Matrix.vecMul_vecMul, Matrix.single_one_vecMul] at this
      exact this
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, hab, Matrix.map_zero _ (map_zero _),
      Matrix.vecMul_zero]

variable {rk : ℕ → ℕ} (a : ∀ k, Matrix (Fin (rk (k + 1))) (Fin (rk k)) S)

variable (q rk) in
/-- The localised free modules. -/
abbrev LocalFree (k : ℕ) : Type _ := Fin (rk k) → (LocalAt q)

variable (q) in
/-- The localised differentials as linear maps. -/
noncomputable def localDifferential (k : ℕ) : LocalFree q rk (k + 1) →ₗ[(LocalAt q)] LocalFree q
    rk k :=
  ((a k).map (algebraMap S (LocalAt q))).vecMulLinear

theorem exact_localDifferential
    (ha : ∀ k, LinearMap.range (a (k + 1)).vecMulLinear = LinearMap.ker (a k).vecMulLinear)
    (k : ℕ) : Function.Exact (localDifferential q a (k + 1)) (localDifferential q a k) :=
  exact_vecMulLinear_map (ha k)

omit [Fintype κ] in
theorem apply_eq_sum_mul (φ : (ι → (LocalAt q)) →ₗ[(LocalAt q)] (LocalAt q)) [DecidableEq ι] (x :
    ι → (LocalAt q)) :
    φ x = ∑ i, x i * φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp

theorem isExactAtPrime_of_cochainsExactAt {i : ℕ}
    (h : LinearMap.CochainsExactAt (localDifferential q a) (LocalAt q) (i + 1)) :
    IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ := by
  classical
  intro v hv
  rw [Matrix.vecMul_transpose] at hv
  let φ : (Fin (rk (i + 1)) → (LocalAt q)) →ₗ[(LocalAt q)] (LocalAt q) :=
    Fintype.linearCombination (LocalAt q) fun j => algebraMap S (LocalAt q) (v j)
  have hφ : φ ∘ₗ localDifferential q a (i + 1) = 0 := by
    refine LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_
    have : ∑ j, algebraMap S (LocalAt q) (a (i + 1) l j) * algebraMap S (LocalAt q) (v j) = 0 := by
      simp only [← map_mul, ← map_sum]
      rw [show ∑ j, a (i + 1) l j * v j = 0 from congrFun hv l, map_zero]
    simpa [φ, localDifferential, Fintype.linearCombination_apply, Matrix.single_one_vecMul,
      Matrix.row] using this
  obtain ⟨ψ, hψ⟩ := h φ hφ
  have hval : ∀ l, ∑ j, algebraMap S (LocalAt q) (a i l j) * ψ (Pi.single j 1) = algebraMap S
      (LocalAt q) (v l) :=
    fun l => by
      have := LinearMap.congr_fun hψ (Pi.single l 1)
      rw [LinearMap.comp_apply, apply_eq_sum_mul (φ := ψ), apply_eq_sum_mul (φ := φ),
        Finset.sum_eq_single (f := fun j => (Pi.single l (1 : (LocalAt q)) : _ → (LocalAt q)) j *
            φ (Pi.single j 1))
          l (fun j _ hj => by simp [hj]) (by simp)] at this
      simpa [φ, localDifferential, Fintype.linearCombination_apply, Matrix.single_one_vecMul,
        Pi.single_apply, Matrix.row] using this
  obtain ⟨w, s, hs, hw⟩ := exists_smul_eq_map q fun j => ψ (Pi.single j 1)
  have heq : ∀ l, algebraMap S (LocalAt q) ((a i *ᵥ w) l) = algebraMap S (LocalAt q) ((s • v) l)
      := fun l => by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, ← hw, Pi.smul_apply, smul_eq_mul,
      mul_left_comm _ (algebraMap S (LocalAt q) s), ← Finset.mul_sum, hval]
  obtain ⟨t, ht, hts⟩ := exists_smul_eq_of_map_eq q _ _ heq
  exact ⟨t * s, fun hm => (‹q.IsPrime›.mem_or_mem hm).elim ht hs, t • w, by
    rw [Matrix.smul_vecMul, Matrix.vecMul_transpose, hts, mul_smul]⟩

theorem cochainsExactAt_of_isExactAtPrime {i : ℕ} (h : IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ) :
    LinearMap.CochainsExactAt (localDifferential q a) (LocalAt q) (i + 1) := by
  classical
  intro φ hφ
  obtain ⟨w, s, hs, hw⟩ := exists_smul_eq_map q fun j => φ (Pi.single j 1)
  have hcyc : ∀ l, algebraMap S (LocalAt q) ((a (i + 1) *ᵥ w) l) = algebraMap S (LocalAt q) ((0 :
      Fin (rk (i + 1 + 1)) → S) l) :=
    fun l => by
      have := LinearMap.congr_fun hφ (Pi.single l 1)
      rw [LinearMap.comp_apply, apply_eq_sum_mul (φ := φ)] at this
      have this' : ∑ j, algebraMap S (LocalAt q) (a (i + 1) l j) * φ (Pi.single j 1) = 0 := by
        simpa [localDifferential, Matrix.single_one_vecMul, Matrix.row] using this
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, ← hw,
        mul_left_comm _ (algebraMap S (LocalAt q) s), ← Finset.mul_sum, this', mul_zero,
            Pi.zero_apply,
        map_zero]
  obtain ⟨t, ht, htw⟩ := exists_smul_eq_of_map_eq q _ _ hcyc
  rw [smul_zero, ← Matrix.mulVec_smul, ← Matrix.vecMul_transpose] at htw
  obtain ⟨r, hr, u, hu⟩ := h _ htw
  have hunit : IsUnit (algebraMap S (LocalAt q) (r * (t * s))) :=
    IsLocalization.map_units (LocalAt q) (⟨r * (t * s), fun hm => (‹q.IsPrime›.mem_or_mem hm).elim
        hr
      fun hm => (‹q.IsPrime›.mem_or_mem hm).elim ht hs⟩ : q.primeCompl)
  refine ⟨Fintype.linearCombination (LocalAt q) fun j => (↑hunit.unit⁻¹ : (LocalAt q)) *
      algebraMap S (LocalAt q) (u j),
    LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_⟩
  have hul : algebraMap S (LocalAt q) ((u ᵥ* (a i)ᵀ) l) =
      algebraMap S (LocalAt q) (r * (t * s)) * φ (Pi.single l 1) := by
    rw [hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← hw l]
    simp only [map_mul, mul_assoc]
  rw [Matrix.vecMul_transpose] at hul
  simp only [Matrix.mulVec, dotProduct, map_sum] at hul
  have : ∑ j, algebraMap S (LocalAt q) (a i l j) * ((↑hunit.unit⁻¹ : (LocalAt q)) * algebraMap S
      (LocalAt q) (u j)) =
      φ (Pi.single l 1) := by
    simp only [mul_left_comm _ (↑hunit.unit⁻¹ : (LocalAt q)), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => (map_mul (algebraMap S (LocalAt q)) (a i l j) (u j)).symm,
        hul,
      ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  simpa [localDifferential, Fintype.linearCombination_apply, Matrix.single_one_vecMul,
    Matrix.row] using this

theorem isExactAtPrime_zero_of_cochainsExactAt
    (h : LinearMap.CochainsExactAt (localDifferential q a) (LocalAt q) 0) :
    IsExactAtPrime q (0 : Matrix (Fin 0) (Fin (rk 0)) S) (a 0)ᵀ := by
  classical
  intro v hv
  rw [Matrix.vecMul_transpose] at hv
  let φ : (Fin (rk 0) → (LocalAt q)) →ₗ[(LocalAt q)] (LocalAt q) := Fintype.linearCombination
      (LocalAt q) fun j => algebraMap S (LocalAt q) (v j)
  have hφ : φ ∘ₗ localDifferential q a 0 = 0 := by
    refine LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_
    have : ∑ j, algebraMap S (LocalAt q) (a 0 l j) * algebraMap S (LocalAt q) (v j) = 0 := by
      simp only [← map_mul, ← map_sum]
      rw [show ∑ j, a 0 l j * v j = 0 from congrFun hv l, map_zero]
    simpa [φ, localDifferential, Fintype.linearCombination_apply, Matrix.single_one_vecMul,
      Matrix.row] using this
  have heq : ∀ l, algebraMap S (LocalAt q) (v l) = algebraMap S (LocalAt q) ((0 : Fin (rk 0) → S)
      l) := fun l => by
    simpa [φ, Fintype.linearCombination_apply, Pi.single_apply] using
      LinearMap.congr_fun (h φ hφ) (Pi.single l 1)
  obtain ⟨t, ht, hts⟩ := exists_smul_eq_of_map_eq q _ _ heq
  exact ⟨t, ht, 0, by rw [Matrix.zero_vecMul, hts, smul_zero]⟩

variable {a}

theorem exists_natCast_eq_height [IsNoetherianRing S] :
    ∃ c : ℕ, q.height = c ∧ ringKrullDim (LocalAt q) = c := by
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := q))
  exact ⟨c, hc.symm, by rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (LocalAt q), ← hc]; rfl⟩

/-- Beyond the height of the prime the transposed sequence is exact at it. -/
theorem isExactAtPrime_of_height_lt [IsNoetherianRing S]
    [IsRegularLocalRing (LocalAt q)]
    (ha : ∀ k, LinearMap.range (a (k + 1)).vecMulLinear = LinearMap.ker (a k).vecMulLinear)
    {i : ℕ} (hi : q.height < (i + 1 : ℕ)) : IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ := by
  obtain ⟨c, hc, hdim⟩ := exists_natCast_eq_height (q := q)
  rw [hc, Nat.cast_lt] at hi
  refine isExactAtPrime_of_cochainsExactAt a ((LinearMap.cochainsExactAt_succ_iff _
    (fun k => (exact_localDifferential a ha k).linearMap_comp_eq_zero) i).2 ?_)
  exact IsRegularLocalRing.exact_dualMap_of_le hdim (exact_localDifferential a ha) (by omega)

/-- At a minimal prime of the support the transposed sequence is exact below the height and not
at it. -/
theorem isExactAtPrime_of_mem_minimalPrimes [IsNoetherianRing S]
    [IsRegularLocalRing (LocalAt q)]
    (ha : ∀ k, LinearMap.range (a (k + 1)).vecMulLinear = LinearMap.ker (a k).vecMulLinear)
    (hq : q ∈ (Module.annihilator S
      ((Fin (rk 0) → S) ⧸ LinearMap.range (a 0).vecMulLinear)).minimalPrimes) :
    (0 < q.height → IsExactAtPrime q (0 : Matrix (Fin 0) (Fin (rk 0)) S) (a 0)ᵀ) ∧
      (∀ i : ℕ, ((i + 1 : ℕ) : ℕ∞) < q.height → IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ) ∧
      ∀ i : ℕ, q.height = (i + 1 : ℕ) → ¬ IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ := by
  classical
  obtain ⟨c, hc, hdim⟩ := exists_natCast_eq_height (q := q)
  let d := localDifferential q a
  have hd : ∀ k, Function.Exact (d (k + 1)) (d k) := exact_localDifferential a ha
  let e := (LinearMap.range (d 0)).mkQ
  have he : Function.Exact (d 0) e := LinearMap.exact_map_mkQ_range (d 0)
  have hnt : Nontrivial ((Fin (rk 0) → (LocalAt q)) ⧸ LinearMap.range (d 0)) := by
    refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
    have hmem : ∀ j, ∃ s ∉ q, s • (Pi.single j 1 : Fin (rk 0) → S) ∈
        LinearMap.range (a 0).vecMulLinear := fun j => by
      obtain ⟨y, hy⟩ := htop.ge (Submodule.mem_top : (Pi.single j 1 : Fin (rk 0) → (LocalAt q)) ∈ ⊤)
      obtain ⟨w, s, hs, hw⟩ := exists_smul_eq_map q y
      have heq : ∀ l, algebraMap S (LocalAt q) ((w ᵥ* a 0) l) =
          algebraMap S (LocalAt q) ((s • (Pi.single j 1 : Fin (rk 0) → S)) l) := fun l => by
        rw [map_vecMul_algebraMap, show (fun i => algebraMap S (LocalAt q) (w i)) = algebraMap S
            (LocalAt q) s • y
          from funext fun i => (hw i).symm, Matrix.smul_vecMul,
          show y ᵥ* (a 0).map (algebraMap S (LocalAt q)) = Pi.single j 1 from hy]
        by_cases hl : l = j <;> simp [hl]
      obtain ⟨t, ht, hts⟩ := exists_smul_eq_of_map_eq q _ _ heq
      exact ⟨t * s, fun hm => (‹q.IsPrime›.mem_or_mem hm).elim ht hs, t • w, by
        rw [Matrix.vecMulLinear_apply, Matrix.smul_vecMul, hts, mul_smul]⟩
    choose s hs hs' using hmem
    have hann : ∏ j, s j ∈ Module.annihilator S
        ((Fin (rk 0) → S) ⧸ LinearMap.range (a 0).vecMulLinear) := by
      refine Module.mem_annihilator.2 fun x => ?_
      induction x using Submodule.Quotient.induction_on with
      | _ v =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, pi_eq_sum_univ' v,
          Finset.smul_sum]
        refine sum_mem fun j _ => ?_
        rw [smul_comm, ← Finset.prod_erase_mul Finset.univ s (Finset.mem_univ j), mul_smul]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hs' j))
    obtain ⟨j, -, hj⟩ := ‹q.IsPrime›.prod_mem_iff.1 (hq.1.2 hann)
    exact hs j hj
  have hsupp : Module.support (LocalAt q) ((Fin (rk 0) → (LocalAt q)) ⧸ LinearMap.range (d 0)) ⊆
      {IsLocalRing.closedPoint (LocalAt q)} := by
    intro P hP
    have hann := Module.annihilator_le_of_mem_support hP
    have hle : Module.annihilator S ((Fin (rk 0) → S) ⧸ LinearMap.range (a 0).vecMulLinear) ≤
        P.asIdeal.comap (algebraMap S (LocalAt q)) := fun s hs => by
      refine hann (Module.mem_annihilator.2 fun x => ?_)
      induction x using Submodule.Quotient.induction_on with
      | _ v =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, pi_eq_sum_univ' v,
          Finset.smul_sum]
        refine sum_mem fun j _ => ?_
        rw [smul_comm]
        refine Submodule.smul_mem _ _ ?_
        have := Module.mem_annihilator.1 hs (Submodule.Quotient.mk (Pi.single j 1))
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
        obtain ⟨u, hu⟩ := this
        refine ⟨fun l => algebraMap S (LocalAt q) (u l), ?_⟩
        simp only [d, localDifferential, Matrix.vecMulLinear_apply]
        rw [Matrix.vecMulLinear_apply] at hu
        funext l
        rw [← map_vecMul_algebraMap, hu]
        by_cases hl : l = j <;> simp [hl]
    have hPq : P.asIdeal.comap (algebraMap S (LocalAt q)) ≤ q := fun s hs => by
      by_contra hsq
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hs
        (IsLocalization.map_units (LocalAt q) (⟨s, hsq⟩ : q.primeCompl)))
    have heqq := le_antisymm hPq (hq.2 ⟨Ideal.IsPrime.comap _, hle⟩ hPq)
    refine PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal P.isPrime.ne_top) ?_)
    intro x hx
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
    have hr : r ∈ q := by
      by_contra hrq
      refine (IsLocalRing.maximalIdeal.isMaximal (LocalAt q)).ne_top (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mul_mem_right (algebraMap S (LocalAt q) s) _ hx) ?_)
      rw [IsLocalization.mk'_spec]
      exact IsLocalization.map_units (LocalAt q) (⟨r, hrq⟩ : q.primeCompl)
    rw [← heqq, Ideal.mem_comap, ← IsLocalization.mk'_spec (LocalAt q) r s] at hr
    exact (P.isPrime.mem_or_mem hr).resolve_right fun h => P.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units (LocalAt q) s))
  refine ⟨fun h0 => ?_, fun i hi => ?_, fun i hi hexact => ?_⟩
  · rw [hc, Nat.cast_pos] at h0
    exact isExactAtPrime_zero_of_cochainsExactAt a
      (IsRegularLocalRing.cochainsExactAt_of_lt hdim he hd hsupp h0)
  · rw [hc, Nat.cast_lt] at hi
    exact isExactAtPrime_of_cochainsExactAt a
      (IsRegularLocalRing.cochainsExactAt_of_lt hdim he hd hsupp hi)
  · rw [hc, Nat.cast_inj] at hi
    subst hi
    exact IsRegularLocalRing.not_cochainsExactAt hdim he (Submodule.mkQ_surjective _) hd hsupp
      (cochainsExactAt_of_isExactAtPrime a hexact)

/-- Away from the support of the cokernel the transposed sequence is exact everywhere. -/
theorem isExactAtPrime_of_smul_eq_zero {S : Type*} [CommRing S] {q : Ideal S} {rk : ℕ → ℕ}
    {a : ∀ k, Matrix (Fin (rk (k + 1))) (Fin (rk k)) S}
    (ha : ∀ k, LinearMap.range (a (k + 1)).vecMulLinear = LinearMap.ker (a k).vecMulLinear)
    {s : S} (hs : s ∉ q) (hann : s ∈ Module.annihilator S
      ((Fin (rk 0) → S) ⧸ LinearMap.range (a 0).vecMulLinear)) :
    IsExactAtPrime q (0 : Matrix (Fin 0) (Fin (rk 0)) S) (a 0)ᵀ ∧
      ∀ i, IsExactAtPrime q (a i)ᵀ (a (i + 1))ᵀ := by
  classical
  let d := fun k => (a k).vecMulLinear
  have hd : ∀ k, Function.Exact (d (k + 1)) (d k) := fun k =>
    LinearMap.exact_iff.2 (ha k).symm
  let e := (LinearMap.range (d 0)).mkQ
  have he : Function.Exact (d 0) e := LinearMap.exact_map_mkQ_range (d 0)
  have hs' : ∀ x : (Fin (rk 0) → S) ⧸ LinearMap.range (d 0), s • x = 0 :=
    Module.mem_annihilator.1 hann
  refine ⟨fun v hv => ⟨s, hs, 0, ?_⟩, fun i v hv => ?_⟩
  · obtain ⟨g, hg⟩ := LinearMap.exists_comp_eq_of_exact he
      (s • LinearMap.id : (Fin (rk 0) → S) →ₗ[S] _)
      (LinearMap.ext fun x => by simp [e, hs'])
    rw [Matrix.vecMul_transpose] at hv
    rw [Matrix.zero_vecMul]
    funext j
    have := congrArg (fun z => z ⬝ᵥ v) (LinearMap.congr_fun hg (Pi.single j 1))
    simp only [LinearMap.comp_apply, d, Matrix.vecMulLinear_apply, ← Matrix.dotProduct_mulVec,
      hv, dotProduct_zero, LinearMap.smul_apply, LinearMap.id_apply, smul_dotProduct,
      single_dotProduct, one_mul] at this
    exact this
  · obtain ⟨g, g', hgg⟩ := LinearMap.exists_homotopy_of_smul_eq_zero (F := fun k => Fin (rk k) → S)
      (d := d) he hd hs' i
    rw [Matrix.vecMul_transpose] at hv
    refine ⟨s, hs, fun j => g (Pi.single j 1) ⬝ᵥ v, ?_⟩
    rw [Matrix.vecMul_transpose]
    funext j
    have := congrArg (fun z => z ⬝ᵥ v) (LinearMap.congr_fun hgg (Pi.single j 1))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, d, Matrix.vecMulLinear_apply,
      add_dotProduct, ← Matrix.dotProduct_mulVec, hv, dotProduct_zero, zero_add,
      LinearMap.smul_apply, LinearMap.id_apply, smul_dotProduct, single_dotProduct, one_mul,
      Matrix.single_one_vecMul] at this
    rw [pi_eq_sum_univ' ((a i).row j), map_sum, sum_dotProduct] at this
    simpa [Matrix.mulVec, dotProduct, Matrix.row, Finset.mul_sum, mul_assoc] using this

end FilteredAlgebra
