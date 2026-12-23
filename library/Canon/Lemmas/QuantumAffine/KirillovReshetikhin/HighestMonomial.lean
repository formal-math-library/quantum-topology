/-
Kirillov–Reshetikhin modules as the simple modules of a given highest monomial.
-/
import Canon.Lemmas.Checks.QuantumAffine.HighestModules
import Canon.Lemmas.Checks.QuantumAffine.LWeight
import Canon.Lemmas.Checks.QuantumAffine.LWeightSpace
import Canon.Lemmas.QuantumAffine.CharacterPushforward
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Module

/-!
# Kirillov–Reshetikhin modules and their highest monomials

The source defines a Kirillov–Reshetikhin module as the simple module of the quantum loop algebra
whose ℓ-highest weight is the monomial `Y_{i,a} Y_{i,a q_i²} ⋯ Y_{i,a q_i^(2k-2)}`: a vector of the
ℓ-weight space of this monomial is killed by the raising modes and generates the module under the
lowering modes. That such a module has finite dimension and is of type 1 is a theorem.

## Main results

* `QuantumGroup.QuantumAffine.isTypeOne_of_mem_weightSpace`: a simple module with a weight vector is
  of type 1.
* `QuantumGroup.QuantumAffine.isKirillovReshetikhin_iff_highest`: the definition of the source.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

/-- Finitely many commuting operators that are nilpotent at a nonzero vector have a common zero
other than `0`. -/
theorem exists_common_zero_of_commute {ι K V : Type*} [Finite ι] [Ring K] [AddCommGroup V]
    [Module K V] {N : ι → End K V} (hN : ∀ i j, Commute (N i) (N j)) {v : V} (h0 : v ≠ 0)
    (hv : ∀ i, ∃ p : ℕ, (N i ^ p) v = 0) : ∃ u ≠ 0, ∀ i, N i u = 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ S : Finset ι, ∃ u ≠ 0, (∀ i, ∃ p : ℕ, (N i ^ p) u = 0) ∧ ∀ i ∈ S, N i u = 0 by
    obtain ⟨u, hu, -, h⟩ := h Finset.univ
    exact ⟨u, hu, fun i => h i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨v, h0, hv, by simp⟩
  | insert j S hj ih =>
    obtain ⟨u, hu, hp, hS⟩ := ih
    have hc (i : ι) (p m : ℕ) : (N i ^ p) ((N j ^ m) u) = (N j ^ m) ((N i ^ p) u) := by
      rw [← End.mul_apply, ← End.mul_apply, ((hN i j).pow_pow p m).eq]
    obtain ⟨p, hp0, hp1⟩ : ∃ p : ℕ, (N j ^ p) u ≠ 0 ∧ (N j ^ (p + 1)) u = 0 := by
      have h := Nat.find_spec (hp j)
      rcases hn : Nat.find (hp j) with - | p
      · rw [hn, pow_zero, End.one_apply] at h
        exact absurd h hu
      · exact ⟨p, Nat.find_min (hp j) (by omega), hn ▸ h⟩
    refine ⟨(N j ^ p) u, hp0, fun i => ?_, fun i hi => ?_⟩
    · obtain ⟨r, hr⟩ := hp i
      exact ⟨r, by rw [hc, hr, map_zero]⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← End.mul_apply, ← pow_succ', hp1]
      · have := hc i 1 p
        rw [pow_one] at this
        rw [this, hS i hi, map_zero]

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The modes of a current shift the weights. -/
theorem x_smul_mem_shifted {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace C q V μ) (s : ℤˣ) (j : I)
    (l : ℤ) : x C q s j l • v ∈ weightSpace C q V fun i => μ i + s * C.cartan i j := by
  intro i
  rw [← mul_smul, k_mul_x, smul_assoc, mul_smul, hv i, smul_comm (x C q s j l), smul_smul,
    ← Units.val_mul, ← zpow_add, add_comm]

/-- A simple module over the loop algebra with a weight vector is of type 1. -/
theorem isTypeOne_of_mem_weightSpace [IsSimpleModule (QuantumAffine C q) V]
    (hc : ∀ v : V, cHalf C q 1 • v = v) (hq : ¬ IsOfFinOrder q) {μ : I → ℤ} {u : V}
    (hu : u ∈ weightSpace C q V μ) (h0 : u ≠ 0) : IsTypeOne C q V := by
  have hmap {f : End ℂ V} (σ : (I → ℤ) → I → ℤ)
      (hf : ∀ y, ∀ v ∈ weightSpace C q V y, f v ∈ weightSpace C q V (σ y)) :
      ∀ v ∈ ⨆ y, weightSpace C q V y, f v ∈ ⨆ y, weightSpace C q V y := fun v hv =>
    (iSup_le fun y w hw => Submodule.mem_iSup_of_mem (σ y) (hf y w hw) :
      (⨆ y, weightSpace C q V y) ≤ (⨆ y, weightSpace C q V y).comap f) hv
  refine ⟨hc, (isSimple_loopAction hc (qPow_sub_inv_ne_zero hq) _ (fun j l v hv => ?_)
    (fun j l v hv => ?_) fun y v hv => ?_).resolve_left fun h => h0 ?_⟩
  · exact hmap _ (fun y w hw => x_smul_mem_shifted hw 1 j l) v hv
  · exact hmap _ (fun y w hw => x_smul_mem_shifted hw (-1) j l) v hv
  · refine hmap id (fun z w hw i => ?_) v hv
    have hk (w : V) : k C q 1 i • w = phiMode C q V 1 i 0 w := by simp [phiMode, phi_zero]
    have h (s : ℤˣ) (j : I) (n : ℕ) : k C q 1 i • phiMode C q V s j n w =
        ((qPow C q i ^ z i : ℂˣ) : ℂ) • phiMode C q V s j n w := by
      rw [hk, ← End.mul_apply, (commute_phiMode hc 1 s i j 0 n).eq, End.mul_apply, ← hk, hw i,
        map_smul]
    rcases y with ⟨j, n⟩ | ⟨j, n⟩
    exacts [h 1 j n, h (-1) j n]
  · exact (Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_iSup_of_mem μ hu)

variable [DecidableEq I]

/-- The eigenvalue of `k_i` that belongs to a monomial. -/
theorem lWeightEigenvalue_zero (m : I × ℂˣ →₀ ℤ) (i : I) :
    lWeightEigenvalue C q m 1 i 0 = ((qPow C q i ^ monomialWeight m i : ℂˣ) : ℂ) := by
  rw [qPow, ← monomialEigen_zero_mode, Checks.QuantumAffine.monomialEigen_eq]
  rfl

/-- A module with a nonzero ℓ-weight space has a weight vector. -/
theorem exists_mem_weightSpace_of_mem_lWeightSpace [Finite I] {m : I × ℂˣ →₀ ℤ} {v : V}
    (hv : v ∈ lWeightSpace C q V m) (h0 : v ≠ 0) :
    ∃ u ≠ 0, u ∈ weightSpace C q V (monomialWeight m) := by
  obtain ⟨p, hp⟩ := mem_lWeightSpace.1 hv
  have hk (i : I) : Algebra.lsmul ℂ ℂ V (phi C q 1 i ((1 : ℤˣ) * (0 : ℕ))) =
      Algebra.lsmul ℂ ℂ V (k C q 1 i) := by simp [phi_zero]
  have hc (i j : I) :
      Commute (Algebra.lsmul ℂ ℂ V (k C q 1 i) - lWeightEigenvalue C q m 1 i 0 • 1)
        (Algebra.lsmul ℂ ℂ V (k C q 1 j) - lWeightEigenvalue C q m 1 j 0 • 1) := by
    have h : Commute (Algebra.lsmul ℂ ℂ V (k C q 1 i)) (Algebra.lsmul ℂ ℂ V (k C q 1 j)) :=
      (show Commute (k C q 1 i) (k C q 1 j) from k_mul_k_comm i j).map _
    exact (h.sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  obtain ⟨u, hu, h⟩ := exists_common_zero_of_commute hc h0
    fun i => ⟨p, by have := hp 1 i 0; rwa [hk] at this⟩
  refine ⟨u, hu, fun i => ?_⟩
  have := h i
  rw [LinearMap.sub_apply, sub_eq_zero, lWeightEigenvalue_zero] at this
  exact this

/-- The Cartan modes act on a vector of an ℓ-weight space by the eigenvalues of the monomial when
the vector generates the module under the lowering modes. -/
theorem phi_smul_of_mem_lWeightSpace [Fintype I] (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) (h1 : IsTypeOne C q V) {m : I × ℂˣ →₀ ℤ} {v : V}
    (hv : v ∈ lWeightSpace C q V m)
    (hs : ∀ w, ∃ u ∈ Algebra.adjoin ℂ (Set.range fun y : I × ℤ => x C q (-1) y.1 y.2), u • v = w)
    (s : ℤˣ) (i : I) (n : ℕ) :
    phi C q s i (s * n) • v = lWeightEigenvalue C q m s i n • v := by
  set μ := monomialWeight m
  set L : Submodule ℂ V :=
    ⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ β ≠ 0), weightSpace C q V (μ - C.toWeight β)
  have hμ : v ∈ weightSpace C q V μ := fun j => by
    have h := phiMode_zero_apply_of_mem_maxGenEigenspace h1 (i := j) (u := v)
      (c := lWeightEigenvalue C q m 1 j 0) (by
        simpa [phiMode] using! lWeightSpace_le_maxGenEigenspace 1 j 0 hv)
    rw [← lWeightEigenvalue_zero]
    simpa [phiMode, phi_zero] using! h
  have hL (j : I) (l : ℤ) {w : V} (hw : w ∈ Submodule.span ℂ {v} ⊔ L) :
      x C q (-1) j l • w ∈ L := by
    obtain ⟨w₁, h₁, w₂, h₂, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h₁
    rw [smul_add, smul_comm]
    have hx {β : I → ℤ} (hβ : 0 ≤ β) {w : V} (hw : w ∈ weightSpace C q V (μ - C.toWeight β)) :
        x C q (-1) j l • w ∈ L := by
      refine Submodule.mem_iSup_of_mem (β + Pi.single j 1) (Submodule.mem_iSup_of_mem ⟨?_, ?_⟩ ?_)
      · exact add_nonneg hβ (Pi.single_nonneg.2 zero_le_one)
      · intro h
        have h1 := congrFun h j
        have h2 := hβ j
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h1 h2
        omega
      · rw [C.toWeight_add, C.toWeight_single, ← sub_sub]
        exact x_smul_mem_weightSpace hw j l
    refine L.add_mem (L.smul_mem c (hx le_rfl (by rwa [C.toWeight_zero, sub_zero]))) ?_
    exact (iSup₂_le fun β hβ w hw => hx hβ.1 hw :
      L ≤ L.comap (Algebra.lsmul ℂ ℂ V (x C q (-1) j l))) h₂
  have hM (w : V) : w ∈ Submodule.span ℂ {v} ⊔ L := by
    obtain ⟨u, hu, rfl⟩ := hs w
    suffices h : ∀ w ∈ Submodule.span ℂ {v} ⊔ L, u • w ∈ Submodule.span ℂ {v} ⊔ L from
      h v (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨y, rfl⟩ := hu
      exact fun w hw => Submodule.mem_sup_right (hL _ _ hw)
    | algebraMap r =>
      intro w hw
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ r hw
    | add a b _ _ ha hb =>
      intro w hw
      rw [add_smul]
      exact Submodule.add_mem _ (ha w hw) (hb w hw)
    | mul a b _ _ ha hb =>
      intro w hw
      rw [mul_smul]
      exact ha _ (hb w hw)
  have hφ : phi C q s i (s * n) • v ∈ weightSpace C q V μ := fun j => by
    have hk (w : V) : k C q 1 j • w = phiMode C q V 1 j 0 w := by simp [phiMode, phi_zero]
    have he : phi C q s i (s * n) • v = phiMode C q V s i n v := rfl
    rw [he, hk, ← End.mul_apply, (commute_phiMode h1.1 1 s j i 0 n).eq, End.mul_apply, ← hk, hμ j,
      map_smul]
  obtain ⟨z', hz', z, hz, h⟩ := Submodule.mem_sup.1 (hM (phi C q s i (s * n) • v))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
  obtain rfl : z = 0 := Submodule.disjoint_def.1 (Checks.QuantumAffine.disjoint_weightSpace hC hq) z
    ((Submodule.add_mem_iff_right _ (Submodule.smul_mem _ c hμ)).1 (h ▸ hφ)) hz
  rw [add_zero] at h
  obtain ⟨p, hp⟩ := mem_lWeightSpace.1 hv
  have hpow (p : ℕ) : ((Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n)) -
      lWeightEigenvalue C q m s i n • 1) ^ p) v = (c - lWeightEigenvalue C q m s i n) ^ p • v := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', End.mul_apply, ih, map_smul, LinearMap.sub_apply, Algebra.lsmul_apply, ← h,
        LinearMap.smul_apply, End.one_apply, ← sub_smul, smul_smul, ← pow_succ]
  have := hp s i n
  rw [hpow, smul_eq_zero] at this
  rcases this with h0 | h0
  · rw [← h, sub_eq_zero.1 (eq_zero_of_pow_eq_zero h0)]
  · rw [h0, smul_zero, smul_zero]

omit [DecidableEq I] in
/-- A highest ℓ-weight vector is one for the numbers by which the Cartan modes act on it. -/
theorem isHighestLWeightVectorOf_of_phi_smul {γ : ℤˣ → I → ℕ → ℂ} {v : V} (h0 : v ≠ 0)
    (hc : cHalf C q 1 • v = v) (hx : ∀ i r, x C q 1 i r • v = 0)
    (h : ∀ (s : ℤˣ) (i : I) (n : ℕ), phi C q s i (s * n) • v = γ s i n • v) :
    IsHighestLWeightVectorOf C q V
      (fun s i n => if 0 ≤ (s : ℤ) * n then γ s i ((s : ℤ) * n).toNat else 0) v := by
  refine ⟨h0, hc, hx, fun s j n => ?_⟩
  dsimp only
  split_ifs with hn
  · rw [← h, Int.toNat_of_nonneg hn, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  · rw [phi, freePhi, if_neg hn, map_zero, zero_smul, zero_smul]

omit [DecidableEq I] in
/-- The highest ℓ-weight vectors of the polynomials `∏ (1 - b u)` are the nonzero vectors that the
raising modes kill and on which the Cartan modes act by the eigenvalues of `∏ Y_{i,b}`. -/
theorem isHighestLWeightVector_iff_monomial {P : I → Polynomial ℂ} {μ : I → Multiset ℂˣ}
    {m : I × ℂˣ →₀ ℤ} (hP : ∀ i, P i = Checks.QuantumAffine.pointPolynomial (μ i))
    (hm : ∀ i a, m (i, a) = (μ i).count a) {v : V} :
    IsHighestLWeightVector C q V P v ↔
      v ≠ 0 ∧ cHalf C q 1 • v = v ∧ (∀ i r, x C q 1 i r • v = 0) ∧
        ∀ (s : ℤˣ) (i : I) (n : ℕ),
          phi C q s i (s * n) • v = lWeightEigenvalue C q m s i n • v := by
  have hP0 (i : I) : (P i).coeff 0 = 1 := by
    rw [hP, Checks.QuantumAffine.pointPolynomial_coeff_zero]
  have he (i : I) := Checks.QuantumAffine.lWeightEigenvalue_eq (C := C) (q := q) (m := m) (i := i)
    (μ := μ i) (ν := 0) (fun a => by rw [hm, Multiset.count_zero, Nat.cast_zero, sub_zero])
  simp only [← hP, show Checks.QuantumAffine.pointPolynomial 0 = 1 by
    simp [Checks.QuantumAffine.pointPolynomial]] at he
  refine and_congr_right fun h0 => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h s i n => ?_, fun h i => ⟨hP0 i, fun s => PowerSeries.mk (lWeightEigenvalue C q m s i),
      fun s n => by rw [h, PowerSeries.coeff_mk], ?_, ?_⟩⟩
  · obtain ⟨-, Ψ, hΨ, h1, h2⟩ := h i
    rw [← Checks.QuantumAffine.coe_eq_lWeightFunction_iff _ (hP0 i), ← (he i).1] at h1
    rw [← Checks.QuantumAffine.coe_eq_atInfinity_lWeightFunction_iff _ (hP0 i), ← (he i).2] at h2
    rw [hΨ]
    congr 1
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [HahnSeries.ofPowerSeries_injective h1, PowerSeries.coeff_mk]
    · rw [HahnSeries.ofPowerSeries_injective h2, PowerSeries.coeff_mk]
  · rw [← Checks.QuantumAffine.coe_eq_lWeightFunction_iff _ (hP0 i), (he i).1]
  · rw [← Checks.QuantumAffine.coe_eq_atInfinity_lWeightFunction_iff _ (hP0 i), (he i).2]

omit [DecidableEq I] in
/-- The lowering modes generate a simple module from a highest ℓ-weight vector. -/
theorem exists_mem_adjoin_smul_eq [IsSimpleModule (QuantumAffine C q) V] (hq : ¬ IsOfFinOrder q)
    (hc : ∀ v : V, cHalf C q 1 • v = v) {γ : ℤˣ → I → ℕ → ℂ} {v : V} (h0 : v ≠ 0)
    (hx : ∀ i r, x C q 1 i r • v = 0)
    (h : ∀ (s : ℤˣ) (i : I) (n : ℕ), phi C q s i (s * n) • v = γ s i n • v) (w : V) :
    ∃ u ∈ Algebra.adjoin ℂ (Set.range fun y : I × ℤ => x C q (-1) y.1 y.2), u • v = w := by
  set U := Algebra.adjoin ℂ (Set.range fun y : I × ℤ => x C q (-1) y.1 y.2)
  set M : Submodule ℂ V := U.toSubmodule.map
    ((LinearMap.toSpanSingleton (QuantumAffine C q) V v).restrictScalars ℂ)
  set A := loopAction C q V hc (qPow_sub_inv_ne_zero hq)
  have hM (n : ℕ) : A.layer v n ≤ M := by
    induction n with
    | zero => exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, U.one_mem, one_smul _ v⟩
    | succ n ih =>
      refine A.lowered_le fun i r w hw => ?_
      obtain ⟨u, hu, rfl⟩ := ih hw
      exact ⟨x C q (-1) i r * u, U.mul_mem (Algebra.subset_adjoin ⟨(i, r), rfl⟩) hu,
        mul_smul _ _ v⟩
  have htop := A.iSup_layer_eq_top (fun i => sub_inv_pow_ne_zero hq (C.d_pos i))
    (p := Sum.elim (fun y => γ 1 y.1 y.2) fun y => γ (-1) y.1 y.2) (v := v) (fun y => by
      rcases y with ⟨i, n⟩ | ⟨i, n⟩
      exacts [h 1 i n, h (-1) i n]) hx h0 (isSimple_loopAction hc (qPow_sub_inv_ne_zero hq))
  obtain ⟨u, hu, rfl⟩ := iSup_le hM (htop ▸ Submodule.mem_top : w ∈ ⨆ n, A.layer v n)
  exact ⟨u, hu, rfl⟩

/-- **Kirillov–Reshetikhin modules** are the simple modules of the quantum loop algebra whose
ℓ-highest weight is `Y_{i,a} Y_{i,a q_i²} ⋯ Y_{i,a q_i^(2k-2)}`: a vector of the ℓ-weight space of
this monomial is killed by the raising modes and generates the module under the lowering modes. -/
theorem isKirillovReshetikhin_iff_highest [Fintype I]
    (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {i : I} {k : ℕ} {a : ℂˣ} :
    IsKirillovReshetikhin C q V i k a ↔
      (∀ w : V, cHalf C q 1 • w = w) ∧ IsSimpleModule (QuantumAffine C q) V ∧
        ∃ v ∈ lWeightSpace C q V
            (∑ s ∈ Finset.range k, Finsupp.single (i, a * qPow C q i ^ (2 * s)) 1),
          (∀ w, ∃ u ∈ Algebra.adjoin ℂ (Set.range fun y : I × ℤ => x C q (-1) y.1 y.2),
            u • v = w) ∧ ∀ j r, x C q 1 j r • v = 0 := by
  set μ : I → Multiset ℂˣ := fun j =>
    if j = i then (Multiset.range k).map fun t => a * qPow C q i ^ (2 * t) else 0 with hμ
  set m : I × ℂˣ →₀ ℤ := ∑ s ∈ Finset.range k, Finsupp.single (i, a * qPow C q i ^ (2 * s)) 1
  have hP (j : I) : (if j = i then krPolynomial C q i k a else 1) =
      Checks.QuantumAffine.pointPolynomial (μ j) := by
    simp only [hμ, Checks.QuantumAffine.pointPolynomial]
    split_ifs <;> simp [krPolynomial, Finset.prod_eq_multiset_prod, Multiset.map_map]
  have hm (j : I) (b : ℂˣ) : m (j, b) = (μ j).count b := by
    rcases eq_or_ne j i with rfl | hj
    · rw [← Checks.QuantumAffine.variablesAt_apply j (μ j) b]
      congr 1
      simp [m, hμ, variablesAt, Finset.sum_eq_multiset_sum, Multiset.map_map]
    · simp [m, hμ, hj, Finsupp.finsetSum_apply]
  constructor
  · rintro ⟨hf, h1, hs, v, hv⟩
    have hv' : IsHighestLWeightVector C q V
      (fun j => if j = i then krPolynomial C q i k a else 1) v := by convert hv
    obtain ⟨h0, -, hx, h⟩ := (isHighestLWeightVector_iff_monomial hP hm).1 hv'
    refine ⟨h1.1, hs, v, mem_lWeightSpace.2 ⟨1, fun s j n => ?_⟩, fun w => ?_, hx⟩
    · rw [pow_one, LinearMap.sub_apply, sub_eq_zero]
      exact h s j n
    · exact exists_mem_adjoin_smul_eq hq h1.1 h0 hx h w
  · rintro ⟨hc, hs, v, hv, hg, hx⟩
    have h0 : v ≠ 0 := by
      rintro rfl
      have := IsSimpleModule.nontrivial (QuantumAffine C q) V
      obtain ⟨w, hw⟩ := exists_ne (0 : V)
      obtain ⟨u, -, rfl⟩ := hg w
      exact hw (smul_zero u)
    obtain ⟨u, hu, hμ⟩ := exists_mem_weightSpace_of_mem_lWeightSpace hv h0
    have h1 := isTypeOne_of_mem_weightSpace hc hq hμ hu
    have hφ := phi_smul_of_mem_lWeightSpace hC hq h1 hv hg
    have hv' := (isHighestLWeightVector_iff_monomial hP hm).2 ⟨h0, hc v, hx, hφ⟩
    refine ⟨?_, h1, hs, v, by convert hv'⟩
    obtain ⟨W, _, _, _, _, hf, h1', hs', w, hw⟩ := exists_isKirillovReshetikhin hC
      (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)) i k a
    have hw' : IsHighestLWeightVector C q W
      (fun j => if j = i then krPolynomial C q i k a else 1) w := by convert hw
    obtain ⟨hw0, hcw, hxw, hφw⟩ := (isHighestLWeightVector_iff_monomial hP hm).1 hw'
    obtain ⟨⟨N, hN, -⟩, hV⟩ := Checks.QuantumAffine.existsUnique_simple_quotient hC hq h1
      (isHighestLWeightVectorOf_of_phi_smul h0 (hc v) hx hφ)
    obtain ⟨e⟩ := hV N hN
    obtain ⟨e'⟩ := (Checks.QuantumAffine.existsUnique_simple_quotient hC hq h1'
      (isHighestLWeightVectorOf_of_phi_smul hw0 hcw hxw hφw)).2 N hN
    exact Module.Finite.equiv ((e'.symm.trans e).restrictScalars ℂ)

end QuantumGroup.QuantumAffine
