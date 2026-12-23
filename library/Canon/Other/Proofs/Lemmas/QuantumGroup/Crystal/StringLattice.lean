import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Degree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.StringsModule

/-!
# Strings and lattices

In degrees where the word vectors are orthonormal or zero modulo `q`, in `f` and in every
`V(λ)`: the string components of a lattice vector are lattice vectors, strings over lattice
vectors are lattice vectors, and modulo `q` every word vector is the member of one string.

## Main statements

* `Canon.QuantumGroup.exists_latticeComponents`,
  `Canon.QuantumGroup.exists_latticeComponents_module`
* `Canon.QuantumGroup.exists_normalForm`, `Canon.QuantumGroup.exists_normalForm_module`
-/

noncomputable section

namespace Canon.QuantumGroup

open CrystalLattice

variable {I : Type*} {D : CartanDatum I}

/-- The tops of the strings of a lattice vector of `f` are lattice vectors, of a multiple of `q`
multiples of `q`. -/
lemma _root_.Canon.NegativeHalf.IsString.mem_latticePart {ν : I →₀ ℕ} {i : I}
    (h : ∀ μ ≤ ν, IsLatticeDegree D μ) {x : NegativeHalf D} {c : ℕ → NegativeHalf D}
    (hc : NegativeHalf.IsString i ν x c) (hx : x ∈ NegativeHalf.latticePart D ν) :
    (∀ m, c m ∈ NegativeHalf.latticePart D (ν - Finsupp.single i m)) ∧
      (x ∈ qMul (NegativeHalf.latticePart D ν) →
        ∀ m, c m ∈ qMul (NegativeHalf.latticePart D (ν - Finsupp.single i m))) := by
  have hν := (h ν le_rfl).orthonormal
  have key : ∀ r : RatFunc ℚ, r * r * NegativeHalf.form D x x ∈ regularAtZero →
      ∀ m, r • c m ∈ NegativeHalf.latticePart D (ν - Finsupp.single i m) := by
    intro r hr m
    rcases Nat.lt_or_ge (ν i) m with hm | hm
    · simp [hc.eq_zero m hm]
    refine mem_of_sum (N := fun _ => NegativeHalf D) (B := fun _ => NegativeHalf.form D)
      (s := Finset.range (ν i + 1)) (v := fun m => r • c m) (c := NegativeHalf.dividedNorm D i)
      (fun m _ => (h (ν - Finsupp.single i m) tsub_le_self).orthonormal)
      (fun m _ => NegativeHalf.isSmall_dividedNorm_sub_one i m)
      (fun m _ => Submodule.smul_mem _ _
        ((h (ν - Finsupp.single i m) tsub_le_self).mem_span (hc.mem m))) ?_ m
      (Finset.mem_range.2 (by omega))
    rw [hc.form_eq hc, Finset.mul_sum] at hr
    convert hr using 2 with b
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun m => by simpa using key 1 (by simpa using hν.bilin_mem hx hx) m,
    fun hq m => key _ ?_ m⟩
  have := hν.bilin_mem (v := (RatFunc.X : RatFunc ℚ)⁻¹ • x) hq
    (w := (RatFunc.X : RatFunc ℚ)⁻¹ • x) hq
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  rwa [mul_assoc]

/-- The string components of a lattice vector are lattice vectors. -/
lemma exists_latticeComponents {ν : I →₀ ℕ} (i : I)
    (h : ∀ μ ≤ ν, IsLatticeDegree D μ) {x : NegativeHalf D}
    (hx : x ∈ NegativeHalf.latticePart D ν) :
    ∃ u : ℕ → NegativeHalf D,
      (∀ m, u m ∈ NegativeHalf.latticePart D (ν - Finsupp.single i m)) ∧
      (∀ m, NegativeHalf.skewDerivation i (u m) = 0) ∧
      x = ∑ m ∈ Finset.range (ν i + 1), NegativeHalf.dividedPower i m * u m ∧
      (x ∈ qMul (NegativeHalf.latticePart D ν) →
        ∀ m, u m ∈ qMul (NegativeHalf.latticePart D (ν - Finsupp.single i m))) := by
  obtain ⟨c, hc⟩ := NegativeHalf.exists_isString i (NegativeHalf.latticePart_le ν hx)
  exact ⟨c, (hc.mem_latticePart h hx).1, hc.killed, hc.sum_eq, (hc.mem_latticePart h hx).2⟩

/-- A string member over a lattice vector is a lattice vector. -/
lemma dividedPower_mul_mem {i : I} {μ : I →₀ ℕ} {u : NegativeHalf D}
    (he : NegativeHalf.skewDerivation i u = 0) (hu : u ∈ NegativeHalf.latticePart D μ)
    (m : ℕ) :
    NegativeHalf.dividedPower i m * u ∈
      NegativeHalf.latticePart D (Finsupp.single i m + μ) := by
  induction m with
  | zero => simpa [NegativeHalf.dividedPower, qFactorial_zero] using hu
  | succ m ih =>
    rw [← NegativeHalf.kashiwaraF_dividedPower_mul he m, show Finsupp.single i (m + 1) + μ =
      Finsupp.single i 1 + (Finsupp.single i m + μ) by
        rw [← add_assoc, ← Finsupp.single_add, add_comm 1]]
    exact NegativeHalf.kashiwaraF_mem_latticePart D i ih

/-- Modulo `q` a word vector is the member of one string. -/
lemma exists_normalForm (i : I) : ∀ {ν : I →₀ ℕ} (_ : ∀ μ ≤ ν, IsCrystalDegree D μ)
    (w : List I), NegativeHalf.wordWeight w = ν →
    NegativeHalf.wordVector D w ∈ qMul (NegativeHalf.latticePart D ν) ∨
      ∃ (a : ℕ) (μ : I →₀ ℕ) (u : NegativeHalf D), Finsupp.single i a + μ = ν ∧
        u ∈ NegativeHalf.latticePart D μ ∧ NegativeHalf.skewDerivation i u = 0 ∧
        NegativeHalf.wordVector D w - NegativeHalf.dividedPower i a * u ∈
          qMul (NegativeHalf.latticePart D ν) := by
  intro ν
  induction hN : ν i using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    intro h w hw
    have hν := h ν le_rfl
    have hx : NegativeHalf.wordVector D w ∈ NegativeHalf.latticePart D ν :=
      hw ▸ NegativeHalf.wordVector_mem_latticePart D w
    refine or_iff_not_imp_left.2 fun hnz => ?_
    obtain ⟨u, hu, he, hsum, -⟩ := exists_latticeComponents i
      (fun μ hμ => (h μ hμ).toIsLatticeDegree) hx
    rw [Finset.sum_range_succ'] at hsum
    simp only [NegativeHalf.dividedPower, pow_zero, qFactorial_zero, inv_one, one_smul,
      one_mul] at hsum
    have hu0 : u 0 ∈ NegativeHalf.latticePart D ν := by simpa using hu 0
    rcases Nat.eq_zero_or_pos (ν i) with h0 | hpos
    · refine ⟨0, ν, u 0, by simp, hu0, he 0, ?_⟩
      rw [h0, Finset.sum_range_zero, zero_add] at hsum
      simp [NegativeHalf.dividedPower, qFactorial_zero, hsum]
    obtain ⟨ν', hν'⟩ : ∃ ν', Finsupp.single i 1 + ν' = ν :=
      ⟨ν - Finsupp.single i 1, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hpos)⟩
    have hle : ν' ≤ ν := hν' ▸ le_add_self
    change _ = (∑ m ∈ Finset.range (ν i), NegativeHalf.dividedPower i (m + 1) * u (m + 1)) + _
      at hsum
    have hEx : NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) =
        ∑ m ∈ Finset.range (ν i), NegativeHalf.dividedPower i m * u (m + 1) := by
      conv_lhs => rw [hsum, map_add, map_sum, NegativeHalf.kashiwaraE_eq_zero (he 0), add_zero]
      exact Finset.sum_congr rfl fun m _ => NegativeHalf.kashiwaraE_dividedPower_mul (he _) m
    have hFE : NegativeHalf.kashiwaraF D i
        (NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w)) =
        NegativeHalf.wordVector D w - u 0 := by
      conv_rhs => rw [hsum, add_sub_cancel_right]
      rw [hEx, map_sum]
      exact Finset.sum_congr rfl fun m _ => NegativeHalf.kashiwaraF_dividedPower_mul (he _) m
    rcases hν.kashiwaraE_mem i ν' hν' w hw with hE | ⟨v, hv, hE⟩
    · refine ⟨0, ν, u 0, by simp, hu0, he 0, ?_⟩
      have := NegativeHalf.kashiwaraF_mem_qMul D i hE
      rw [hν', hFE] at this
      simpa [NegativeHalf.dividedPower, qFactorial_zero] using this
    have hEF := NegativeHalf.kashiwaraF_mem_qMul D i hE
    rw [hν', map_sub, hFE] at hEF
    obtain hvz | hvz := em (NegativeHalf.wordVector D v ∈ qMul (NegativeHalf.latticePart D ν'))
    · refine ⟨0, ν, u 0, by simp, hu0, he 0, ?_⟩
      have h2 := NegativeHalf.kashiwaraF_mem_qMul D i hvz
      rw [hν'] at h2
      simpa [NegativeHalf.dividedPower, qFactorial_zero] using add_mem hEF h2
    have hnz' := hvz
    obtain ⟨a, μ, z, hμ, hz, hez, hvd⟩ :=
      (ih (ν' i) (by rw [← hN, ← hν']; simp) (ν := ν') rfl
      (fun μ hμ => h μ (hμ.trans hle)) v hv).resolve_left hvz
    have hvd' := NegativeHalf.kashiwaraF_mem_qMul D i hvd
    rw [hν', map_sub, NegativeHalf.kashiwaraF_dividedPower_mul hez a] at hvd'
    have hsplit : NegativeHalf.wordVector D w -
        (u 0 + NegativeHalf.dividedPower i (a + 1) * z) ∈
          qMul (NegativeHalf.latticePart D ν) := by
      have := add_mem hEF hvd'
      rwa [show _ - _ + _ = NegativeHalf.wordVector D w -
        (u 0 + NegativeHalf.dividedPower i (a + 1) * z) by abel] at this
    refine ⟨a + 1, μ, z, ?_, hz, hez, ?_⟩
    · rw [← hν', ← hμ, add_comm a 1, Finsupp.single_add, add_assoc]
    suffices h0 : u 0 ∈ qMul (NegativeHalf.latticePart D ν) by
      have := add_mem hsplit h0
      rwa [show _ - _ + _ = NegativeHalf.wordVector D w -
        NegativeHalf.dividedPower i (a + 1) * z by abel] at this
    set x := NegativeHalf.wordVector D w
    set y := NegativeHalf.dividedPower i (a + 1) * z with hy
    have hyν : y ∈ NegativeHalf.latticePart D ν := by
      rw [← hν', ← hμ, ← add_assoc, ← Finsupp.single_add, add_comm 1]
      exact dividedPower_mul_mem hez hz (a + 1)
    have hL := hν.orthonormal
    have hxx : IsSmall (NegativeHalf.form D x x - 1) :=
      hL.isSmall_norm_sub_one (a := ⟨w, hw⟩) hnz
    have hvv : IsSmall (NegativeHalf.form D (NegativeHalf.wordVector D v)
        (NegativeHalf.wordVector D v) - 1) := by
      exact (h ν' hle).orthonormal.isSmall_norm_sub_one (a := ⟨v, hv⟩) hnz'
    have hzz : IsSmall (NegativeHalf.form D z z - 1) := by
      have hL' := (h ν' hle).orthonormal
      have hz' : NegativeHalf.dividedPower i a * z ∈ NegativeHalf.latticePart D ν' :=
        hμ ▸ dividedPower_mul_mem hez hz a
      have hv' := hv ▸ NegativeHalf.wordVector_mem_latticePart D v
      have h1 := hL'.isSmall_sub_of_congr hv' hz' hvd
      have hc := NegativeHalf.isSmall_dividedNorm_sub_one (D := D) i a
      have hzz : NegativeHalf.form D z z ∈ regularAtZero :=
        (h μ ((le_add_self.trans hμ.le).trans hle)).orthonormal.bilin_mem hz hz
      rw [NegativeHalf.form_dividedPower_mul_dividedPower_mul hez hez, if_pos rfl] at h1
      have h3 := (hvv.sub h1).sub (hc.mul_right hzz)
      convert h3 using 1
      ring
    have h1 := hL.isSmall_sub_of_congr hx (add_mem hu0 hyν) hsplit
    have hexp : NegativeHalf.form D (u 0 + y) (u 0 + y) = NegativeHalf.form D (u 0) (u 0) +
        NegativeHalf.dividedNorm D i (a + 1) * NegativeHalf.form D z z := by
      have e : u 0 = NegativeHalf.dividedPower i 0 * u 0 := by
        simp [NegativeHalf.dividedPower, qFactorial_zero]
      have h00 := NegativeHalf.form_dividedPower_mul_dividedPower_mul (he 0) (he 0) 0 0
      have h01 := NegativeHalf.form_dividedPower_mul_dividedPower_mul (he 0) hez 0 (a + 1)
      have h10 := NegativeHalf.form_dividedPower_mul_dividedPower_mul hez (he 0) (a + 1) 0
      have h11 := NegativeHalf.form_dividedPower_mul_dividedPower_mul hez hez (a + 1) (a + 1)
      rw [← e] at h01 h10
      simp only [map_add, LinearMap.add_apply, hy, h01, h10, h11, if_true,
        if_neg a.succ_ne_zero, if_neg a.succ_ne_zero.symm, add_zero, zero_add]
    refine hL.mem_qMul_of_isSmall (hν.mem_span (NegativeHalf.latticePart_le ν hu0)) ?_
    rw [hexp] at h1
    have hc := isSmall_mul_sub_one (NegativeHalf.isSmall_dividedNorm_sub_one (D := D) i (a + 1)) hzz
    have h3 := (hxx.sub h1).sub hc
    convert h3 using 1
    ring

/-! ### The same in `V(λ)` -/

variable {n : I → ℕ}

/-- `f̃ i` moves a string one step, also where the string has ended. -/
lemma kashiwaraF_dividedF_smul_of_killed {i : I} {μ : I →₀ ℕ} {u : HighestWeightModule D n}
    (hu : u ∈ degreeSpace D n μ) (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) (m : ℕ) :
    (highestWeightModule_isIntegrable D n).kashiwaraF i
        ((dividedF i m : QuantumGroup D.rootLattice qVar) • u) =
      (dividedF i (m + 1) : QuantumGroup D.rootLattice qVar) • u := by
  have hw := degreeSpace_le_weightLine D n i μ hu
  rcases le_or_gt (m : ℤ) (degreeWeight D n μ i) with h | h
  · exact IsIntegrable.kashiwaraF_dividedF_smul _ (degreeSpace_le_weightSpace D n μ hu) he h
  · rw [dividedF_smul_eq_zero hw he h, dividedF_smul_eq_zero hw he (by push_cast; omega),
      map_zero]

/-- A string member over a lattice vector is a lattice vector. -/
lemma dividedF_smul_mem_latticePart {i : I} {μ : I →₀ ℕ} {u : HighestWeightModule D n}
    (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) (hu : u ∈ latticePart D n μ) (m : ℕ) :
    (dividedF i m : QuantumGroup D.rootLattice qVar) • u ∈
      latticePart D n (Finsupp.single i m + μ) := by
  induction m with
  | zero => simpa [dividedF_zero_smul] using hu
  | succ m ih =>
    rw [← kashiwaraF_dividedF_smul_of_killed (latticePart_le D n μ hu) he m,
      show Finsupp.single i (m + 1) + μ = Finsupp.single i 1 + (Finsupp.single i m + μ) by
        rw [← add_assoc, ← Finsupp.single_add, add_comm 1]]
    exact kashiwaraF_mem_latticePart D n i ih

/-- The tops of the strings of a lattice vector are lattice vectors, of a multiple of `q`
multiples of `q`. -/
lemma IsString.mem_latticePart {ν : I →₀ ℕ} {i : I} (h : ∀ μ ≤ ν, IsLatticeDegree D μ)
    {x : HighestWeightModule D n} {c : ℕ → HighestWeightModule D n} (hc : IsString i ν x c)
    (hx : x ∈ latticePart D n ν) :
    (∀ m, c m ∈ latticePart D n (ν - Finsupp.single i m)) ∧
      (x ∈ qMul (latticePart D n ν) →
        ∀ m, c m ∈ qMul (latticePart D n (ν - Finsupp.single i m))) := by
  obtain ⟨N, hN, hnorm⟩ := hc.exists_norm_eq
  have hν := (h ν le_rfl).orthonormal_module n
  have key : ∀ r : RatFunc ℚ, r * r * polarisation D n x x ∈ regularAtZero →
      ∀ m, r • c m ∈ latticePart D n (ν - Finsupp.single i m) := by
    intro r hr m
    rcases Nat.lt_or_ge (ν i) m with hm | hm
    · simp [hc.eq_zero m hm]
    refine mem_of_sum (N := fun _ => HighestWeightModule D n) (B := fun _ => polarisation D n)
      (s := Finset.range (ν i + 1)) (v := fun m => r • c m) (c := N)
      (fun m _ => (h (ν - Finsupp.single i m) tsub_le_self).orthonormal_module n)
      (fun m _ => hN m)
      (fun m _ => Submodule.smul_mem _ _
        ((h (ν - Finsupp.single i m) tsub_le_self).mem_span_module (hc.mem m))) ?_ m
      (Finset.mem_range.2 (by omega))
    rw [hnorm, Finset.mul_sum] at hr
    convert hr using 2 with b
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun m => by simpa using key 1 (by simpa using hν.bilin_mem hx hx) m,
    fun hq m => key _ ?_ m⟩
  have := hν.bilin_mem (v := (RatFunc.X : RatFunc ℚ)⁻¹ • x) hq
    (w := (RatFunc.X : RatFunc ℚ)⁻¹ • x) hq
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  rwa [mul_assoc]

/-- The string components of a lattice vector are lattice vectors. -/
lemma exists_latticeComponents_module {ν : I →₀ ℕ} (i : I) (h : ∀ μ ≤ ν, IsLatticeDegree D μ)
    {x : HighestWeightModule D n} (hx : x ∈ latticePart D n ν) :
    ∃ u : ℕ → HighestWeightModule D n,
      (∀ m, u m ∈ latticePart D n (ν - Finsupp.single i m)) ∧
      (∀ m, (E i : QuantumGroup D.rootLattice qVar) • u m = 0) ∧
      (∀ m, u m ≠ 0 → (m : ℤ) ≤ degreeWeight D n (ν - Finsupp.single i m) i) ∧
      x = ∑ m ∈ Finset.range (ν i + 1),
        (dividedF i m : QuantumGroup D.rootLattice qVar) • u m ∧
      (x ∈ qMul (latticePart D n ν) →
        ∀ m, u m ∈ qMul (latticePart D n (ν - Finsupp.single i m))) := by
  obtain ⟨c, hc⟩ := exists_isString i (latticePart_le D n ν hx)
  exact ⟨c, (hc.mem_latticePart h hx).1, hc.killed, hc.le_weight, hc.sum_eq,
    (hc.mem_latticePart h hx).2⟩

/-- Modulo `q` a word vector of `V(λ)` is the member of one string. -/
lemma exists_normalForm_module (i : I) {ν : I →₀ ℕ} (h : ∀ μ ≤ ν, IsCrystalDegree D μ)
    (w : List I) (hw : NegativeHalf.wordWeight w = ν) :
    wordVector D n w ∈ qMul (latticePart D n ν) ∨
      ∃ (a k : ℕ) (μ : I →₀ ℕ) (u : HighestWeightModule D n), Finsupp.single i a + μ = ν ∧
        degreeWeight D n μ i = k ∧ a ≤ k ∧
        u ∈ latticePart D n μ ∧ (E i : QuantumGroup D.rootLattice qVar) • u = 0 ∧
        wordVector D n w - (dividedF i a : QuantumGroup D.rootLattice qVar) • u ∈
          qMul (latticePart D n ν) := by
  induction hN : ν i using Nat.strong_induction_on generalizing ν w with
  | _ N ih =>
  have hν := (h ν le_rfl).orthonormal_module n
  have hx : wordVector D n w ∈ latticePart D n ν := hw ▸ wordVector_mem_latticePart D n w
  refine or_iff_not_imp_left.2 fun hnz => ?_
  obtain ⟨c, hc⟩ := exists_isString i (latticePart_le D n ν hx)
  have hc0 : c 0 ∈ latticePart D n ν := by
    simpa using (hc.mem_latticePart (fun μ hμ => (h μ hμ).toIsLatticeDegree) hx).1 0
  have fin0 : wordVector D n w - c 0 ∈ qMul (latticePart D n ν) →
      ∃ (a k : ℕ) (μ : I →₀ ℕ) (u : HighestWeightModule D n), Finsupp.single i a + μ = ν ∧
        degreeWeight D n μ i = k ∧ a ≤ k ∧
        u ∈ latticePart D n μ ∧ (E i : QuantumGroup D.rootLattice qVar) • u = 0 ∧
        wordVector D n w - (dividedF i a : QuantumGroup D.rootLattice qVar) • u ∈
          qMul (latticePart D n ν) := fun hsub => by
    have hne : c 0 ≠ 0 := fun e => hnz (by simpa [e] using hsub)
    have hk : (0 : ℤ) ≤ degreeWeight D n ν i := by simpa using hc.le_weight 0 hne
    refine ⟨0, (degreeWeight D n ν i).toNat, ν, c 0, by simp, by omega, Nat.zero_le _, hc0,
      hc.killed 0, by rwa [dividedF_zero_smul]⟩
  rcases Nat.eq_zero_or_pos (ν i) with h0 | hpos
  · have e := hc.sum_eq
    rw [h0, zero_add, Finset.sum_range_one, dividedF_zero_smul] at e
    exact fin0 (by simp [e])
  obtain ⟨ν', rfl⟩ : ∃ ν', Finsupp.single i 1 + ν' = ν :=
    ⟨ν - Finsupp.single i 1, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hpos)⟩
  have hνi : (Finsupp.single i 1 + ν' : I →₀ ℕ) i = ν' i + 1 := by simp [add_comm]
  have hle : ν' ≤ Finsupp.single i 1 + ν' := le_add_self
  have hFE : (highestWeightModule_isIntegrable D n).kashiwaraF i
      ((highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n w)) =
      wordVector D n w - c 0 := by
    conv_rhs => rw [hc.sum_eq, hνi, Finset.sum_range_succ', dividedF_zero_smul,
      add_sub_cancel_right]
    rw [hc.kashiwaraE.sum_eq, map_sum]
    exact Finset.sum_congr rfl fun m _ => hc.kashiwaraE.kashiwaraF_dividedF_smul m
  rcases (h _ le_rfl).kashiwaraE_mem_module n i ν' rfl w hw with hE | ⟨v, hv, hE⟩
  · have := kashiwaraF_mem_qMul D n i hE
    rw [hFE] at this
    exact fin0 this
  have hEF := kashiwaraF_mem_qMul D n i hE
  rw [map_sub, hFE] at hEF
  by_cases hvz : wordVector D n v ∈ qMul (latticePart D n ν')
  · exact fin0 (by simpa using add_mem hEF (kashiwaraF_mem_qMul D n i hvz))
  obtain ⟨a, k, μ, z, hμ, hk, hak, hz, hez, hvd⟩ := (ih (ν' i) (by omega) (ν := ν')
    (fun μ hμ => h μ (hμ.trans hle)) v hv rfl).resolve_left hvz
  have hzd := latticePart_le D n μ hz
  have hvd' := kashiwaraF_mem_qMul D n i hvd
  rw [map_sub, kashiwaraF_dividedF_smul_of_killed hzd hez a] at hvd'
  set x := wordVector D n w
  set y := (dividedF i (a + 1) : QuantumGroup D.rootLattice qVar) • z with hy
  have hsplit : x - (c 0 + y) ∈ qMul (latticePart D n (Finsupp.single i 1 + ν')) := by
    have := add_mem hEF hvd'
    rwa [show _ - _ + _ = x - (c 0 + y) by abel] at this
  rcases hak.lt_or_eq with hlt | rfl
  swap
  · refine fin0 ?_
    rwa [hy, dividedF_smul_eq_zero (hk ▸ degreeSpace_le_weightLine D n i μ hzd) hez
      (by push_cast; omega), add_zero] at hsplit
  refine ⟨a + 1, k, μ, z, ?_, hk, hlt, hz, hez, ?_⟩
  · rw [← hμ, add_comm a 1, Finsupp.single_add, add_assoc]
  suffices h0 : c 0 ∈ qMul (latticePart D n (Finsupp.single i 1 + ν')) by
    have := add_mem hsplit h0
    rwa [show _ - _ + _ = x - y by abel] at this
  have hyν : y ∈ latticePart D n (Finsupp.single i 1 + ν') := by
    rw [← hμ, ← add_assoc, ← Finsupp.single_add, add_comm 1]
    exact dividedF_smul_mem_latticePart hez hz (a + 1)
  have hxx : IsSmall (polarisation D n x x - 1) :=
    hν.isSmall_norm_sub_one (a := ⟨w, hw⟩) hnz
  have hvv : IsSmall (polarisation D n (wordVector D n v) (wordVector D n v) - 1) :=
    ((h ν' hle).orthonormal_module n).isSmall_norm_sub_one (a := ⟨v, hv⟩) hvz
  have hzl := hk ▸ degreeSpace_le_weightLine D n i μ hzd
  have hzz : IsSmall (polarisation D n z z - 1) := by
    have h1 := ((h ν' hle).orthonormal_module n).isSmall_sub_of_congr
      (hv ▸ wordVector_mem_latticePart D n v) (hμ ▸ dividedF_smul_mem_latticePart hez hz a) hvd
    have hzz : polarisation D n z z ∈ regularAtZero :=
      ((h μ ((le_add_self.trans hμ.le).trans hle)).orthonormal_module n).bilin_mem hz hz
    rw [polarisation_dividedF_smul_dividedF_smul hez hzl hez, if_pos rfl] at h1
    have h3 := (hvv.sub h1).sub
      ((isSmall_stringNorm_sub_one (D := D) i (Int.ofNat_le.2 hak)).mul_right hzz)
    convert h3 using 1
    ring
  have h1 := hν.isSmall_sub_of_congr hx (add_mem hc0 hyν) hsplit
  have hexp : polarisation D n (c 0 + y) (c 0 + y) = polarisation D n (c 0) (c 0) +
      stringNorm D i k (a + 1) * polarisation D n z z := by
    have h01 := polarisation_dividedF_smul_dividedF_smul (hc.killed 0) hzl hez 0 (a + 1)
    have h11 := polarisation_dividedF_smul_dividedF_smul hez hzl hez (a + 1) (a + 1)
    rw [dividedF_zero_smul, if_neg a.succ_ne_zero.symm] at h01
    rw [if_pos rfl] at h11
    simp only [map_add, LinearMap.add_apply, hy, h11, polarisation_comm
      ((dividedF i (a + 1) : QuantumGroup D.rootLattice qVar) • z) (c 0), h01, add_zero,
      zero_add]
  refine hν.mem_qMul_of_isSmall ((h _ le_rfl).mem_span_module (latticePart_le D n _ hc0)) ?_
  rw [hexp] at h1
  have h3 := (hxx.sub h1).sub (isSmall_mul_sub_one
    (isSmall_stringNorm_sub_one (D := D) i (k := k) (a := a + 1) (by omega)) hzz)
  convert h3 using 1
  ring

end Canon.QuantumGroup

end
