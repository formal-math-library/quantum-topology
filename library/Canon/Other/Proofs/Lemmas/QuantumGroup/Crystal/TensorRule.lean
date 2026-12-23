import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.BosonRule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.StringLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.TensorLattice

/-!
# The tensor rule on the lattices of `V(λ) ⊗ f`

Where the word vectors of `f` and of `V(λ)` are orthonormal or zero modulo `q`, the Kashiwara
operators of `V(λ) ⊗ f` preserve the lattices of tensors of word vectors, and modulo `q` they
carry a tensor of word vectors to one such tensor or to zero.

## Main statements

* `Canon.QuantumGroup.kashiwaraF_mem_tensorLattice`,
  `Canon.QuantumGroup.kashiwaraE_mem_tensorLattice`
* `Canon.QuantumGroup.kashiwaraF_wordTensor_congr`,
  `Canon.QuantumGroup.kashiwaraE_wordTensor_congr`
-/

noncomputable section

open scoped TensorProduct
open Finsupp (single)

namespace Canon.QuantumGroup

open CrystalLattice BosonTensor
open NegativeHalf (wordWeight)

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ} {i : I} {μ μ' ν η : I →₀ ℕ}
  {u : HighestWeightModule D n} {z : NegativeHalf D} {a b k : ℕ}

/-! ### The lattices of `f` and `V(λ)` under `ẽ` -/

lemma kashiwaraE_mem_latticePart {x : NegativeHalf D}
    (h : ∀ μ ≤ single i 1 + ν, IsLatticeDegree D μ)
    (hx : x ∈ NegativeHalf.latticePart D (single i 1 + ν)) :
    NegativeHalf.kashiwaraE D i x ∈ NegativeHalf.latticePart D ν := by
  obtain ⟨c, hc, he, hs, -⟩ := exists_latticeComponents i h hx
  rw [hs, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rcases m with _ | m
  · rw [NegativeHalf.dividedPower_zero, one_mul, NegativeHalf.kashiwaraE_eq_zero (he 0)]
    exact zero_mem _
  · rw [NegativeHalf.kashiwaraE_dividedPower_mul (he _)]
    have := dividedPower_mul_mem (he (m + 1)) (hc (m + 1)) m
    rwa [NegativeHalf.single_add_tsub_single_succ, add_tsub_cancel_of_le
      (Finsupp.single_le_iff.2 (by simp at hm; omega))] at this

lemma kashiwaraE_mem_qMul {x : NegativeHalf D}
    (h : ∀ μ ≤ single i 1 + ν, IsLatticeDegree D μ)
    (hx : x ∈ qMul (NegativeHalf.latticePart D (single i 1 + ν))) :
    NegativeHalf.kashiwaraE D i x ∈ qMul (NegativeHalf.latticePart D ν) := by
  rw [mem_qMul, ← map_smul]
  exact kashiwaraE_mem_latticePart h hx

lemma kashiwaraE_mem_latticePart_module {x : HighestWeightModule D n}
    (h : ∀ μ ≤ single i 1 + ν, IsLatticeDegree D μ)
    (hx : x ∈ latticePart D n (single i 1 + ν)) :
    (highestWeightModule_isIntegrable D n).kashiwaraE i x ∈ latticePart D n ν := by
  obtain ⟨c, hc⟩ := exists_isString i (latticePart_le D n _ hx)
  have hm := (hc.mem_latticePart h hx).1
  rw [hc.kashiwaraE.sum_eq]
  refine Submodule.sum_mem _ fun m hmr => ?_
  have := dividedF_smul_mem_latticePart (hc.killed (m + 1)) (hm (m + 1)) m
  rwa [NegativeHalf.single_add_tsub_single_succ, add_tsub_cancel_of_le
    (Finsupp.single_le_iff.2 (by simp at hmr; omega))] at this

lemma kashiwaraE_mem_qMul_module {x : HighestWeightModule D n}
    (h : ∀ μ ≤ single i 1 + ν, IsLatticeDegree D μ)
    (hx : x ∈ qMul (latticePart D n (single i 1 + ν))) :
    (highestWeightModule_isIntegrable D n).kashiwaraE i x ∈ qMul (latticePart D n ν) := by
  rw [mem_qMul, ← map_smul]
  exact kashiwaraE_mem_latticePart_module h hx

/-! ### One string tensor -/

lemma pureString_mem (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hu : u ∈ latticePart D n μ)
    (hez : NegativeHalf.skewDerivation i z = 0) (hz : z ∈ NegativeHalf.latticePart D μ')
    (hη : single i (a + b) + μ + μ' = η) : pureString i u z a b ∈ tensorLattice D n η :=
  tmul_mem_tensorLattice (by rw [← hη, Finsupp.single_add]; abel)
    (dividedF_smul_mem_latticePart he hu a) (dividedPower_mul_mem hez hz b)

lemma levelSpan_pureString_le (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hu : u ∈ latticePart D n μ)
    (hez : NegativeHalf.skewDerivation i z = 0) (hz : z ∈ NegativeHalf.latticePart D μ') {N : ℕ}
    (hη : single i N + μ + μ' = η) :
    levelSpan (pureString i u z) N ≤ tensorLattice D n η := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨s, l⟩, hp, rfl⟩
  rw [SetLike.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact pureString_mem he hu hez hz (by simp only at hp; rw [hp, hη])

/-- The tensor rule for `f̃` modulo `q` in the lattice. -/
lemma kashiwaraF_pureString_congr (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hu : u ∈ latticePart D n μ)
    (hez : NegativeHalf.skewDerivation i z = 0) (hz : z ∈ NegativeHalf.latticePart D μ')
    (hk : degreeWeight D n μ i = k) (ha : a ≤ k)
    (hη : single i (a + b + 1) + μ + μ' = η) :
    BosonTensor.kashiwaraF D n i (pureString i u z a b) -
        (if a + b < k then pureString i u z (a + 1) b else pureString i u z a (b + 1)) ∈
      qMul (tensorLattice D n η) := by
  exact qMul_mono (levelSpan_pureString_le he hu hez hz hη)
    (kashiwaraF_pureString_degree (latticePart_le D n μ hu) he hk hez ha)

/-- The tensor rule for `ẽ` modulo `q` in the lattice. -/
lemma kashiwaraE_pureString_congr (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hu : u ∈ latticePart D n μ)
    (hez : NegativeHalf.skewDerivation i z = 0) (hz : z ∈ NegativeHalf.latticePart D μ')
    (hk : degreeWeight D n μ i = k) (ha : a ≤ k) {N : ℕ} (hN : a + b = N + 1)
    (hη : single i N + μ + μ' = η) :
    BosonTensor.kashiwaraE D n i (pureString i u z a b) -
        (if a = 0 ∧ b ≤ k then 0
          else if a + b ≤ k then pureString i u z (a - 1) b else pureString i u z a (b - 1)) ∈
      qMul (tensorLattice D n η) := by
  exact qMul_mono (levelSpan_pureString_le he hu hez hz hη)
    (kashiwaraE_pureString_degree (latticePart_le D n μ hu) he hk hez ha hN)

lemma kashiwaraF_pureString_mem (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hu : u ∈ latticePart D n μ)
    (hez : NegativeHalf.skewDerivation i z = 0) (hz : z ∈ NegativeHalf.latticePart D μ')
    (hk : degreeWeight D n μ i = k) (ha : a ≤ k)
    (hη : single i (a + b + 1) + μ + μ' = η) :
    BosonTensor.kashiwaraF D n i (pureString i u z a b) ∈ tensorLattice D n η := by
  rw [← sub_add_cancel (BosonTensor.kashiwaraF D n i _)
    (if a + b < k then pureString i u z (a + 1) b else pureString i u z a (b + 1))]
  refine add_mem (qMul_le _ (kashiwaraF_pureString_congr he hu hez hz hk ha hη)) ?_
  split_ifs
  · exact pureString_mem he hu hez hz (by rw [← hη, add_right_comm a 1 b])
  · exact pureString_mem he hu hez hz (by rw [← hη, add_assoc a b 1])

lemma kashiwaraE_pureString_mem (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0)
    (hu : u ∈ latticePart D n μ)
    (hez : NegativeHalf.skewDerivation i z = 0) (hz : z ∈ NegativeHalf.latticePart D μ')
    (hk : degreeWeight D n μ i = k) (ha : a ≤ k)
    (hη : single i (a + b) + μ + μ' = single i 1 + η) :
    BosonTensor.kashiwaraE D n i (pureString i u z a b) ∈ tensorLattice D n η := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [BosonTensor.kashiwaraE_eq_zero (by simp [pureString, mul_smul, he, hez,
      dividedF_zero_smul])]
    exact zero_mem _
  obtain ⟨N, hN⟩ : ∃ N, a + b = N + 1 := ⟨a + b - 1, by omega⟩
  have hη' : single i N + μ + μ' = η := by
    refine add_left_cancel (a := single i 1) ?_
    rw [← hη, hN, add_comm N 1, Finsupp.single_add]
    abel
  rw [← sub_add_cancel (BosonTensor.kashiwaraE D n i _) (if a = 0 ∧ b ≤ k then 0
    else if a + b ≤ k then pureString i u z (a - 1) b else pureString i u z a (b - 1))]
  refine add_mem (qMul_le _ (kashiwaraE_pureString_congr he hu hez hz hk ha hN hη')) ?_
  split_ifs
  · exact zero_mem _
  · exact pureString_mem he hu hez hz (by rw [show a - 1 + b = N by omega, hη'])
  · exact pureString_mem he hu hez hz (by rw [show a + (b - 1) = N by omega, hη'])

/-- A property of string tensors that is linear holds on the whole lattice. -/
lemma tensorLattice_string_induction (i : I) (h : ∀ μ ≤ ν, IsLatticeDegree D μ)
    {P : Submodule regularAtZero (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)}
    (string : ∀ (μ μ' : I →₀ ℕ) (u : HighestWeightModule D n) (z : NegativeHalf D) (a b k : ℕ),
      (E i : QuantumGroup D.rootLattice qVar) • u = 0 → u ∈ latticePart D n μ →
          NegativeHalf.skewDerivation i z = 0 →
      z ∈ NegativeHalf.latticePart D μ' → degreeWeight D n μ i = k → a ≤ k →
      single i (a + b) + μ + μ' = ν → pureString i u z a b ∈ P) :
    tensorLattice D n ν ≤ P := by
  classical
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, w, hvw, rfl⟩
  obtain ⟨u, hu, heu, hku, hsu, -⟩ := exists_latticeComponents_module (n := n) i
    (fun μ hμ => h μ (hμ.trans (hvw ▸ le_self_add))) (wordVector_mem_latticePart D n v)
  obtain ⟨z, hz, hez, hsz, -⟩ := exists_latticeComponents i
    (fun μ hμ => h μ (hμ.trans (hvw ▸ le_add_self)))
    (NegativeHalf.wordVector_mem_latticePart D w)
  rw [SetLike.mem_coe, hsu, hsz, TensorProduct.sum_tmul]
  refine Submodule.sum_mem _ fun a hA => ?_
  rw [TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun b hB => ?_
  rcases eq_or_ne (u a) 0 with h0 | h0
  · simp [h0]
  rw [Finset.mem_range] at hA hB
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg a).trans (hku a h0))
  refine string _ _ (u a) (z b) a b k (heu a) (hu a) (hez b) (hz b) hk
    (by exact_mod_cast (hku a h0).trans hk.le) ?_
  rw [← hvw]
  ext l
  rcases eq_or_ne l i with rfl | hl
  · simp; omega
  · simp [hl]

/-! ### The lattices of `V(λ) ⊗ f` under `f̃` and `ẽ` -/

/-- `f̃` of the boson tensor product preserves the tensor lattices. -/
lemma kashiwaraF_mem_tensorLattice (hη : single i 1 + ν = η)
    (h : ∀ μ ≤ ν, IsLatticeDegree D μ)
        {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)} (ht : t ∈ tensorLattice D n ν) :
    BosonTensor.kashiwaraF D n i t ∈ tensorLattice D n η := by
  refine tensorLattice_string_induction i h (P := (tensorLattice D n η).comap
    ((BosonTensor.kashiwaraF D n i).restrictScalars regularAtZero))
    (fun μ μ' u z a b k he hu hez hz hk ha hν => kashiwaraF_pureString_mem he hu hez hz hk ha ?_) ht
  rw [← hη, ← hν, Finsupp.single_add]
  abel

lemma kashiwaraF_mem_qMul_tensorLattice (hη : single i 1 + ν = η)
    (h : ∀ μ ≤ ν, IsLatticeDegree D μ)
        {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)}
          (ht : t ∈ qMul (tensorLattice D n ν)) :
    BosonTensor.kashiwaraF D n i t ∈ qMul (tensorLattice D n η) := by
  rw [mem_qMul, ← map_smul]
  exact kashiwaraF_mem_tensorLattice hη h ht

/-- `ẽ` of the boson tensor product preserves the tensor lattices. -/
lemma kashiwaraE_mem_tensorLattice (hη : single i 1 + ν = η)
    (h : ∀ μ ≤ η, IsLatticeDegree D μ)
        {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)} (ht : t ∈ tensorLattice D n η) :
    BosonTensor.kashiwaraE D n i t ∈ tensorLattice D n ν :=
  tensorLattice_string_induction i h (P := (tensorLattice D n ν).comap
    ((BosonTensor.kashiwaraE D n i).restrictScalars regularAtZero))
    (fun _ _ _ _ _ _ _ he hu hez hz hk ha hν =>
      kashiwaraE_pureString_mem he hu hez hz hk ha (hν.trans hη.symm)) ht

lemma kashiwaraE_mem_qMul_tensorLattice (hη : single i 1 + ν = η)
    (h : ∀ μ ≤ η, IsLatticeDegree D μ)
        {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)}
          (ht : t ∈ qMul (tensorLattice D n η)) :
    BosonTensor.kashiwaraE D n i t ∈ qMul (tensorLattice D n ν) := by
  rw [mem_qMul, ← map_smul]
  exact kashiwaraE_mem_tensorLattice hη h ht

/-! ### Tensors of word vectors -/

/-- Modulo `q` the tensor of two word vectors is a string tensor, or it vanishes. -/
lemma exists_wordTensor_normalForm (i : I) (v w : List I)
    (hv : ∀ μ ≤ wordWeight v, IsCrystalDegree D μ) (hw : ∀ μ ≤ wordWeight w, IsCrystalDegree D μ) :
    wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w ∈
        qMul (tensorLattice D n (wordWeight v + wordWeight w)) ∨
      ∃ (a b k : ℕ) (μ μ' : I →₀ ℕ) (u : HighestWeightModule D n) (z : NegativeHalf D),
        (E i : QuantumGroup D.rootLattice qVar) • u = 0 ∧ u ∈ latticePart D n μ ∧
          NegativeHalf.skewDerivation i z = 0 ∧
        z ∈ NegativeHalf.latticePart D μ' ∧ degreeWeight D n μ i = k ∧ a ≤ k ∧
        single i a + μ = wordWeight v ∧ single i b + μ' = wordWeight w ∧
        wordVector D n v - (dividedF i a : QuantumGroup D.rootLattice qVar) • u ∈ qMul
          (latticePart D n (wordWeight v)) ∧
        NegativeHalf.wordVector D w - NegativeHalf.dividedPower i b * z ∈
          qMul (NegativeHalf.latticePart D (wordWeight w)) ∧
        wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w - pureString i u z a b ∈
          qMul (tensorLattice D n (wordWeight v + wordWeight w)) := by
  rcases exists_normalForm_module (n := n) i hv v rfl with
    hv0 | ⟨a, k, μ, u, hμ, hk, ha, hu, he, hvd⟩
  · exact .inl (tmul_mem_qMul_tensorLattice_left rfl hv0
      (NegativeHalf.wordVector_mem_latticePart D w))
  rcases exists_normalForm i hw w rfl with hw0 | ⟨b, μ', z, hμ', hz, hez, hwd⟩
  · exact .inl (tmul_mem_qMul_tensorLattice_right rfl (wordVector_mem_latticePart D n v) hw0)
  refine .inr ⟨a, b, k, μ, μ', u, z, he, hu, hez, hz, hk, ha, hμ, hμ', hvd, hwd, ?_⟩
  exact tmul_sub_tmul_mem_qMul rfl hvd (hμ ▸ dividedF_smul_mem_latticePart he hu a) hwd
    (NegativeHalf.wordVector_mem_latticePart D w)

/-- Modulo `q`, `f̃` carries a tensor of word vectors to one of the two it can reach, or to
zero. -/
lemma kashiwaraF_wordTensor_congr (i : I) (v w : List I)
    (h : ∀ μ ≤ wordWeight v + wordWeight w, IsCrystalDegree D μ)
    (hη : single i 1 + (wordWeight v + wordWeight w) = η) :
    BosonTensor.kashiwaraF D n i (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w) ∈
        qMul (tensorLattice D n η) ∨
      BosonTensor.kashiwaraF D n i (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w) -
          wordVector D n (i :: v) ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w ∈
        qMul (tensorLattice D n η) ∨
      BosonTensor.kashiwaraF D n i (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w) -
          wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D (i :: w) ∈
        qMul (tensorLattice D n η) := by
  have hl : ∀ μ ≤ wordWeight v + wordWeight w, IsLatticeDegree D μ :=
    fun μ hμ => (h μ hμ).toIsLatticeDegree
  rcases exists_wordTensor_normalForm (n := n) i v w (fun μ hμ => h μ (hμ.trans le_self_add))
      (fun μ hμ => h μ (hμ.trans le_add_self)) with
    h0 | ⟨a, b, k, μ, μ', u, z, he, hu, hez, hz, hk, ha, hμ, hμ', hvd, hwd, hvw⟩
  · exact .inl (kashiwaraF_mem_qMul_tensorLattice hη hl h0)
  have h1 := kashiwaraF_mem_qMul_tensorLattice hη hl hvw
  rw [map_sub] at h1
  have h2 := kashiwaraF_pureString_congr he hu hez hz hk ha (b := b) (η := η) (by
    rw [← hη, ← hμ, ← hμ', Finsupp.single_add, Finsupp.single_add]; abel)
  have h12 := add_mem h1 h2
  rw [sub_add_sub_cancel] at h12
  split_ifs at h12 with hab
  · refine .inr (.inl ?_)
    have h3 := kashiwaraF_mem_qMul D n i hvd
    rw [map_sub, kashiwaraF_dividedF_smul_of_killed (latticePart_le D n μ hu) he] at h3
    have h4 := tmul_sub_tmul_mem_qMul (η := η) (ν := single i 1 + wordWeight v)
      (by rw [← hη, add_assoc]) h3
      (by rw [← hμ, ← add_assoc, ← Finsupp.single_add, add_comm 1]
          exact dividedF_smul_mem_latticePart he hu (a + 1))
      hwd (NegativeHalf.wordVector_mem_latticePart D w)
    have h5 := sub_mem h12 h4
    rwa [pureString, sub_sub_sub_cancel_right] at h5
  · refine .inr (.inr ?_)
    have h3 := NegativeHalf.kashiwaraF_mem_qMul D i hwd
    rw [map_sub, NegativeHalf.kashiwaraF_dividedPower_mul hez] at h3
    have h4 := tmul_sub_tmul_mem_qMul (η := η) (ν' := single i 1 + wordWeight w)
      (by rw [← hη, add_left_comm]) hvd (hμ ▸ dividedF_smul_mem_latticePart he hu a) h3
      (NegativeHalf.kashiwaraF_mem_latticePart D i (NegativeHalf.wordVector_mem_latticePart D w))
    have h5 := sub_mem h12 h4
    rwa [pureString, sub_sub_sub_cancel_right] at h5

/-- Modulo `q`, `ẽ` carries a tensor of word vectors to such a tensor or to zero. -/
lemma kashiwaraE_wordTensor_congr (i : I) (v w : List I)
    (hv : ∀ μ ≤ wordWeight v, IsCrystalDegree D μ) (hw : ∀ μ ≤ wordWeight w, IsCrystalDegree D μ)
    (h : ∀ μ ≤ wordWeight v + wordWeight w, IsLatticeDegree D μ)
    (hν : single i 1 + ν = wordWeight v + wordWeight w) :
    BosonTensor.kashiwaraE D n i (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w) ∈
        qMul (tensorLattice D n ν) ∨
      ∃ v' w', wordWeight v' + wordWeight w' = ν ∧
        BosonTensor.kashiwaraE D n i (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w) -
            wordVector D n v' ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w' ∈
          qMul (tensorLattice D n ν) := by
  rcases exists_wordTensor_normalForm (n := n) i v w hv hw with
    h0 | ⟨a, b, k, μ, μ', u, z, he, hu, hez, hz, hk, ha, hμ, hμ', hvd, hwd, hvw⟩
  · exact .inl (kashiwaraE_mem_qMul_tensorLattice hν h h0)
  have h1 := kashiwaraE_mem_qMul_tensorLattice hν h hvw
  rw [map_sub] at h1
  have hall : single i (a + b) + μ + μ' = single i 1 + ν := by
    rw [hν, ← hμ, ← hμ', Finsupp.single_add]; abel
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    refine .inl ?_
    rwa [BosonTensor.kashiwaraE_eq_zero (z := pureString i u z 0 0) (by
      simp [pureString, mul_smul, he, hez, dividedF_zero_smul]), sub_zero] at h1
  obtain ⟨N, hN⟩ : ∃ N, a + b = N + 1 := ⟨a + b - 1, by omega⟩
  have h2 := kashiwaraE_pureString_congr he hu hez hz hk ha hN (η := ν) (by
    refine add_left_cancel (a := single i 1) ?_
    rw [← hall, hN, add_comm N 1, Finsupp.single_add]
    abel)
  have h12 := add_mem h1 h2
  rw [sub_add_sub_cancel] at h12
  split_ifs at h12 with hA hab
  · exact .inl (by simpa using h12)
  · obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have hv' : single i 1 + (single i a + μ) = wordWeight v := by
      rw [← hμ, add_comm a 1, Finsupp.single_add, add_assoc]
    have h3 := kashiwaraE_mem_qMul_module (i := i) (ν := single i a + μ)
      (fun ρ hρ => (hv ρ (hv' ▸ hρ)).toIsLatticeDegree) (by rwa [hv'])
    rw [map_sub, IsIntegrable.kashiwaraE_dividedF_smul _
      (degreeSpace_le_weightSpace D n μ (latticePart_le D n μ hu)) he
      (by exact_mod_cast hk ▸ Int.ofNat_le.2 ha)] at h3
    have hmem : (dividedF i a : QuantumGroup D.rootLattice qVar) • u ∈ latticePart D n
        (single i a + μ) :=
      dividedF_smul_mem_latticePart he hu a
    have hd : single i a + μ + wordWeight w = ν := by
      refine add_left_cancel (a := single i 1) ?_
      rw [hν, ← hv']
      abel
    have h4 : BosonTensor.kashiwaraE D n i
        (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w) -
        (highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n v) ⊗ₜ[RatFunc ℚ]
          NegativeHalf.wordVector D w ∈ qMul (tensorLattice D n ν) := by
      have h5 := sub_mem h12 (tmul_sub_tmul_mem_qMul hd h3 hmem hwd
        (NegativeHalf.wordVector_mem_latticePart D w))
      rwa [pureString, Nat.add_sub_cancel, sub_sub_sub_cancel_right] at h5
    rcases (hv _ le_rfl).kashiwaraE_mem_module n i _ hv' v rfl with hE | ⟨v', hw', hE⟩
    · refine .inl ?_
      rw [← sub_add_cancel (BosonTensor.kashiwaraE D n i _)
        ((highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n v) ⊗ₜ[RatFunc ℚ]
          NegativeHalf.wordVector D w)]
      exact add_mem h4 (tmul_mem_qMul_tensorLattice_left hd hE
        (NegativeHalf.wordVector_mem_latticePart D w))
    · refine .inr ⟨v', w, by rw [hw', hd], ?_⟩
      rw [← sub_add_sub_cancel (BosonTensor.kashiwaraE D n i _)
        ((highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n v) ⊗ₜ[RatFunc ℚ]
          NegativeHalf.wordVector D w)]
      refine add_mem h4 ?_
      rw [← TensorProduct.sub_tmul]
      exact tmul_mem_qMul_tensorLattice_left hd hE (NegativeHalf.wordVector_mem_latticePart D w)
  · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hw' : single i 1 + (single i b + μ') = wordWeight w := by
      rw [← hμ', add_comm b 1, Finsupp.single_add, add_assoc]
    have h3 := kashiwaraE_mem_qMul (i := i) (ν := single i b + μ')
      (fun ρ hρ => (hw ρ (hw' ▸ hρ)).toIsLatticeDegree) (by rwa [hw'])
    rw [map_sub, NegativeHalf.kashiwaraE_dividedPower_mul hez] at h3
    have hd : wordWeight v + (single i b + μ') = ν := by
      refine add_left_cancel (a := single i 1) ?_
      rw [hν, ← hw']
      abel
    have hEmem : NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) ∈
        NegativeHalf.latticePart D (single i b + μ') :=
      kashiwaraE_mem_latticePart (fun ρ hρ => (hw ρ (hw' ▸ hρ)).toIsLatticeDegree)
        (hw' ▸ NegativeHalf.wordVector_mem_latticePart D w)
    have h4 : BosonTensor.kashiwaraE D n i
        (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w) -
        wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) ∈
          qMul (tensorLattice D n ν) := by
      have h5 := sub_mem h12 (tmul_sub_tmul_mem_qMul hd hvd
        (hμ ▸ dividedF_smul_mem_latticePart he hu a) h3 hEmem)
      rwa [pureString, Nat.add_sub_cancel, sub_sub_sub_cancel_right] at h5
    rcases (hw _ le_rfl).kashiwaraE_mem i _ hw' w rfl with hE | ⟨w', hww, hE⟩
    · refine .inl ?_
      rw [← sub_add_cancel (BosonTensor.kashiwaraE D n i _) (wordVector D n v ⊗ₜ[RatFunc ℚ]
          NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w))]
      exact add_mem h4 (tmul_mem_qMul_tensorLattice_right hd
        (wordVector_mem_latticePart D n v) hE)
    · refine .inr ⟨v, w', by rw [hww, hd], ?_⟩
      rw [← sub_add_sub_cancel (BosonTensor.kashiwaraE D n i _) (wordVector D n v ⊗ₜ[RatFunc ℚ]
          NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w))]
      refine add_mem h4 ?_
      rw [← TensorProduct.tmul_sub]
      exact tmul_mem_qMul_tensorLattice_right hd (wordVector_mem_latticePart D n v) hE

end Canon.QuantumGroup

end
