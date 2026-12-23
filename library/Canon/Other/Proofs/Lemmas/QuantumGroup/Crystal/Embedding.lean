import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.TensorRule

/-!
# The lattice of `f` inside `V(λ) ⊗ f`

By the induction hypothesis on lower degrees, `x ↦ x (v_λ ⊗ 1)` carries each word vector to a
tensor of word vectors modulo `q`, its adjoint carries tensors of word vectors back into the
lattice of `f`, and so `P ↦ P v_λ` carries word vectors to word vectors modulo `q`.

## Main statements

* `Canon.QuantumGroup.embed_wordVector_congr`
* `Canon.QuantumGroup.proj_wordVector_sub_mem`
* `Canon.QuantumGroup.embedAdjoint_mem`, `Canon.QuantumGroup.mem_qMul_of_embed`
-/

noncomputable section

open scoped TensorProduct
open Finsupp (single)

namespace Canon

namespace NegativeHalf

variable {I : Type*}

lemma wordWeight_ne_zero {w : List I} (hw : w ≠ []) : wordWeight w ≠ 0 := by
  obtain ⟨l, w', rfl⟩ := List.exists_cons_of_ne_nil hw
  intro h
  simpa [wordWeight_cons] using DFunLike.congr_fun h l

lemma wordWeight_lt_cons (i : I) (w : List I) : wordWeight w < wordWeight (i :: w) := by
  rw [wordWeight_cons]
  exact lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simp))

end NegativeHalf

namespace QuantumGroup

open CrystalLattice BosonTensor
open NegativeHalf (wordWeight)

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ} {i : I} {ν η : I →₀ ℕ}


/-! ### The two extreme components -/

variable (D n) in
/-- The component of an element of `V(λ) ⊗ f` in `V(λ) ⊗ 1`. -/
def leftComponent : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)
    →ₗ[RatFunc ℚ] HighestWeightModule D n :=
  (TensorProduct.rid (RatFunc ℚ) _).toLinearMap ∘ₗ
    LinearMap.lTensor _ (NegativeHalf.augmentation D).toLinearMap

variable (D n) in
/-- The component of an element of `V(λ) ⊗ f` in `v_λ ⊗ f`. -/
def rightComponent : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)
    →ₗ[RatFunc ℚ] NegativeHalf D :=
  (TensorProduct.lid (RatFunc ℚ) _).toLinearMap ∘ₗ
    LinearMap.rTensor _ (polarisation D n (highestWeightVector D n))

@[simp] lemma leftComponent_tmul (x : HighestWeightModule D n) (y : NegativeHalf D) :
    leftComponent D n (x ⊗ₜ[RatFunc ℚ] y) = NegativeHalf.augmentation D y • x := by
  simp [leftComponent]

@[simp] lemma rightComponent_tmul (x : HighestWeightModule D n) (y : NegativeHalf D) :
    rightComponent D n (x ⊗ₜ[RatFunc ℚ] y) = polarisation D n (highestWeightVector D n) x • y := by
  simp [rightComponent]

lemma leftComponent_embed (x : NegativeHalf D) :
    leftComponent D n (embed (highestWeightVector D n) x) = projHighestWeight D n x := by
  rw [projHighestWeight_apply, ← rid_lTensor_augmentation_embed]
  rfl

lemma rightComponent_embed {x : NegativeHalf D} (hx : x ∈ NegativeHalf.weightSpace η) :
    rightComponent D n (embed (highestWeightVector D n) x) =
      ((qVar ^ (degreePairing D n η : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x := by
  rw [← pairingTwist_eq hx, pairingTwist, ← lid_rTensor_polarisation_embed]
  rfl

lemma augmentation_wordVector {w : List I} (hw : w ≠ []) :
    NegativeHalf.augmentation D (NegativeHalf.wordVector D w) = 0 :=
  NegativeHalf.augmentation_eq_zero (NegativeHalf.wordWeight_ne_zero hw)
    (NegativeHalf.wordVector_mem_weightSpace w)

lemma polarisation_highestWeightVector_wordVector {v : List I} (hv : v ≠ []) :
    polarisation D n (highestWeightVector D n) (wordVector D n v) = 0 :=
  polarisation_eq_zero_of_ne (Ne.symm (NegativeHalf.wordWeight_ne_zero hv))
    highestWeightVector_mem_degreeSpace (wordVector_mem_degreeSpace D n v)

lemma leftComponent_mem {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)} (ht :
    t ∈ tensorLattice D n η) :
    leftComponent D n t ∈ latticePart D n η := by
  refine (Submodule.span_le (p := (latticePart D n η).comap
    ((leftComponent D n).restrictScalars regularAtZero))).2 ?_ ht
  rintro _ ⟨v, w, h, rfl⟩
  change leftComponent D n _ ∈ latticePart D n η
  rw [leftComponent_tmul]
  rcases eq_or_ne w [] with rfl | hw
  · simpa [← h] using wordVector_mem_latticePart D n v
  · rw [augmentation_wordVector hw, zero_smul]
    exact zero_mem _

lemma leftComponent_mem_qMul {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)} (ht :
    t ∈ qMul (tensorLattice D n η)) :
    leftComponent D n t ∈ qMul (latticePart D n η) := by
  rw [mem_qMul, ← map_smul]
  exact leftComponent_mem ht

lemma rightComponent_mem {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)} (ht :
    t ∈ tensorLattice D n η) :
    rightComponent D n t ∈ NegativeHalf.latticePart D η := by
  refine (Submodule.span_le (p := (NegativeHalf.latticePart D η).comap
    ((rightComponent D n).restrictScalars regularAtZero))).2 ?_ ht
  rintro _ ⟨v, w, h, rfl⟩
  change rightComponent D n _ ∈ NegativeHalf.latticePart D η
  rw [rightComponent_tmul]
  rcases eq_or_ne v [] with rfl | hv
  · simpa [← h] using NegativeHalf.wordVector_mem_latticePart D w
  · rw [polarisation_highestWeightVector_wordVector hv, zero_smul]
    exact zero_mem _

/-- The component in `V(λ) ⊗ 1` commutes with `f̃` modulo `q`. -/
lemma leftComponent_kashiwaraF_congr (hη : single i 1 + ν = η)
    (h : ∀ μ ≤ ν, IsLatticeDegree D μ) {t :
        (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)} (ht : t ∈ tensorLattice D n ν) :
    leftComponent D n (BosonTensor.kashiwaraF D n i t) -
        (highestWeightModule_isIntegrable D n).kashiwaraF i (leftComponent D n t) ∈
      qMul (latticePart D n η) := by
  refine tensorLattice_string_induction i h (P := (qMul (latticePart D n η)).comap
    ((leftComponent D n ∘ₗ BosonTensor.kashiwaraF D n i -
      (highestWeightModule_isIntegrable D n).kashiwaraF i ∘ₗ leftComponent D n).restrictScalars
        regularAtZero))
    (fun μ μ' u z a b k he hu hez hz hk ha hν => ?_) ht
  change leftComponent D n _ - (highestWeightModule_isIntegrable D n).kashiwaraF i _ ∈
    qMul (latticePart D n η)
  have h1 := leftComponent_mem_qMul (kashiwaraF_pureString_congr he hu hez hz hk ha (η := η)
      (b := b)
    (by rw [← hη, ← hν, Finsupp.single_add]; abel))
  have hpos : ∀ c, NegativeHalf.augmentation D (NegativeHalf.dividedPower i (c + 1) * z) = 0 :=
    fun c => by
      rw [map_mul, NegativeHalf.augmentation_eq_zero (by simp)
          (NegativeHalf.dividedPower_mem_weightSpace i _),
        zero_mul]
  have hud := latticePart_le D n μ hu
  rw [map_sub] at h1
  convert h1 using 2
  simp only [pureString, leftComponent_tmul, map_smul,
    kashiwaraF_dividedF_smul_of_killed hud he]
  rcases b with _ | b
  · split_ifs with hab
    · simp
    · have hak : (k : ℤ) < (a + 1 : ℕ) := by omega
      simp [hpos,
        dividedF_smul_eq_zero (hk ▸ degreeSpace_le_weightLine D n i μ hud) he hak]
  · split_ifs <;> simp [hpos]

/-! ### Word vectors in `V(λ) ⊗ f` -/

/-- `x ↦ x (v_λ ⊗ 1)` carries word vectors into the tensor lattices. -/
lemma embed_wordVector_mem : ∀ (w : List I), (∀ μ < wordWeight w, IsLatticeDegree D μ) →
    embed (highestWeightVector D n) (NegativeHalf.wordVector D w) ∈ tensorLattice D n (wordWeight w)
  | [], _ => by
    rw [NegativeHalf.wordVector_nil, embed_one]
    exact Submodule.subset_span ⟨[], [], by simp, rfl⟩
  | i :: w, h => by
    rw [NegativeHalf.wordVector_cons, embed_kashiwaraF]
    have hlt := NegativeHalf.wordWeight_lt_cons i w
    exact kashiwaraF_mem_tensorLattice (NegativeHalf.wordWeight_cons i w).symm
      (fun μ hμ => h μ (hμ.trans_lt hlt))
      (embed_wordVector_mem w fun μ hμ => h μ (hμ.trans hlt))

lemma embed_mem (h : ∀ μ < η, IsLatticeDegree D μ) {x : NegativeHalf D}
    (hx : x ∈ NegativeHalf.latticePart D η) :
        embed (highestWeightVector D n) x ∈ tensorLattice D n η := by
  refine (Submodule.span_le (p := (tensorLattice D n η).comap
    ((embed (highestWeightVector D n)).restrictScalars regularAtZero))).2 ?_ hx
  rintro _ ⟨w, rfl, rfl⟩
  exact embed_wordVector_mem w h

lemma embed_mem_qMul (h : ∀ μ < η, IsLatticeDegree D μ) {x : NegativeHalf D}
    (hx : x ∈ qMul (NegativeHalf.latticePart D η)) :
    embed (highestWeightVector D n) x ∈ qMul (tensorLattice D n η) := by
  rw [mem_qMul, ← map_smul]
  exact embed_mem h hx

/-- Modulo `q` the image of a word vector in `V(λ) ⊗ f` is a tensor of word vectors, or zero. -/
lemma embed_wordVector_congr : ∀ (w : List I), (∀ μ < wordWeight w, IsCrystalDegree D μ) →
    embed (highestWeightVector D n) (NegativeHalf.wordVector D w)
        ∈ qMul (tensorLattice D n (wordWeight w)) ∨
      ∃ v u, wordWeight v + wordWeight u = wordWeight w ∧
        embed (highestWeightVector D n) (NegativeHalf.wordVector D w) -
            wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D u ∈
          qMul (tensorLattice D n (wordWeight w))
  | [], _ => .inr ⟨[], [], by simp, by simp⟩
  | i :: w, h => by
    have hlt := NegativeHalf.wordWeight_lt_cons i w
    have hl : ∀ μ ≤ wordWeight w, IsLatticeDegree D μ :=
      fun μ hμ => (h μ (hμ.trans_lt hlt)).toIsLatticeDegree
    have hη := (NegativeHalf.wordWeight_cons i w).symm
    rw [NegativeHalf.wordVector_cons, embed_kashiwaraF]
    rcases embed_wordVector_congr w fun μ hμ => h μ (hμ.trans hlt) with h0 | ⟨v, u, hvu, h1⟩
    · exact .inl (kashiwaraF_mem_qMul_tensorLattice hη hl h0)
    have h2 := kashiwaraF_mem_qMul_tensorLattice hη hl h1
    rw [map_sub] at h2
    rcases kashiwaraF_wordTensor_congr (n := n) i v u
        (fun μ hμ => h μ ((hμ.trans hvu.le).trans_lt hlt)) (η := wordWeight (i :: w))
        (by rw [hvu]; exact hη) with h3 | h3 | h3
    · exact .inl (by simpa using add_mem h2 h3)
    · refine .inr ⟨i :: v, u, by rw [NegativeHalf.wordWeight_cons, add_assoc, hvu, hη], ?_⟩
      simpa using add_mem h2 h3
    · refine .inr ⟨v, i :: u, by rw [NegativeHalf.wordWeight_cons, add_left_comm, hvu, hη], ?_⟩
      simpa using add_mem h2 h3

/-- `P ↦ P v_λ` carries word vectors to word vectors modulo `q`. -/
lemma proj_wordVector_sub_mem (w : List I) (h : ∀ μ < wordWeight w, IsCrystalDegree D μ) :
    projHighestWeight D n (NegativeHalf.wordVector D w) - wordVector D n w ∈
      qMul (latticePart D n (wordWeight w)) := by
  cases w with
  | nil => simp [projHighestWeight_one]
  | cons i w =>
    have hlt := NegativeHalf.wordWeight_lt_cons i w
    have hl : ∀ μ ≤ wordWeight w, IsLatticeDegree D μ :=
      fun μ hμ => (h μ (hμ.trans_lt hlt)).toIsLatticeDegree
    have h1 := leftComponent_kashiwaraF_congr (n := n) (NegativeHalf.wordWeight_cons i w).symm hl
      (embed_wordVector_mem w fun μ hμ => hl μ hμ.le)
    have h2 := kashiwaraF_mem_qMul D n i ((h _ hlt).proj_sub n w rfl)
    rw [← NegativeHalf.wordWeight_cons, map_sub] at h2
    rw [NegativeHalf.wordVector_cons, wordVector_cons, ← leftComponent_embed, embed_kashiwaraF]
    rw [← leftComponent_embed] at h2
    simpa using add_mem h1 h2

/-- The lattice of `V(λ)` in degree `η` is the image of that of `f`. -/
lemma latticePart_le_map (h : ∀ μ < η, IsCrystalDegree D μ) :
    latticePart D n η ≤ (NegativeHalf.latticePart D η).map
      ((projHighestWeight D n).restrictScalars regularAtZero) := by
  refine le_of_le_sup_qMul (fg_latticePart D n η) (Submodule.span_le.2 ?_)
  rintro _ ⟨w, rfl, rfl⟩
  rw [SetLike.mem_coe, show wordVector D n w = projHighestWeight D n (NegativeHalf.wordVector D w) +
    -(projHighestWeight D n (NegativeHalf.wordVector D w) - wordVector D n w) by abel]
  exact Submodule.add_mem_sup ⟨_, NegativeHalf.wordVector_mem_latticePart D w, rfl⟩
    (neg_mem (proj_wordVector_sub_mem w h))

/-! ### The adjoint -/

/-- The adjoint of `x ↦ x (v_λ ⊗ 1)` carries tensor lattices into lattices of `f`. -/
lemma embedAdjoint_mem : ∀ {η : I →₀ ℕ}, (∀ μ < η, IsCrystalDegree D μ) →
    ∀ {t : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)},
        t ∈ tensorLattice D n η → embedAdjoint D n t ∈ NegativeHalf.latticePart D η := by
  intro η
  induction η using WellFoundedLT.induction with
  | _ η ih =>
  intro h t ht
  let Ψ := (embedAdjoint D n).restrictScalars regularAtZero
  suffices key : (tensorLattice D n η).map Ψ ≤ NegativeHalf.latticePart D η from key ⟨t, ht, rfl⟩
  refine le_of_le_sup_qMul ((fg_tensorLattice D n η).map Ψ) ?_
  have hqX : ∀ {s : (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)},
      s ∈ qMul (tensorLattice D n η) →
      embedAdjoint D n s ∈ qMul ((tensorLattice D n η).map Ψ) := fun {s} hs =>
    ⟨_, hs, map_smul (embedAdjoint D n) _ s⟩
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, w, hvw, rfl⟩
  change embedAdjoint D n _ ∈
    NegativeHalf.latticePart D η ⊔ qMul ((tensorLattice D n η).map Ψ)
  cases v with
  | nil =>
    rw [wordVector_nil, embedAdjoint_highestWeightVector_tmul,
      pairingTwist_eq (NegativeHalf.wordVector_mem_weightSpace w)]
    refine Submodule.mem_sup_left (smul_mem_of_mem ?_ ?_)
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_qVar]
      exact X_pow_mem_regularAtZero _
    · simpa [← hvw] using NegativeHalf.wordVector_mem_latticePart D w
  | cons j v =>
    rw [NegativeHalf.wordWeight_cons, add_assoc] at hvw
    have hlt : wordWeight v + wordWeight w < η :=
      hvw ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simp))
    rcases exists_normalForm_module (n := n) j
        (fun μ hμ => h μ ((hμ.trans le_self_add).trans_lt hlt)) v rfl with
      hv0 | ⟨a, k, μ, u, hμ, hk, ha, hu, he, hvd⟩
    · exact Submodule.mem_sup_right (hqX (tmul_mem_qMul_tensorLattice_left
        (by rw [add_assoc]; exact hvw) (kashiwaraF_mem_qMul D n j hv0)
        (NegativeHalf.wordVector_mem_latticePart D w)))
    have hud := latticePart_le D n μ hu
    have hv1 := kashiwaraF_mem_qMul D n j hvd
    rw [map_sub, kashiwaraF_dividedF_smul_of_killed hud he] at hv1
    rcases ha.lt_or_eq with hlt' | rfl
    swap
    · rw [dividedF_smul_eq_zero (hk ▸ degreeSpace_le_weightLine D n j μ hud) he
        (by push_cast; omega), sub_zero] at hv1
      exact Submodule.mem_sup_right (hqX (tmul_mem_qMul_tensorLattice_left
        (by rw [add_assoc]; exact hvw) hv1 (NegativeHalf.wordVector_mem_latticePart D w)))
    rcases exists_normalForm j (fun μ hμ => h μ ((hμ.trans le_add_self).trans_lt hlt)) w rfl with
      hw0 | ⟨b, μ', z, hμ', hz, hez, hwd⟩
    · exact Submodule.mem_sup_right (hqX (tmul_mem_qMul_tensorLattice_right
        (by rw [add_assoc]; exact hvw)
        (kashiwaraF_mem_latticePart D n j (wordVector_mem_latticePart D n v)) hw0))
    have h4 := tmul_sub_tmul_mem_qMul (η := η) (by rw [add_assoc]; exact hvw) hv1
      (by rw [← hμ, ← add_assoc, ← Finsupp.single_add, add_comm 1]
          exact dividedF_smul_mem_latticePart he hu (a + 1))
      hwd (NegativeHalf.wordVector_mem_latticePart D w)
    obtain ⟨p, hp, hpF⟩ : ∃ p ∈ tensorLattice D n (wordWeight v + wordWeight w),
        BosonTensor.kashiwaraF D n j p - pureString j u z (a + 1) b ∈
          qMul (tensorLattice D n η) := by
      have hsum : single j (a + b) + μ + μ' = wordWeight v + wordWeight w := by
        rw [← hμ, ← hμ', Finsupp.single_add]; abel
      have hsum' : single j (a + b + 1) + μ + μ' = η := by
        rw [← hvw, ← hsum, add_comm (a + b) 1, Finsupp.single_add]; abel
      rcases lt_or_ge (a + b) k with hab | hab
      · refine ⟨pureString j u z a b, pureString_mem he hu hez hz hsum, ?_⟩
        have := kashiwaraF_pureString_congr he hu hez hz hk ha hsum'
        rwa [if_pos hab] at this
      · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        refine ⟨pureString j u z (a + 1) b, pureString_mem he hu hez hz
          (by rw [← hsum, show a + 1 + b = a + (b + 1) by omega]), ?_⟩
        have := kashiwaraF_pureString_congr he hu hez hz hk (a := a + 1) (b := b) (η := η) hlt'
          (by rw [← hsum', show a + 1 + b + 1 = a + (b + 1) + 1 by omega])
        rwa [if_neg (by omega)] at this
    rw [← sub_add_cancel (embedAdjoint D n _)
      (embedAdjoint D n (BosonTensor.kashiwaraF D n j p))]
    refine add_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
    · rw [← map_sub]
      refine hqX ?_
      have := sub_mem h4 hpF
      rwa [pureString, sub_sub_sub_cancel_right] at this
    · rw [embedAdjoint_kashiwaraF, ← hvw]
      exact NegativeHalf.kashiwaraF_mem_latticePart D j
        (ih _ hlt (fun μ hμ => h μ (hμ.trans hlt)) hp)

/-- A vector of `f` whose image in `V(λ) ⊗ f` is a multiple of `q` is a multiple of `q`. -/
lemma mem_qMul_of_embed (h : ∀ μ < η, IsCrystalDegree D μ) {x : NegativeHalf D}
    (hx : embed (highestWeightVector D n) x ∈ qMul (tensorLattice D n η)) :
    x ∈ qMul (NegativeHalf.latticePart D η) := by
  have := embedAdjoint_mem h hx
  rwa [map_smul, embedAdjoint_embed] at this

/-! ### The form on tensors of word vectors -/

lemma bosonForm_wordTensor_eq_zero {v v' w w' : List I}
    (h : wordWeight v ≠ wordWeight v' ∨ wordWeight w ≠ wordWeight w') :
    bosonForm D n (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w)
      (wordVector D n v' ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w') = 0 := by
  rcases h with h | h
  · rw [bosonForm_tmul, polarisation_eq_zero_of_ne h (wordVector_mem_degreeSpace D n v)
      (wordVector_mem_degreeSpace D n v'), mul_zero]
  · rw [bosonForm_tmul, NegativeHalf.form_eq_zero_of_ne h
      (NegativeHalf.wordVector_mem_weightSpace w) (NegativeHalf.wordVector_mem_weightSpace w'),
      zero_mul]

section WordTensor

variable {v v' w w' : List I} (hv : IsLatticeDegree D (wordWeight v))
  (hw : IsLatticeDegree D (wordWeight w))
include hv hw

/-- The pairing of two tensors of word vectors is zero or one modulo `q`, and it is one only if
they are congruent. -/
lemma bosonForm_wordTensor (hη : wordWeight v + wordWeight w = η) :
    IsSmall (bosonForm D n (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w)
        (wordVector D n v' ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w')) ∨
      IsSmall (bosonForm D n (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w)
          (wordVector D n v' ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w') - 1) ∧
        wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w -
            wordVector D n v' ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w' ∈
          qMul (tensorLattice D n η) := by
  by_cases h : wordWeight v = wordWeight v' ∧ wordWeight w = wordWeight w'
  · rw [bosonForm_tmul]
    rcases hw.orthonormal.zeroOrOne ⟨w, rfl⟩ ⟨w', h.2.symm⟩ with hf | hf
    · exact .inl (hf.mul_right ((hv.orthonormal_module n).regular ⟨v, rfl⟩ ⟨v', h.1.symm⟩))
    rcases (hv.orthonormal_module n).zeroOrOne ⟨v, rfl⟩ ⟨v', h.1.symm⟩ with hp | hp
    · exact .inl (IsSmall.mul_left (mem_of_sub_one hf) hp)
    exact .inr ⟨isSmall_mul_sub_one hf hp, tmul_sub_tmul_mem_qMul hη
      ((hv.orthonormal_module n).congr ⟨v, rfl⟩ ⟨v', h.1.symm⟩ hp)
      (h.1 ▸ wordVector_mem_latticePart D n v') (hw.orthonormal.congr ⟨w, rfl⟩ ⟨w', h.2.symm⟩ hf)
      (NegativeHalf.wordVector_mem_latticePart D w)⟩
  · rw [bosonForm_wordTensor_eq_zero (not_and_or.1 h)]
    exact .inl isSmall_zero

/-- A tensor of word vectors of norm divisible by `q` is a multiple of `q`. -/
lemma wordTensor_mem_qMul (hη : wordWeight v + wordWeight w = η)
    (hs : IsSmall (bosonForm D n (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w)
      (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w))) :
    wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w ∈
      qMul (tensorLattice D n η) := by
  rw [bosonForm_tmul] at hs
  rcases hw.orthonormal.zeroOrOne ⟨w, rfl⟩ ⟨w, rfl⟩ with hf | hf
  · exact tmul_mem_qMul_tensorLattice_right hη (wordVector_mem_latticePart D n v)
      (hw.orthonormal.null ⟨w, rfl⟩ hf)
  rcases (hv.orthonormal_module n).zeroOrOne ⟨v, rfl⟩ ⟨v, rfl⟩ with hp | hp
  · exact tmul_mem_qMul_tensorLattice_left hη ((hv.orthonormal_module n).null ⟨v, rfl⟩ hp)
      (NegativeHalf.wordVector_mem_latticePart D w)
  exact absurd hs (not_isSmall_of_sub_one (isSmall_mul_sub_one hf hp))

end WordTensor

/-- The form on a tensor lattice is that of the two extreme components, up to regular terms. -/
lemma bosonForm_sub_extremes_mem (h : ∀ μ < η, IsLatticeDegree D μ) (hη : η ≠ 0) {s t :
    (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)}
    (hs : s ∈ tensorLattice D n η) (ht : t ∈ tensorLattice D n η) :
    bosonForm D n s t - polarisation D n (leftComponent D n s) (leftComponent D n t) -
        NegativeHalf.form D (rightComponent D n s) (rightComponent D n t) ∈ regularAtZero := by
  let G : LinearMap.BilinForm (RatFunc ℚ) (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :=
    bosonForm D n - (polarisation D n).comp (leftComponent D n) (leftComponent D n) -
      (NegativeHalf.form D).comp (rightComponent D n) (rightComponent D n)
  change G s t ∈ regularAtZero
  obtain ⟨S, hS⟩ : ∃ S : Set (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D),
      S = {t | ∃ v w : List I, wordWeight v + wordWeight w = η ∧
    wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w = t} := ⟨_, rfl⟩
  rw [tensorLattice, ← hS, ← Subtype.range_coe (s := S)] at hs ht
  refine bilin_mem_of_mem_span (fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_) hs ht
  rw [hS] at ha hb
  obtain ⟨v, w, hvw, rfl⟩ := ha
  obtain ⟨v', w', hvw', rfl⟩ := hb
  change bosonForm D n _ _ - polarisation D n (leftComponent D n _) (leftComponent D n _) -
    NegativeHalf.form D (rightComponent D n _) (rightComponent D n _) ∈ regularAtZero
  simp only [leftComponent_tmul, rightComponent_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rcases eq_or_ne w [] with rfl | hw
  · have hv : v ≠ [] := fun e => hη (by rw [← hvw, e]; simp)
    rcases eq_or_ne w' [] with rfl | hw'
    · simp [polarisation_highestWeightVector_wordVector hv, bosonForm_tmul,
        NegativeHalf.form_one_left]
    · rw [bosonForm_wordTensor_eq_zero (.inr (by
        simpa using (NegativeHalf.wordWeight_ne_zero hw').symm))]
      simp [augmentation_wordVector hw', polarisation_highestWeightVector_wordVector hv]
  rcases eq_or_ne v [] with rfl | hv
  · rcases eq_or_ne v' [] with rfl | hv'
    · simp [augmentation_wordVector hw, bosonForm_tmul]
    · rw [bosonForm_wordTensor_eq_zero (.inl (by
        simpa using (NegativeHalf.wordWeight_ne_zero hv').symm))]
      simp [augmentation_wordVector hw, polarisation_highestWeightVector_wordVector hv']
  simp only [augmentation_wordVector hw, polarisation_highestWeightVector_wordVector hv, zero_mul,
    mul_zero, sub_zero]
  have hv₀ : wordWeight v < η :=
    hvw ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 (NegativeHalf.wordWeight_ne_zero hw))
  have hw₀ : wordWeight w < η :=
    hvw ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 (NegativeHalf.wordWeight_ne_zero hv))
  exact (bosonForm_wordTensor (h _ hv₀) (h _ hw₀) rfl).elim IsSmall.mem
    fun h1 => mem_of_sub_one h1.1

end QuantumGroup

end Canon

end
