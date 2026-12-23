/-
Primitive vectors of the word comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.VerlindeSL.Weights

/-!
# Primitive vectors of the word comodules of `O_q(SL_n)`

Let `φ_ij` be the matrix coefficients of the vector representation of quantum `SL_n`
(`QuantumGroup.OqSL.rCoeff`, with `c ^ n * q = 1`); they vanish for `i < j`, and for `j < i` they
act on comodules as raising operators. A vector of a comodule is primitive when the `φ_ij`,
`j < i`, kill it.

* `VerlindeSL.primitive`: the subspace of primitive vectors; maps of comodules preserve it.
* `VerlindeSL.exists_primitive_of_stable`: a nonzero subspace of the words of length `m` that is
  stable under the action of all linear functionals contains a nonzero primitive weight vector.
* `VerlindeSL.lastCoeff_mem_primitive`: the last nonzero part of a primitive vector of
  `W_(m+1) ≅ W_m ⊗ V` is a primitive vector of `W_m`.
* `VerlindeSL.lastCoeff_eq_zero_of_primitive`: if moreover the part at the letter before
  vanishes, then so does the last part; here `q ^ 2 ≠ 1`.
* `VerlindeSL.exists_lastCoeff_eq_smul_of_primitive`:
  if the primitive weight vectors of a subspace `D` of `W_m` form one line, of content `κ`, then
  those of `D ⊗ V` have the contents `κ + ε_β`, at most one line for each letter `β`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

open HeckeAlgebraB.TensorRep (wordContent)

namespace VerlindeSL

section Primitive

variable {q : ℂˣ} {n m : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The primitive vectors of a comodule of `O_q(SL_n)`: the vectors killed by the raising
operators, the actions of the matrix coefficients `φ_ij`, `j < i`, of the vector
representation. -/
noncomputable def primitive (M : FDComod ℂ (OqSL ℂ q n).1) : Submodule ℂ M :=
  ⨅ (i : Fin n) (j : Fin n) (_ : j < i), LinearMap.ker (FDComod.act (OqSL.rCoeff q hc i j) M)

/-- A vector is primitive when the matrix coefficients `φ_ij`, `j < i`, kill it. -/
theorem mem_primitive_iff {M : FDComod ℂ (OqSL ℂ q n).1} {v : M} :
    v ∈ primitive hc M ↔ ∀ i j : Fin n, j < i → FDComod.act (OqSL.rCoeff q hc i j) M v = 0 := by
  simp only [primitive, Submodule.mem_iInf, LinearMap.mem_ker]

/-- A weight vector of a stable subspace `D` of words is primitive when `D` has no vectors of
the contents `μ + ε_j - ε_i`, `j < i`. -/
theorem mem_primitive_of_forall_eq_zero (D : Submodule ℂ ((Fin m → Fin n) →₀ ℂ))
    (hD : ∀ φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ, ∀ w ∈ D, FDComod.act φ (OqSL.wordComodule q n m) w ∈ D)
    {μ : Fin n → ℕ} {u : (Fin m → Fin n) →₀ ℂ} (hu : u ∈ D) (huμ : u ∈ wordWeight n m μ)
    (hmax : ∀ i j : Fin n, j < i → ∀ μ' : Fin n → ℕ, μ' + Pi.single i 1 = μ + Pi.single j 1 →
      ∀ w ∈ D, w ∈ wordWeight n m μ' → w = 0) :
    u ∈ primitive hc (OqSL.wordComodule q n m) := by
  rw [mem_primitive_iff]
  intro i j hji
  by_cases hμi : μ i = 0
  · exact act_rCoeff_eq_zero_of_mem_wordWeight hc hji hμi huμ
  · have hμ' : (μ + Pi.single j 1 - Pi.single i 1) + Pi.single i 1 = μ + Pi.single j 1 := by
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl]
        omega
      · rw [if_neg hki]
        omega
    exact hmax i j hji _ hμ' _ (hD _ u hu) (act_rCoeff_mem_wordWeight hc hμ' huμ)

/-- (F1′) A nonzero subspace of words stable under the action of the linear functionals
contains a nonzero primitive weight vector. -/
theorem exists_primitive_of_stable (D : Submodule ℂ ((Fin m → Fin n) →₀ ℂ))
    (hD : ∀ φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ, ∀ w ∈ D, FDComod.act φ (OqSL.wordComodule q n m) w ∈ D)
    (hD0 : D ≠ ⊥) :
    ∃ μ : Fin n → ℕ, ∃ u ∈ D, u ≠ 0 ∧ u ∈ wordWeight n m μ ∧
      u ∈ primitive hc (OqSL.wordComodule q n m) := by
  classical
  let S : Finset (Fin n → ℕ) :=
    (Finset.univ.image (wordContent : (Fin m → Fin n) → Fin n → ℕ)).filter
      fun μ => ∃ u ∈ D, u ≠ 0 ∧ u ∈ wordWeight n m μ
  have hmemS : ∀ μ : Fin n → ℕ, (∃ u ∈ D, u ≠ 0 ∧ u ∈ wordWeight n m μ) → μ ∈ S := by
    intro μ hμ
    refine Finset.mem_filter.2 ⟨?_, hμ⟩
    obtain ⟨u, -, hu0, huμ⟩ := hμ
    obtain ⟨J, hJ⟩ := Finsupp.ne_iff.1 hu0
    rw [Finsupp.zero_apply] at hJ
    exact Finset.mem_image.2 ⟨J, Finset.mem_univ _, mem_wordWeight_iff.1 huμ J hJ⟩
  have hS : S.Nonempty := by
    obtain ⟨μ, hμ⟩ := exists_mem_wordWeight_of_stable D hD hD0
    exact ⟨μ, hmemS μ hμ⟩
  -- the height of a content: raising operators increase it
  let H : (Fin n → ℕ) → ℕ := fun μ => ∑ k : Fin n, (n - (k : ℕ)) * μ k
  have hHadd : ∀ μ ν : Fin n → ℕ, H (μ + ν) = H μ + H ν := by
    intro μ ν
    simp only [H, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hHsingle : ∀ i : Fin n, H (Pi.single i 1) = n - (i : ℕ) := by
    intro i
    simp only [H, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  obtain ⟨μ, hμS, hμmax⟩ := Finset.exists_max_image S H hS
  obtain ⟨u, hu, hu0, huμ⟩ := (Finset.mem_filter.1 hμS).2
  refine ⟨μ, u, hu, hu0, huμ, mem_primitive_of_forall_eq_zero hc D hD hu huμ ?_⟩
  intro i j hji μ' hμ' w hw hwμ'
  by_contra hw0
  have h1 := hμmax μ' (hmemS μ' ⟨w, hw, hw0, hwμ'⟩)
  have h2 := congrArg H hμ'
  rw [hHadd, hHadd, hHsingle, hHsingle] at h2
  have hi := i.isLt
  have hj : (j : ℕ) < (i : ℕ) := hji
  omega

/-- The parts at the last letters of the image of a vector of words under a matrix coefficient
of the vector representation. -/
theorem lastCoeff_act_rCoeff (i j b' : Fin n) (u : (Fin (m + 1) → Fin n) →₀ ℂ) :
    lastCoeff n m b' (FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n (m + 1)) u) =
      (c * (if j = b' then (q : ℂ) else 1)) •
          FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n m) (lastCoeff n m b' u) +
        if b' = j then (c * ((q : ℂ) - (↑q⁻¹ : ℂ))) • ∑ b, if j < b then
          FDComod.act (OqSL.rCoeff q hc i b) (OqSL.wordComodule q n m) (lastCoeff n m b u) else 0
        else 0 := by
  conv_lhs => rw [← sum_app_lastCoeff u]
  simp only [map_sum, act_rCoeff_app hc, map_add, map_smul, lastCoeff_app, apply_ite
    (lastCoeff n m b'), map_zero, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single b']
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · by_cases hb'j : b' = j
    · rw [if_pos hb'j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hjb : j < b
      · rw [if_pos hjb, if_pos hjb, if_pos hb'j]
      · rw [if_neg hjb, if_neg hjb, smul_zero]
    · rw [if_neg hb'j]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hjb : j < b
      · rw [if_pos hjb, if_neg hb'j, smul_zero]
      · rw [if_neg hjb]

include hc in
/-- The scalar `c` with `c ^ n * q = 1` is not zero when `n` is positive. -/
theorem ne_zero_of_pow_mul_eq_one (i : Fin n) : c ≠ 0 := by
  rintro rfl
  rw [zero_pow (Nat.pos_iff_ne_zero.1 i.pos), zero_mul] at hc
  exact zero_ne_one hc

/-- (F2′) Leading term: the last nonzero part of a primitive vector of `W_(m+1)` is primitive. -/
theorem lastCoeff_mem_primitive {u : (Fin (m + 1) → Fin n) →₀ ℂ}
    (hu : u ∈ primitive hc (OqSL.wordComodule q n (m + 1))) (β : Fin n)
    (hβ : ∀ b, β < b → lastCoeff n m b u = 0) :
    lastCoeff n m β u ∈ primitive hc (OqSL.wordComodule q n m) := by
  rw [mem_primitive_iff] at hu ⊢
  intro i j hji
  have h := lastCoeff_act_rCoeff hc i j β u
  rw [hu i j hji, map_zero] at h
  have h2 : (if β = j then (c * ((q : ℂ) - (↑q⁻¹ : ℂ))) • ∑ b, if j < b then
      FDComod.act (OqSL.rCoeff q hc i b) (OqSL.wordComodule q n m) (lastCoeff n m b u) else 0
      else 0) = 0 := by
    by_cases hβj : β = j
    · rw [if_pos hβj, Finset.sum_eq_zero, smul_zero]
      intro b _
      by_cases hjb : j < b
      · rw [if_pos hjb, hβ b (hβj ▸ hjb), map_zero]
      · rw [if_neg hjb]
    · rw [if_neg hβj]
  rw [h2, add_zero] at h
  have hc0 : c * (if j = β then (q : ℂ) else 1) ≠ 0 := by
    refine mul_ne_zero (ne_zero_of_pow_mul_eq_one hc i) ?_
    split_ifs
    · exact q.ne_zero
    · exact one_ne_zero
  exact (smul_eq_zero.1 h.symm).resolve_left hc0

/-- (F2′) Exclusion: if the parts of a primitive vector after the letter `β` vanish and the part
at the letter before `β` vanishes, then so does the part at `β`. -/
theorem lastCoeff_eq_zero_of_primitive (hq : (q : ℂ) ^ 2 ≠ 1)
    {u : (Fin (m + 1) → Fin n) →₀ ℂ} (hu : u ∈ primitive hc (OqSL.wordComodule q n (m + 1)))
    {β β' : Fin n} (hβ' : (β' : ℕ) + 1 = β) (hβ : ∀ b, β < b → lastCoeff n m b u = 0)
    (h0 : lastCoeff n m β' u = 0) : lastCoeff n m β u = 0 := by
  have hlt : β' < β := by
    rw [Fin.lt_def]
    omega
  rw [mem_primitive_iff] at hu
  have h := lastCoeff_act_rCoeff hc β β' β' u
  rw [hu β β' hlt, map_zero, h0, map_zero, smul_zero, zero_add, if_pos rfl,
    Finset.sum_eq_single β] at h
  · rw [if_pos hlt] at h
    have hq' : (q : ℂ) - (↑q⁻¹ : ℂ) ≠ 0 := by
      intro h1
      apply hq
      have h2 : (q : ℂ) = (↑q⁻¹ : ℂ) := sub_eq_zero.1 h1
      calc (q : ℂ) ^ 2 = (q : ℂ) * (↑q⁻¹ : ℂ) := by rw [sq, ← h2]
        _ = 1 := by simp
    have h3 := (smul_eq_zero.1 h.symm).resolve_left
      (mul_ne_zero (ne_zero_of_pow_mul_eq_one hc β) hq')
    exact act_rCoeff_diag_injective hc (OqSL.wordComodule q n m) β (h3.trans (map_zero _).symm)
  · intro b _ hb
    by_cases hβ'b : β' < b
    · have hβb : β < b := by
        rw [Fin.lt_def] at hβ'b ⊢
        have : (b : ℕ) ≠ β := fun hh => hb (Fin.ext hh)
        omega
      rw [if_pos hβ'b, hβ b hβb, map_zero]
    · rw [if_neg hβ'b]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- (F2′) A nonzero primitive weight vector of `W_(m+1)` of content `ν` has a last nonzero
part, at a letter `β`, and this part is a primitive weight vector of content `ν - ε_β`. -/
theorem exists_lastCoeff_mem_primitive {ν : Fin n → ℕ} {u : (Fin (m + 1) → Fin n) →₀ ℂ}
    (huν : u ∈ wordWeight n (m + 1) ν) (hu : u ∈ primitive hc (OqSL.wordComodule q n (m + 1)))
    (hu0 : u ≠ 0) :
    ∃ (β : Fin n) (κ' : Fin n → ℕ), κ' + Pi.single β 1 = ν ∧ lastCoeff n m β u ≠ 0 ∧
      (∀ b, β < b → lastCoeff n m b u = 0) ∧ lastCoeff n m β u ∈ wordWeight n m κ' ∧
      lastCoeff n m β u ∈ primitive hc (OqSL.wordComodule q n m) := by
  classical
  have hex : (Finset.univ.filter fun b : Fin n => lastCoeff n m b u ≠ 0).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    refine hu0 (eq_of_forall_lastCoeff_eq fun b => ?_)
    rw [map_zero]
    exact not_not.1 (hne (Finset.mem_univ b))
  obtain ⟨β, hβmem, hβmax⟩ := Finset.exists_max_image _ (fun b : Fin n => b) hex
  have hβ0 : lastCoeff n m β u ≠ 0 := (Finset.mem_filter.1 hβmem).2
  have hβ : ∀ b, β < b → lastCoeff n m b u = 0 := by
    intro b hb
    by_contra hne
    exact absurd (hβmax b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)) (not_le.2 hb)
  have hνβ : ν β ≠ 0 := fun h => hβ0 (lastCoeff_eq_zero_of_mem_wordWeight huν β h)
  have hκ' : (ν - Pi.single β 1) + Pi.single β 1 = ν := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    by_cases hk : k = β
    · subst hk
      rw [if_pos rfl]
      omega
    · rw [if_neg hk]
      omega
  exact ⟨β, _, hκ', hβ0, hβ, lastCoeff_mem_wordWeight huν β hκ',
    lastCoeff_mem_primitive hc hu β hβ⟩

/-- (ME3′) **Primitive vectors of `D ⊗ V`.** Let the primitive weight vectors of a subspace `D`
of `W_m` be the multiples of one vector `v`, of content `κ`. A nonzero primitive weight vector
`u` of `W_(m+1)` with all its parts in `D` has content `κ + ε_β` for a letter `β`; its parts
after `β` vanish, its part at `β` is a nonzero multiple of `v`, and its part at the letter
before `β`, if there is one, is not zero (a vector of `D` of content `κ + ε_β - ε_(β-1)`). -/
theorem exists_lastCoeff_eq_smul_of_primitive (hq : (q : ℂ) ^ 2 ≠ 1)
    (D : Submodule ℂ ((Fin m → Fin n) →₀ ℂ)) {κ : Fin n → ℕ} {v : (Fin m → Fin n) →₀ ℂ}
    (hv : ∀ μ : Fin n → ℕ, ∀ w ∈ D, w ∈ wordWeight n m μ →
      w ∈ primitive hc (OqSL.wordComodule q n m) → w ≠ 0 → μ = κ ∧ ∃ x : ℂ, w = x • v)
    {ν : Fin n → ℕ} {u : (Fin (m + 1) → Fin n) →₀ ℂ} (huD : ∀ b, lastCoeff n m b u ∈ D)
    (huν : u ∈ wordWeight n (m + 1) ν) (hu : u ∈ primitive hc (OqSL.wordComodule q n (m + 1)))
    (hu0 : u ≠ 0) :
    ∃ β : Fin n, ν = κ + Pi.single β 1 ∧ (∀ b, β < b → lastCoeff n m b u = 0) ∧
      (∃ x : ℂ, x ≠ 0 ∧ lastCoeff n m β u = x • v) ∧
      ∀ β' : Fin n, (β' : ℕ) + 1 = β → lastCoeff n m β' u ≠ 0 := by
  obtain ⟨β, κ', hκ', hβ0, hβ, hw, hp⟩ := exists_lastCoeff_mem_primitive hc huν hu hu0
  obtain ⟨hκ, x, hx⟩ := hv κ' _ (huD β) hw hp hβ0
  refine ⟨β, ?_, hβ, ⟨x, ?_, hx⟩, ?_⟩
  · rw [← hκ, hκ']
  · rintro rfl
    rw [zero_smul] at hx
    exact hβ0 hx
  · intro β' hβ' h0
    exact hβ0 (lastCoeff_eq_zero_of_primitive hc hq hu hβ' hβ h0)

end Primitive

end VerlindeSL
