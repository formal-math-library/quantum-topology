/-
Graded tops of complexes whose matrices are those of an extension up to signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.SignedChains

/-!
# Extensions up to signs

Let the matrix of a complex of free abelian groups be made of those of a subcomplex and of a
quotient, up to signs of the basis vectors.  If the quotient has no classes from a degree on, then
the subcomplex and the whole complex have the same graded tops of this degree.

## Main definitions

* `RefinedNotions.SignedNaturality.IsSignedExtension`: the matrices.

## Main results

* `RefinedNotions.SignedNaturality.IsSignedExtension.isGradedTop`: the graded tops.
-/

open Function Finsupp

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {A A' B : Type*}

/-- Up to the signs `ε` and `η` of the basis vectors and one common sign for each part, the matrix
`c'` is that of an extension of the complex of `c₂` by that of `c₁`. -/
structure IsSignedExtension (c₁ : A → A → ℤ) (c' : A' → A' → ℤ) (c₂ : B → B → ℤ) (ι : A → A')
    (κ : B → A') (ε : A → ℤˣ) (η : B → ℤˣ) : Prop where
  /-- The basis vectors of the parts. -/
  bijective : Bijective (Sum.elim ι κ)
  /-- The subcomplex. -/
  sub : ∃ u : ℤˣ, ∀ x y, c' (ι x) (ι y) = u * (ε x * ε y * c₁ x y)
  /-- The quotient. -/
  quot : ∃ u : ℤˣ, ∀ x y, c' (κ x) (κ y) = u * (η x * η y * c₂ x y)
  /-- The subcomplex is kept. -/
  eq_zero x y : c' (ι x) (κ y) = 0

variable [Finite A'] {c₁ : A → A → ℤ} {c' : A' → A' → ℤ} {c₂ : B → B → ℤ} {ι : A → A'} {κ : B → A'}
  {ε : A → ℤˣ} {η : B → ℤˣ} {M : A' → ℤ} {e : ℤ} {t : A →₀ ℤ}

/-- **Extensions up to signs** have the graded tops of the subcomplex when the quotient has no
classes from their degree on. -/
theorem IsSignedExtension.isGradedTop (h : IsSignedExtension c₁ c' c₂ ι κ ε η)
    (hM : ShiftsDegree M M (-1) (matrixMap c')) (hsq : ∀ v, matrixMap c' (matrixMap c' v) = 0)
    (ht : IsGradedTop (matrixMap c₁) (fun x => M (ι x)) e t)
    (hq : ∀ k ≥ e, ∀ z ∈ chainsOfDegree ℤ (fun x => M (κ x)) k, matrixMap c₂ z = 0 →
      z ∈ LinearMap.range (matrixMap c₂)) :
    IsGradedTop (matrixMap c') M e (signedChains ι ε t) := by
  obtain ⟨a, ha⟩ := h.sub
  obtain ⟨b, hb⟩ := h.quot
  have hι : Injective ι := fun x y hxy => Sum.inl_injective (h.bijective.1 (a₁ := .inl x)
    (a₂ := .inl y) hxy)
  have hκ : Injective κ := fun x y hxy => Sum.inr_injective (h.bijective.1 (a₁ := .inr x)
    (a₂ := .inr y) hxy)
  have hne : ∀ x y, ι x ≠ κ y := fun x y hxy => Sum.inl_ne_inr (h.bijective.1 (a₁ := .inl x)
    (a₂ := .inr y) hxy)
  have : Finite A := .of_injective ι hι
  have : Finite B := .of_injective κ hκ
  have hext : ∀ {v w : A' →₀ ℤ}, (∀ x, v (ι x) = w (ι x)) → (∀ y, v (κ y) = w (κ y)) → v = w :=
    fun h₁ h₂ => Finsupp.ext fun x' => by
      obtain ⟨x | y, rfl⟩ := h.bijective.2 x'
      exacts [h₁ x, h₂ y]
  -- the projection to the quotient
  let ψ : (A' →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ) := signedChains id η ∘ₗ lcomapDomain κ hκ
  have hψ : ∀ v y, ψ v y = v (κ y) * η y := fun v y =>
    signedChains_apply injective_id η (lcomapDomain κ hκ v) y
  have hφκ : ∀ s y, signedChains ι ε s (κ y) = 0 := fun s y =>
    signedChains_apply_of_notMem (fun x => hne x y) ε s
  refine (ht.smul a).map_of_exact (ψ := ψ) (M'' := fun x => M (κ x)) (d'' := (b : ℤ) • matrixMap c₂)
    (fun x => ?_) (fun v => ?_) hM hsq (fun s t hst => Finsupp.ext fun x => ?_)
    (fun v => ⟨fun hv => ?_, ?_⟩) (fun z => ?_) (fun s => ?_) (fun v => ?_) fun k hk z hz hz0 => ?_
  · rw [signedChains_single]
    exact single_mem_supported ℤ _ (add_zero _).symm
  · refine (mem_supported' _ _).2 fun y hy => ?_
    rw [hψ, single_eq_of_ne, zero_mul]
    rintro rfl
    exact hy (add_zero _).symm
  · have := DFunLike.congr_fun hst (ι x)
    rw [signedChains_apply hι, signedChains_apply hι] at this
    exact (ε x).isUnit.mul_right_cancel this
  · refine ⟨equivFunOnFinite.symm fun x => v (ι x) * ε x, hext (fun x => ?_) fun y => ?_⟩
    · rw [signedChains_apply hι, equivFunOnFinite_symm_apply_apply, mul_assoc,
        Int.units_coe_mul_self, mul_one]
    · have := DFunLike.congr_fun hv y
      rw [hψ] at this
      rw [hφκ]
      exact ((mul_eq_zero.1 this).resolve_right (η y).ne_zero).symm
  · rintro ⟨s, rfl⟩
    refine Finsupp.ext fun y => ?_
    rw [hψ, hφκ, zero_mul, Finsupp.zero_apply]
  · refine ⟨signedChains κ η z, Finsupp.ext fun y => ?_⟩
    rw [hψ, signedChains_apply hκ, mul_assoc, Int.units_coe_mul_self, mul_one]
  · induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | single x r =>
      refine hext (fun y => ?_) fun y => ?_
      · rw [signedChains_single, matrixMap_single_apply, ha, signedChains_apply hι,
          LinearMap.smul_apply, Finsupp.smul_apply, matrixMap_single_apply, smul_eq_mul]
        linear_combination r * a * ε y * c₁ x y * Int.units_coe_mul_self (ε x)
      · rw [signedChains_single, matrixMap_single_apply, h.eq_zero, mul_zero, hφκ]
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | single v r =>
      refine Finsupp.ext fun y => ?_
      rw [hψ, matrixMap_single_apply]
      obtain ⟨x | x, rfl⟩ := h.bijective.2 v
      · have : ψ (single (ι x) r) = 0 := Finsupp.ext fun z => by
          rw [hψ, single_eq_of_ne (hne x z).symm, zero_mul, Finsupp.zero_apply]
        rw [Sum.elim_inl, this, map_zero, h.eq_zero, mul_zero, zero_mul, Finsupp.zero_apply]
      · have : ψ (single (κ x) r) = single x (r * η x) := Finsupp.ext fun z => by
          classical
          rw [hψ, single_apply, single_apply, hκ.eq_iff]
          split_ifs with hz
          · rw [hz]
          · rw [zero_mul]
        rw [Sum.elim_inr, this, LinearMap.smul_apply, Finsupp.smul_apply, matrixMap_single_apply,
          smul_eq_mul, hb]
        linear_combination r * b * η x * c₂ x y * Int.units_coe_mul_self (η y)
  · obtain ⟨w, hw⟩ := hq k hk z hz ((b.isUnit.smul_eq_zero (x := matrixMap c₂ z)).1 hz0)
    exact ⟨(b : ℤ) • w, by
      rw [LinearMap.smul_apply, map_smul, hw, smul_smul, Int.units_coe_mul_self, one_smul]⟩

end RefinedNotions.SignedNaturality
