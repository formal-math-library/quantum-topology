/-
Chains on other basis vectors, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.GradedTops

/-!
# Chains with signs

When the matrices of two complexes of free abelian groups agree up to signs of the basis vectors,
the graded tops of the one are those of the other with these signs.  When the matrices of two
products agree up to such signs, so do the products of chains.

## Main definitions

* `RefinedNotions.SignedNaturality.signedChains ι ε`: chains on other basis vectors, with signs.

## Main results

* `RefinedNotions.SignedNaturality.IsGradedTop.signedChains`: graded tops.
* `RefinedNotions.SignedNaturality.productMap_signedChains`: products.
-/

open Function Finsupp

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {A A' B B' C C' : Type*}

/-- The chains on the basis vectors `ι x`, with the signs `ε x`. -/
def signedChains (ι : A → A') (ε : A → ℤˣ) : (A →₀ ℤ) →ₗ[ℤ] (A' →₀ ℤ) :=
  linearCombination ℤ fun x => single (ι x) (ε x : ℤ)

/-- Basis vectors. -/
theorem signedChains_single (ι : A → A') (ε : A → ℤˣ) (x : A) (r : ℤ) :
    signedChains ι ε (single x r) = single (ι x) (r * ε x) := by
  rw [signedChains, linearCombination_single, smul_single, smul_eq_mul]

/-- The coefficients. -/
theorem signedChains_apply {ι : A → A'} (hι : Injective ι) (ε : A → ℤˣ) (s : A →₀ ℤ) (x : A) :
    signedChains ι ε s (ι x) = s x * ε x := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hs, ht, add_mul]
  | single y r =>
    classical
    rw [signedChains_single, single_apply, single_apply, hι.eq_iff]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]

/-- The other coefficients. -/
theorem signedChains_apply_of_notMem {ι : A → A'} {v : A'} (hv : ∀ x, ι x ≠ v) (ε : A → ℤˣ)
    (s : A →₀ ℤ) : signedChains ι ε s v = 0 := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, Finsupp.add_apply, hs, ht, add_zero]
  | single y r => rw [signedChains_single, single_eq_of_ne' (hv y)]

/-- **Graded tops with signs.** -/
theorem IsGradedTop.signedChains [Finite A'] {c : A → A → ℤ} {c' : A' → A' → ℤ} {ι : A → A'}
    {ε : A → ℤˣ} {M : A' → ℤ} {e : ℤ} {t : A →₀ ℤ} (hι : Bijective ι)
    (h : ∃ u : ℤˣ, ∀ x y, c' (ι x) (ι y) = u * (ε x * ε y * c x y))
    (ht : IsGradedTop (matrixMap c) (fun x => M (ι x)) e t) :
    IsGradedTop (matrixMap c') M e (signedChains ι ε t) := by
  obtain ⟨u, hu⟩ := h
  have : Finite A := .of_injective ι hι.1
  have hφ : Bijective (SignedNaturality.signedChains ι ε) := by
    refine ⟨fun s s' hs => Finsupp.ext fun x => ?_, fun v => ⟨equivFunOnFinite.symm fun x =>
      v (ι x) * ε x, Finsupp.ext fun y => ?_⟩⟩
    · have := DFunLike.congr_fun hs (ι x)
      rw [signedChains_apply hι.1, signedChains_apply hι.1] at this
      exact (ε x).isUnit.mul_right_cancel this
    · obtain ⟨x, rfl⟩ := hι.2 y
      rw [signedChains_apply hι.1, equivFunOnFinite_symm_apply_apply, mul_assoc,
        Int.units_coe_mul_self, mul_one]
  have hd : ∀ s, matrixMap c' (SignedNaturality.signedChains ι ε s) =
      SignedNaturality.signedChains ι ε (((u : ℤ) • matrixMap c) s) := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | single x r =>
      refine Finsupp.ext fun y => ?_
      obtain ⟨y, rfl⟩ := hι.2 y
      rw [signedChains_single, matrixMap_single_apply, hu, signedChains_apply hι.1,
        LinearMap.smul_apply, Finsupp.smul_apply, matrixMap_single_apply, smul_eq_mul]
      linear_combination r * u * ε y * c x y * Int.units_coe_mul_self (ε x)
  have hM : ∀ k s, SignedNaturality.signedChains ι ε s ∈ chainsOfDegree ℤ M k ↔
      s ∈ chainsOfDegree ℤ (fun x => M (ι x)) k := fun k s => by
    rw [mem_supported', mem_supported']
    refine hι.2.forall.trans (forall_congr' fun x => imp_congr_right fun _ => ?_)
    rw [signedChains_apply hι.1, mul_eq_zero, or_iff_left (ε x).ne_zero]
  have ht' := ht.smul u
  refine ⟨ht'.isFreeTop.map hφ hd (hM e), fun {k} hk s hs hs0 => ?_⟩
  obtain ⟨s, rfl⟩ := hφ.2 s
  obtain ⟨w, rfl⟩ := ht'.mem_range hk ((hM k s).1 hs) (hφ.1 (by rw [← hd, hs0, map_zero]))
  exact ⟨_, hd w⟩

section Product

variable [Finite C'] {c : A → B → C → ℤ} {c' : A' → B' → C' → ℤ} {ι₁ : A → A'} {ι₂ : B → B'}
  {ι₃ : C → C'} {ε₁ : A → ℤˣ} {ε₂ : B → ℤˣ} {ε₃ : C → ℤˣ} {κ : ℤˣ}

/-- The coefficients of products of chains with signs. -/
theorem productMap_signedChains_apply [Finite C]
    (h : ∀ x y v, c' (ι₁ x) (ι₂ y) (ι₃ v) = κ * (ε₁ x * ε₂ y * ε₃ v) * c x y v) (s : A →₀ ℤ)
    (t : B →₀ ℤ) (v : C) : productMap c' (signedChains ι₁ ε₁ s) (signedChains ι₂ ε₂ t) (ι₃ v) =
      κ * ε₃ v * productMap c s t v := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hs, hs', mul_add]
  | single x r =>
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, Finsupp.add_apply, ht, ht', mul_add]
    | single y q =>
      rw [signedChains_single, signedChains_single, productMap_single, productMap_single,
        LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply, matrixMap_single_apply, h,
        Finsupp.smul_apply, matrixMap_single_apply]
      simp only [smul_eq_mul]
      linear_combination r * q * κ * ε₃ v * c x y v *
        (ε₁ x * ε₁ x * Int.units_coe_mul_self (ε₂ y) + Int.units_coe_mul_self (ε₁ x))

/-- **Products of chains with signs.** -/
theorem productMap_signedChains (hι : Bijective ι₃)
    (h : ∀ x y v, c' (ι₁ x) (ι₂ y) (ι₃ v) = κ * (ε₁ x * ε₂ y * ε₃ v) * c x y v) (s : A →₀ ℤ)
    (t : B →₀ ℤ) : productMap c' (signedChains ι₁ ε₁ s) (signedChains ι₂ ε₂ t) =
      κ • signedChains ι₃ ε₃ (productMap c s t) := by
  have : Finite C := .of_injective ι₃ hι.1
  refine Finsupp.ext fun v' => ?_
  obtain ⟨v, rfl⟩ := hι.2 v'
  rw [productMap_signedChains_apply h, Units.smul_def, Finsupp.smul_apply, signedChains_apply hι.1,
    smul_eq_mul]
  ring

end Product

end RefinedNotions.SignedNaturality
