import Canon.Lemmas.QuantumAffine.CategoryO.Degree
import Canon.Lemmas.QuantumAffine.CategoryO.Multiplicity
import Canon.Lemmas.QuantumAffine.CategoryO.TensorCharacter
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# A ring of ℓ-characters

A finite sum of terms `L P`, `L` an invertible ℓ-weight and `P` a series in the inverse simple
roots, records ℓ-weight dimensions; the product of the ring is the tensor product of modules.

## Main definitions

* `QuantumGroup.QuantumAffine.CategoryO.charValue`: the dimensions recorded by an element.
* `QuantumGroup.QuantumAffine.CategoryO.HasCharacter`: an element records those of a module.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.HasCharacter.tensor`: products.
* `QuantumGroup.QuantumAffine.CategoryO.hasCharacter_of_polynomial`: the simple modules of
  polynomial highest ℓ-weight.
-/

open Module TensorProduct Finset.HasAntidiagonal

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The constant ℓ-weight `q^{-β}`. -/
noncomputable def rootSeries (β : I →₀ ℕ) : I → (PowerSeries ℂ)ˣ :=
  fun i => Units.map (PowerSeries.C : ℂ →+* PowerSeries ℂ).toMonoidHom
    (rootShift C q (-fun j => (β j : ℤ)) i)

omit [DecidableEq I] in
/-- The constant ℓ-weights `q^{-β}` multiply. -/
theorem rootSeries_add (β γ : I →₀ ℕ) :
    rootSeries C q (β + γ) = rootSeries C q β * rootSeries C q γ := by
  funext i
  rw [Pi.mul_apply, rootSeries, rootSeries, rootSeries, ← map_mul, ← Pi.mul_apply, ← rootShift_add]
  congr 3
  funext j
  simp
  ring

omit [DecidableEq I] in
/-- Their weights. -/
theorem seriesWeight_rootSeries (β : I →₀ ℕ) :
    seriesWeight (rootSeries C q β) = rootShift C q (-fun j => (β j : ℤ)) :=
  funext fun i => Units.ext (by simp [seriesWeight_coe, rootSeries])

omit [DecidableEq I] in
/-- They are distinct. -/
theorem rootSeries_injective (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    Function.Injective (rootSeries C q) := fun β γ h => by
  have h' := congrArg seriesWeight h
  rw [seriesWeight_rootSeries, seriesWeight_rootSeries] at h'
  exact DFunLike.coe_injective (lowerWeight_injective hC hq 1 (by simpa [lowerWeight] using h'))

open scoped Classical in
variable (C q) in
/-- The value of the term `L P` at an ℓ-weight. -/
noncomputable def termValue (L : I → (PowerSeries ℂ)ˣ) (P : MvPowerSeries I ℕ)
    (Φ : I → (PowerSeries ℂ)ˣ) : ℕ :=
  if h : ∃ β, L * rootSeries C q β = Φ then MvPowerSeries.coeff h.choose P else 0

variable (C q) in
/-- The value of a finite sum of terms at an ℓ-weight. -/
noncomputable def charValue (f : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))
    (Φ : I → (PowerSeries ℂ)ˣ) : ℕ :=
  f.coeff.sum fun L P => termValue C q L P Φ

omit [DecidableEq I] in
/-- The value of a term above its leading ℓ-weight. -/
theorem termValue_apply (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (L : I → (PowerSeries ℂ)ˣ) (P : MvPowerSeries I ℕ) (β : I →₀ ℕ) :
    termValue C q L P (L * rootSeries C q β) = MvPowerSeries.coeff β P := by
  have h : ∃ γ, L * rootSeries C q γ = L * rootSeries C q β := ⟨β, rfl⟩
  rw [termValue, dif_pos h, rootSeries_injective hC hq (mul_left_cancel h.choose_spec)]

omit [DecidableEq I] in
/-- It vanishes elsewhere. -/
theorem termValue_eq_zero {L Φ : I → (PowerSeries ℂ)ˣ} (P : MvPowerSeries I ℕ)
    (h : ∀ β, L * rootSeries C q β ≠ Φ) : termValue C q L P Φ = 0 :=
  dif_neg (not_exists.2 h)

omit [DecidableEq I] in
/-- A term is additive in its series. -/
theorem termValue_add (L Φ : I → (PowerSeries ℂ)ˣ) (P P' : MvPowerSeries I ℕ) :
    termValue C q L (P + P') Φ = termValue C q L P Φ + termValue C q L P' Φ := by
  rw [termValue, termValue, termValue]
  split <;> simp

omit [DecidableEq I] in
/-- A zero term. -/
theorem termValue_zero (L Φ : I → (PowerSeries ℂ)ˣ) : termValue C q L 0 Φ = 0 := by
  rw [termValue]
  split <;> simp

omit [DecidableEq I] in
/-- The value of a single term. -/
theorem charValue_single (L : I → (PowerSeries ℂ)ˣ) (P : MvPowerSeries I ℕ)
    (Φ : I → (PowerSeries ℂ)ˣ) :
    charValue C q (MonoidAlgebra.single L P) Φ = termValue C q L P Φ := by
  rw [charValue, MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (termValue_zero L Φ)

omit [DecidableEq I] in
/-- The values add. -/
theorem charValue_add (f g : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))
    (Φ : I → (PowerSeries ℂ)ˣ) :
    charValue C q (f + g) Φ = charValue C q f Φ + charValue C q g Φ := by
  classical
  rw [charValue, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun L => termValue_zero L Φ) fun L => termValue_add L Φ

omit [DecidableEq I] in
/-- The value of zero. -/
theorem charValue_zero (Φ : I → (PowerSeries ℂ)ˣ) : charValue C q 0 Φ = 0 := by
  simp [charValue]

omit [DecidableEq I] in
/-- The value of a finite sum. -/
theorem charValue_sum {κ : Type*} (s : Finset κ)
    (f : κ → MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))
    (Φ : I → (PowerSeries ℂ)ˣ) :
    charValue C q (∑ m ∈ s, f m) Φ = ∑ m ∈ s, charValue C q (f m) Φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charValue_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, charValue_add, ih]

omit [DecidableEq I] in
/-- The value of a multiple. -/
theorem charValue_nsmul (n : ℕ) (f : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))
    (Φ : I → (PowerSeries ℂ)ˣ) : charValue C q (n • f) Φ = n * charValue C q f Φ := by
  induction n with
  | zero => simp [charValue_zero]
  | succ n ih => rw [succ_nsmul, charValue_add, ih, add_one_mul]

variable (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hC hq

/-- The convolution of two terms. -/
theorem finsum_termValue_mul (L L' : I → (PowerSeries ℂ)ˣ) (P P' : MvPowerSeries I ℕ)
    (Φ : I → (PowerSeries ℂ)ˣ) :
    (Function.support fun Φ₁ => termValue C q L P Φ₁ * termValue C q L' P' (Φ / Φ₁)).Finite ∧
      ∑ᶠ Φ₁, termValue C q L P Φ₁ * termValue C q L' P' (Φ / Φ₁) =
        termValue C q (L * L') (P * P') Φ := by
  classical
  by_cases h : ∃ β, L * L' * rootSeries C q β = Φ
  · obtain ⟨β, rfl⟩ := h
    have hsub : (Function.support fun Φ₁ => termValue C q L P Φ₁ *
        termValue C q L' P' (L * L' * rootSeries C q β / Φ₁)) ⊆
        ↑((antidiagonal β).image fun p => L * rootSeries C q p.1) := by
      intro Φ₁ hΦ₁
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hΦ₁
      obtain ⟨β₁, rfl⟩ : ∃ γ, L * rootSeries C q γ = Φ₁ := by
        by_contra hne
        exact h1 (termValue_eq_zero _ (not_exists.1 hne))
      obtain ⟨β₂, h'⟩ : ∃ γ, L' * rootSeries C q γ =
          L * L' * rootSeries C q β / (L * rootSeries C q β₁) := by
        by_contra hne
        exact h2 (termValue_eq_zero _ (not_exists.1 hne))
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(β₁, β₂), mem_antidiagonal.2 ?_, rfl⟩)
      refine rootSeries_injective hC hq (mul_left_cancel (a := L * L') ?_)
      rw [rootSeries_add, mul_mul_mul_comm, h', mul_div_cancel]
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image (fun p hp p' hp' hpp => ?_),
      termValue_apply hC hq, MvPowerSeries.coeff_mul]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [termValue_apply hC hq, ← mem_antidiagonal.1 hp, rootSeries_add, mul_mul_mul_comm,
        mul_div_cancel_left, termValue_apply hC hq]
    · have h1 : p.1 = p'.1 := rootSeries_injective hC hq (mul_left_cancel hpp)
      refine Prod.ext h1 (add_left_cancel (a := p.1) ?_)
      rw [mem_antidiagonal.1 hp]
      rw [h1, mem_antidiagonal.1 hp']
  · have hzero : ∀ Φ₁, termValue C q L P Φ₁ * termValue C q L' P' (Φ / Φ₁) = 0 := by
      intro Φ₁
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨β₁, hβ₁⟩ : ∃ γ, L * rootSeries C q γ = Φ₁ := by
        by_contra hne
        exact h1 (termValue_eq_zero _ (not_exists.1 hne))
      obtain ⟨β₂, hβ₂⟩ : ∃ γ, L' * rootSeries C q γ = Φ / Φ₁ := by
        by_contra hne
        exact h2 (termValue_eq_zero _ (not_exists.1 hne))
      exact h ⟨β₁ + β₂, by rw [rootSeries_add, mul_mul_mul_comm, hβ₁, hβ₂, mul_div_cancel]⟩
    rw [termValue_eq_zero _ (not_exists.1 h)]
    simp [hzero]

/-- **The product is the convolution.** -/
theorem charValue_mul (f g : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))
    (Φ : I → (PowerSeries ℂ)ˣ) :
    (Function.support fun Φ₁ => charValue C q f Φ₁ * charValue C q g (Φ / Φ₁)).Finite ∧
      ∑ᶠ Φ₁, charValue C q f Φ₁ * charValue C q g (Φ / Φ₁) = charValue C q (f * g) Φ := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp [charValue_zero]
  | add f f' hf hf' =>
    have hfin := (hf.1.union hf'.1).subset (Function.support_add
      (fun Φ₁ => charValue C q f Φ₁ * charValue C q g (Φ / Φ₁))
      (fun Φ₁ => charValue C q f' Φ₁ * charValue C q g (Φ / Φ₁)))
    simp only [charValue_add, add_mul]
    exact ⟨hfin, by rw [finsum_add_distrib hf.1 hf'.1, hf.2, hf'.2]⟩
  | single L P =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp [charValue_zero]
    | add g g' hg hg' =>
      have hfin := (hg.1.union hg'.1).subset (Function.support_add
        (fun Φ₁ => charValue C q (MonoidAlgebra.single L P) Φ₁ * charValue C q g (Φ / Φ₁))
        (fun Φ₁ => charValue C q (MonoidAlgebra.single L P) Φ₁ * charValue C q g' (Φ / Φ₁)))
      simp only [charValue_add, mul_add]
      exact ⟨hfin, by rw [finsum_add_distrib hg.1 hg'.1, hg.2, hg'.2]⟩
    | single L' P' =>
      simp only [MonoidAlgebra.single_mul_single, charValue_single]
      exact finsum_termValue_mul hC hq L L' P P' Φ

omit hC hq

/-- The element `f` records the ℓ-weight dimensions of `M`. -/
def HasCharacter (hB : BorelModes C q) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M]
    (f : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ)) : Prop :=
  ∀ Φ, lWeightDim hB M Φ = charValue C q f Φ

variable {M N T : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
  [IsScalarTower ℂ (borel C q) M] [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
  [IsScalarTower ℂ (borel C q) N] [AddCommGroup T] [Module ℂ T] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T]

/-- **The character of a tensor product is the product of the characters.** -/
theorem HasCharacter.tensor {hB : BorelModes C q} (hind : C.IsIndecomposable)
    (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {e : M ⊗[ℂ] N ≃ₗ[ℂ] T}
    (he : IsBinaryTensor C q e) (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N)
    {f g : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ)} (hf : HasCharacter hB M f)
    (hg : HasCharacter hB N g) : HasCharacter hB T (f * g) := fun Φ => by
  rw [he.lWeightDim_eq hB hC hind hq hM hN, ← (charValue_mul hC hq f g Φ).2]
  exact finsum_congr fun Φ₁ => by rw [hf, hg]

variable (C q M) in
/-- The dimensions of the weight spaces below `ω`, as a series. -/
noncomputable def weightDims (ω : I → ℂˣ) : MvPowerSeries I ℕ :=
  fun β : I →₀ ℕ => finrank ℂ (Borel.weightSpace C q M (lowerWeight C q ω β))

/-- The coefficients of `weightDims`. -/
theorem coeff_weightDims (ω : I → ℂˣ) (β : I →₀ ℕ) :
    MvPowerSeries.coeff β (weightDims C q M ω) =
      finrank ℂ (Borel.weightSpace C q M (lowerWeight C q ω β)) :=
  rfl

/-- **The character of a simple module of polynomial highest ℓ-weight.** -/
theorem hasCharacter_of_polynomial {M : Type} [AddCommGroup M] [Module ℂ M]
    [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M] (hB : BorelModes C q)
    (hC : C.IsFiniteType)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {L : I → (PowerSeries ℂ)ˣ}
    (hM : Borel.IsSimpleOfLWeight C q M (series L)) {d : I → ℕ}
    (hd : ∀ i m, d i < m → PowerSeries.coeff m (series L i) = 0) :
    HasCharacter hB M
      (MonoidAlgebra.single L (weightDims C q M (seriesWeight L))) := by
  classical
  have hs := hM.1
  obtain ⟨v, h0, hv⟩ := exists_isHighestVector hM
  have hgen : Submodule.span (borel C q) {v} = ⊤ := IsSimpleModule.span_singleton_eq_top _ h0
  set ω := seriesWeight L
  have hω : v ∈ Borel.weightSpace C q M ω :=
    hv.mem_weightSpace hB fun i => seriesWeight_coe L i
  have hwt : ∀ β : I →₀ ℕ, seriesWeight (L * rootSeries C q β) = lowerWeight C q ω β := fun β => by
    rw [seriesWeight_mul, seriesWeight_rootSeries, lowerWeight]
  have hle : ∀ β : I →₀ ℕ, Borel.weightSpace C q M (lowerWeight C q ω β) ≤
      lWeightPart hB M (series (L * rootSeries C q β)) := fun β u hu =>
    (mem_lWeightPart hB).2 ⟨fun i => by
      rw [mem_weightSpace.1 hu i, ← hwt β, seriesWeight_coe], fun i m => by
      convert mem_maxGenEigenspace_phi hB hv hω h0 hC hq hd hu i m (hB.phi_mem i m) using 2
      · rfl
      · show PowerSeries.coeff m ((L i * rootSeries C q β i : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = _
        rw [Units.val_mul, mul_comm (L i : PowerSeries ℂ)]
        exact PowerSeries.coeff_C_mul m _ _⟩
  intro Φ
  rw [charValue_single]
  by_cases h : ∃ β, L * rootSeries C q β = Φ
  · obtain ⟨β, rfl⟩ := h
    rw [termValue_apply hC hq, coeff_weightDims, lWeightDim]
    refine congrArg (fun S : Submodule ℂ M => finrank ℂ S) (le_antisymm ?_ (hle β))
    rw [← hwt β]
    exact lWeightPart_le_weightSpace hB fun i => seriesWeight_coe _ i
  · rw [termValue_eq_zero _ (not_exists.1 h), lWeightDim]
    suffices lWeightPart hB M (series Φ) = ⊥ by rw [this, finrank_bot]
    by_cases hw : Borel.weightSpace C q M (seriesWeight Φ) = ⊥
    · exact le_bot_iff.1 ((lWeightPart_le_weightSpace hB fun i => seriesWeight_coe Φ i).trans hw.le)
    obtain ⟨β, hβ⟩ := exists_eq_lowerWeight hB hq hv hω hgen hw
    set β' : I →₀ ℕ := Finsupp.equivFunOnFinite.symm β
    have hne : series (L * rootSeries C q β') ≠ series Φ := fun heq =>
      h ⟨β', funext fun i => Units.ext (congrFun heq i)⟩
    refine disjoint_self.1 (((iSupIndep_lWeightPart hB).pairwiseDisjoint hne).symm.mono_right ?_)
    refine (lWeightPart_le_weightSpace hB fun i => seriesWeight_coe Φ i).trans ?_
    rw [hβ]
    exact hle β'

end QuantumGroup.QuantumAffine.CategoryO
