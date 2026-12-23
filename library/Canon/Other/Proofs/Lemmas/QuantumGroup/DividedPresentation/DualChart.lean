import Canon.Other.Proofs.Lemmas.Algebra.Laurent.ChartsBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.RankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Dual

/-!
# The second chart on Laurent functionals

A linear map `f` from the algebra on divided powers to Laurent polynomials in `t` is a Laurent
polynomial with coefficients in functionals, or a limit of such. For a colour `i` and a highest
weight `l` the passage to the second chart, `t ^ h * exp (-(1 / t) e_i)`, sends `f` to the map whose
value at `u` of weight `μ` is `∑ (-1) ^ k t ^ (-μ - k) f (e_i ^ (k) u)`.

## Main definitions

* `Canon.DividedPresentation.LaurentDual C R`: the maps, a ring by convolution.
* `Canon.DividedPresentation.constDual`: a functional as a constant Laurent functional.
* `Canon.DividedPresentation.valuesBelow`: a bound on the exponents of the values.
* `Canon.DividedPresentation.laurentDualSpan N S`: finite sums with exponents in `S`, coefficients
  in `N`.
* `Canon.DividedPresentation.dualChart`: the second chart, linear over the Laurent polynomials.
* `Canon.DividedPresentation.chartSectionsDual`: what is regular on both charts.

## Main statements

* `Canon.DividedPresentation.dualChart_apply`: its value on a weight piece.
* `Canon.DividedPresentation.mul_mem_valuesBelow`: bounds add under convolution.
* `Canon.DividedPresentation.dualChart_mul`: it is multiplicative, adding the weights.
* `Canon.DividedPresentation.laurentDualSpan_le_map_dualChart`: it is onto the span of any pieces
  stable under raising.
* `Canon.DividedPresentation.constDual_mem_span_chartSectionsDual`: the sections generate.
-/

noncomputable section

open Finset TensorProduct LaurentPolynomial WithConv

namespace Canon

variable {I : Type*} (C : GeneralizedCartanMatrix I) (R : Type*) [CommRing R]

namespace DividedPresentation

/-- The Laurent functionals, with convolution. -/
abbrev LaurentDual : Type _ := WithConv (DividedPresentation C R →ₗ[R] R[T;T⁻¹])

instance : IsScalarTower R R[T;T⁻¹] (LaurentDual C R) :=
  ⟨fun r a f => WithConv.ext (LinearMap.ext fun u => smul_assoc r a (f u))⟩

/-- A functional as a Laurent functional with constant values. -/
def constDual : WithConv (DividedPresentation C R →ₗ[R] R) →ₐ[R] LaurentDual C R :=
  AlgHom.ofLinearMap
    { toFun f := toConv ((Algebra.linearMap R R[T;T⁻¹]) ∘ₗ f.ofConv)
      map_add' f g := by ext; simp
      map_smul' a f := by
        refine WithConv.ext (LinearMap.ext fun u => ?_)
        exact map_smul (Algebra.linearMap R R[T;T⁻¹]) a (f u) }
    (by ext; simp) fun f g => by
      refine WithConv.ext ?_
      exact LinearMap.algHom_comp_convMul_distrib (Algebra.ofId R R[T;T⁻¹]) f g

/-- The Laurent functionals whose values have exponents at most `D`. -/
def valuesBelow (D : ℤ) : Submodule R (LaurentDual C R) where
  carrier := {f | ∀ u, f u ∈ laurentBelow (⊤ : Submodule R R) D}
  add_mem' hf hg u := add_mem (hf u) (hg u)
  zero_mem' _ := zero_mem _
  smul_mem' r _ hf u := Submodule.smul_mem _ r (hf u)

/-- The span of the `t ^ a • ξ` with `a` in `S` and `ξ` in `N`, as Laurent functionals. -/
def laurentDualSpan (N : Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))) (S : Set ℤ) :
    Submodule R (LaurentDual C R) :=
  Submodule.span R (Set.image2 (fun a ξ => (T a : R[T;T⁻¹]) • constDual C R ξ) S N)

/-- The operator of the second chart on the values at the weight piece `ν`. -/
def chartPiece (l : I → ℤ) (i : I) (ν : I →₀ ℕ) :
    LaurentDual C R →ₗ[R[T;T⁻¹]] DividedPresentation C R →ₗ[R] R[T;T⁻¹] where
  toFun f := ∑ k ∈ range (ν i + 1), ((-1 : ℤ) ^ k • T (-stringWeight C l i ν - k) : R[T;T⁻¹]) •
    (f.ofConv ∘ₗ raising l i k)
  map_add' f g := by simp [LinearMap.add_comp, sum_add_distrib]
  map_smul' a f := by
    simp only [ofConv_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun k _ => smul_comm _ _ _

/-- The second chart, `t ^ h * exp (-(1 / t) e_i)`, on Laurent functionals. -/
def dualChart (l : I → ℤ) (i : I) : LaurentDual C R →ₗ[R[T;T⁻¹]] LaurentDual C R where
  toFun f := toConv ((Finsupp.lsum R fun ν => chartPiece C R l i ν f) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ (grade C R).toLinearMap)
  map_add' f g := by
    ext u
    simp [Finsupp.sum_add]
  map_smul' a f := by
    ext u
    simp [Finsupp.mul_sum]

variable {C R}

@[simp] lemma constDual_apply (f : WithConv (DividedPresentation C R →ₗ[R] R))
    (u : DividedPresentation C R) : constDual C R f u = LaurentPolynomial.C (f u) :=
  rfl

/-- The second chart on a weight piece. -/
theorem dualChart_apply (l : I → ℤ) (i : I) {ν : I →₀ ℕ} {u : DividedPresentation C R}
    (hu : u ∈ weightPiece C R ν) (f : LaurentDual C R) :
    dualChart C R l i f u = ∑ k ∈ range (ν i + 1),
      (-1 : ℤ) ^ k • (T (-stringWeight C l i ν - k) * f (raising l i k u)) := by
  simp [dualChart, chartPiece, mem_weightPiece_iff.1 hu]
  exact sum_congr rfl fun k _ => by ring

/-- Bounds of the exponents add under convolution. -/
theorem mul_mem_valuesBelow {f g : LaurentDual C R} {a b : ℤ} (hf : f ∈ valuesBelow C R a)
    (hg : g ∈ valuesBelow C R b) : f * g ∈ valuesBelow C R (a + b) := fun u => by
  rw [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := R) u using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' =>
    simpa using laurentBelow_mono le_top le_rfl
      (laurentBelow_mul_le a b (Submodule.mul_mem_mul (hf v) (hg v')))
  | add v v' hv hv' => simpa using add_mem hv hv'

lemma T_smul_constDual_mem_laurentDualSpan
    {N : Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))} {S : Set ℤ} {a : ℤ}
    (ha : a ∈ S) {ξ : WithConv (DividedPresentation C R →ₗ[R] R)} (hξ : ξ ∈ N) :
    (T a : R[T;T⁻¹]) • constDual C R ξ ∈ laurentDualSpan C R N S :=
  Submodule.subset_span ⟨a, ha, ξ, hξ, rfl⟩

/-- Spans over a sum of pieces are spanned by the single terms of the pieces. -/
lemma laurentDualSpan_iSup_le {ι : Type*}
    {N : ι → Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))} {S : Set ℤ}
    {P : Submodule R (LaurentDual C R)}
    (h : ∀ ν, ∀ a ∈ S, ∀ ξ ∈ N ν, (T a : R[T;T⁻¹]) • constDual C R ξ ∈ P) :
    laurentDualSpan C R (⨆ ν, N ν) S ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, ξ, hξ, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun ξ => (T a : R[T;T⁻¹]) • constDual C R ξ ∈ P) hξ
    (fun ν ξ hξ => h ν a ha ξ hξ) (by simp) fun ξ η hξ hη => ?_
  rw [map_add, smul_add]
  exact add_mem hξ hη

/-- Shifting the exponents. -/
lemma T_smul_mem_laurentDualSpan {N : Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))}
    {S S' : Set ℤ} {b : ℤ} (h : ∀ a ∈ S, b + a ∈ S') {f : LaurentDual C R}
    (hf : f ∈ laurentDualSpan C R N S) :
    (T b : R[T;T⁻¹]) • f ∈ laurentDualSpan C R N S' := by
  refine (Submodule.span_le.2 ?_ : laurentDualSpan C R N S ≤ (laurentDualSpan C R N S').comap
    ((LinearMap.lsmul R[T;T⁻¹] (LaurentDual C R) (T b)).restrictScalars R)) hf
  rintro _ ⟨a, ha, ξ, hξ, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply,
    LinearMap.lsmul_apply, smul_smul, ← T_add]
  exact T_smul_constDual_mem_laurentDualSpan (h a ha) hξ

/-- Products of spans. -/
lemma mul_mem_laurentDualSpan {ι κ : Type*}
    {N : ι → Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))}
    {M : κ → Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))}
    {P : Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))} {S₁ S₂ S : Set ℤ}
    (hS : ∀ a ∈ S₁, ∀ b ∈ S₂, a + b ∈ S) (h : ∀ μ ν, ∀ ξ ∈ N μ, ∀ η ∈ M ν, ξ * η ∈ P)
    {f g : LaurentDual C R} (hf : f ∈ laurentDualSpan C R (⨆ μ, N μ) S₁)
    (hg : g ∈ laurentDualSpan C R (⨆ ν, M ν) S₂) : f * g ∈ laurentDualSpan C R P S := by
  refine (laurentDualSpan_iSup_le fun μ a ha ξ hξ => ?_ : laurentDualSpan C R (⨆ μ, N μ) S₁ ≤
    (laurentDualSpan C R P S).comap (LinearMap.mulRight R g)) hf
  refine (laurentDualSpan_iSup_le fun ν b hb η hη => ?_ : laurentDualSpan C R (⨆ ν, M ν) S₂ ≤
    (laurentDualSpan C R P S).comap (LinearMap.mulLeft R ((T a : R[T;T⁻¹]) • constDual C R ξ))) hg
  simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, smul_mul_smul_comm, ← T_add, ← map_mul]
  exact T_smul_constDual_mem_laurentDualSpan (hS a ha b hb) (h μ ν ξ hξ η hη)

lemma mem_valuesBelow_mono {f : LaurentDual C R} {a b : ℤ} (h : a ≤ b)
    (hf : f ∈ valuesBelow C R a) : f ∈ valuesBelow C R b := fun u =>
  laurentBelow_mono le_rfl h (hf u)

/-- A shift moves the bound. -/
lemma T_smul_mem_valuesBelow {f : LaurentDual C R} {D : ℤ} (b : ℤ)
    (hf : f ∈ valuesBelow C R D) : (T b : R[T;T⁻¹]) • f ∈ valuesBelow C R (b + D) := fun u => by
  have h := laurentBelow_mul_le (V := (⊤ : Submodule R R)) (W := ⊤) b D
    (Submodule.mul_mem_mul (C_mul_T_mem_laurentBelow (Submodule.mem_top (x := (1 : R))) le_rfl)
      (hf u))
  simpa using laurentBelow_mono le_top le_rfl h

lemma constDual_mem_valuesBelow (ξ : WithConv (DividedPresentation C R →ₗ[R] R)) :
    constDual C R ξ ∈ valuesBelow C R 0 := fun u => by
  rw [constDual_apply]
  simpa using C_mul_T_mem_laurentBelow (Submodule.mem_top (x := ξ u)) (le_refl (0 : ℤ))

lemma stringWeight_add_single (l : I → ℤ) (i : I) (ν : I →₀ ℕ) (k : ℕ) :
    stringWeight C l i (ν + Finsupp.single i k) = stringWeight C l i ν - 2 * k := by
  rw [stringWeight, stringWeight, Finsupp.sum_add_index' (fun _ => by simp)
    fun _ b c => by push_cast; ring, Finsupp.sum_single_index (by simp), C.a_self]
  ring

section chart

variable {l : I → ℕ} {i : I} {ν : I →₀ ℕ} {ξ : WithConv (DividedPresentation C R →ₗ[R] R)}

/-- Raising beyond the string of a functional kills it. -/
lemma pullback_raising_eq_zero (hξ : ξ ∈ dualPiece C R R l ν) {k : ℕ}
    (hk : stringWeight C (fun j => (l j : ℤ)) i ν + ν i < k) :
    pullback (raising (fun j => (l j : ℤ)) i k) ξ = 0 := by
  have h := pullback_raising_mem_dualPiece hξ i k
  rw [dualPiece_eq_bot (i := i) (by
    rw [stringWeight_add_single, Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    omega)] at h
  exact h

/-- The second chart of a constant functional of weight `μ`: the terms are
`(-1) ^ k t ^ (k - μ) ξ ∘ e ^ (k)`. -/
theorem dualChart_constDual (hξ : ξ ∈ dualPiece C R R l ν) {N : ℕ}
    (hN : stringWeight C (fun j => (l j : ℤ)) i ν + ν i < N) :
    dualChart C R (fun j => (l j : ℤ)) i (constDual C R ξ) = ∑ k ∈ range N,
      (-1 : ℤ) ^ k • ((T (k - stringWeight C (fun j => (l j : ℤ)) i ν) : R[T;T⁻¹]) •
        constDual C R (pullback (raising (fun j => (l j : ℤ)) i k) ξ)) := by
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  induction u using induction_weightPiece with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | piece κ u hu =>
    simp only [dualChart_apply _ i hu, WithConv.ofConv_sum, LinearMap.sum_apply, ofConv_smul,
      LinearMap.smul_apply, constDual_apply, pullback_apply, smul_eq_mul]
    refine (sum_subset (range_subset_range.2 (Nat.le_add_right _ N)) fun k _ hk => ?_).trans
      ((sum_congr rfl fun k _ => ?_).trans
        (sum_subset (range_subset_range.2 (Nat.le_add_left N (κ i + 1))) fun k _ hk => ?_).symm)
    · rw [raising_eq_zero_of_lt _ (by simpa [Nat.lt_succ_iff] using hk) hu]
      simp
    · by_cases hk : k ≤ κ i
      · by_cases he : κ - Finsupp.single i k = ν
        · have hκ : κ = ν + Finsupp.single i k := by
            rw [← he, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hk)]
          rw [hκ, stringWeight_add_single, show
            -(stringWeight C (fun j => (l j : ℤ)) i ν - 2 * k) - k =
              (k : ℤ) - stringWeight C (fun j => (l j : ℤ)) i ν by ring]
        · rw [hξ.2 _ he _ (raising_mem_weightPiece _
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hk)) hu)]
          simp
      · rw [raising_eq_zero_of_lt _ (not_le.1 hk) hu]
        simp
    · rw [← pullback_apply, pullback_raising_eq_zero hξ (k := k) (by
        have := mem_range.not.1 hk; omega)]
      simp

/-- A single term gains at most the exponent of `i` in its weight. -/
theorem dualChart_T_smul_mem_valuesBelow (hξ : ξ ∈ dualPiece C R R l ν) (a : ℤ) :
    dualChart C R (fun j => (l j : ℤ)) i ((T a : R[T;T⁻¹]) • constDual C R ξ) ∈
      valuesBelow C R (a + ν i) := by
  rw [map_smul, dualChart_constDual hξ
    (N := (stringWeight C (fun j => (l j : ℤ)) i ν + ν i + 1).toNat) (by omega), smul_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  have := mem_range.1 hk
  rw [smul_comm, smul_smul, ← T_add]
  exact zsmul_mem (mem_valuesBelow_mono (by omega)
    (T_smul_mem_valuesBelow _ (constDual_mem_valuesBelow _))) _

variable {m : I → ℕ} {μ : I →₀ ℕ} {η : WithConv (DividedPresentation C R →ₗ[R] R)}

/-- The chart is multiplicative on constants. -/
lemma dualChart_constDual_mul (hξ : ξ ∈ dualPiece C R R l ν) (hη : η ∈ dualPiece C R R m μ) :
    dualChart C R (fun j => (((l + m) j : ℕ) : ℤ)) i (constDual C R ξ * constDual C R η) =
      dualChart C R (fun j => (l j : ℤ)) i (constDual C R ξ) *
        dualChart C R (fun j => (m j : ℤ)) i (constDual C R η) := by
  have hlm : (fun j => (((l + m) j : ℕ) : ℤ)) =
      (fun j => (l j : ℤ)) + fun j => (m j : ℤ) := by ext; simp
  obtain ⟨A, hA⟩ : ∃ A : ℕ, stringWeight C (fun j => (l j : ℤ)) i ν + ν i < A :=
    ⟨(stringWeight C (fun j => (l j : ℤ)) i ν + ν i + 1).toNat, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, stringWeight C (fun j => (m j : ℤ)) i μ + μ i < B :=
    ⟨(stringWeight C (fun j => (m j : ℤ)) i μ + μ i + 1).toNat, by omega⟩
  have hw : stringWeight C (fun j => (((l + m) j : ℕ) : ℤ)) i (ν + μ) =
      stringWeight C (fun j => (l j : ℤ)) i ν + stringWeight C (fun j => (m j : ℤ)) i μ := by
    rw [hlm, stringWeight_add_add]
  rw [← map_mul, dualChart_constDual (mul_mem_dualPiece hξ hη) (N := A + B)
      (by rw [hw, Finsupp.add_apply]; push_cast; omega),
    dualChart_constDual hξ (N := A + B) (by omega),
    dualChart_constDual hη (N := A + B) (by omega), sum_mul_sum, hw, hlm]
  simp only [pullback_raising_mul, map_sum, map_mul, smul_sum]
  rw [← sum_product', sum_sigma']
  refine sum_bij_ne_zero (fun x _ _ => (x.2.1, x.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, a, b⟩ h -
    simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at h
    simp only [mem_product, mem_range]
    omega
  · rintro ⟨k, a, b⟩ h - ⟨k', a', b'⟩ h' - e
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain rfl : k = k' := by omega
    rfl
  · rintro ⟨a, b⟩ - hne
    have hab : a + b < A + B := by
      by_contra h
      refine hne ?_
      rcases le_or_gt A a with ha | ha
      · rw [pullback_raising_eq_zero hξ (k := a) (by omega)]
        simp
      · rw [pullback_raising_eq_zero hη (k := b) (by omega)]
        simp
    refine ⟨⟨a + b, a, b⟩, by simp [hab], ?_, rfl⟩
    rw [smul_mul_smul_comm, ← pow_add, smul_mul_smul_comm, ← T_add] at hne
    convert hne using 4
    push_cast
    ring_nf
  · rintro ⟨k, a, b⟩ h -
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rw [smul_mul_smul_comm, ← pow_add, smul_mul_smul_comm, ← T_add]
    congr 3
    push_cast
    ring_nf

end chart

/-- The chart is multiplicative, adding the highest weights. -/
theorem dualChart_mul {l m : I → ℕ} (i : I) {S S' : Set ℤ} {f g : LaurentDual C R}
    (hf : f ∈ laurentDualSpan C R (⨆ ν, dualPiece C R R l ν) S)
    (hg : g ∈ laurentDualSpan C R (⨆ ν, dualPiece C R R m ν) S') :
    dualChart C R (fun j => (((l + m) j : ℕ) : ℤ)) i (f * g) =
      dualChart C R (fun j => (l j : ℤ)) i f * dualChart C R (fun j => (m j : ℤ)) i g := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f f' _ _ hf hf' => simp only [add_mul, map_add, hf, hf']
  | smul r f _ hf => simp only [smul_mul_assoc, LinearMap.map_smul_of_tower, hf]
  | mem f hf =>
    obtain ⟨a, -, ξ, hξ, rfl⟩ := hf
    refine Submodule.iSup_induction _
      (motive := fun ξ => dualChart C R (fun j => (((l + m) j : ℕ) : ℤ)) i
        ((T a : R[T;T⁻¹]) • constDual C R ξ * g) = dualChart C R (fun j => (l j : ℤ)) i
          ((T a : R[T;T⁻¹]) • constDual C R ξ) * dualChart C R (fun j => (m j : ℤ)) i g) hξ
      (fun ν ξ hξ => ?_) (by simp) fun ξ ξ' h h' => by
        simp only [map_add, smul_add, add_mul, h, h']
    induction hg using Submodule.span_induction with
    | zero => simp
    | add g g' _ _ hg hg' => simp only [mul_add, map_add, hg, hg']
    | smul r g _ hg => simp only [mul_smul_comm, LinearMap.map_smul_of_tower, hg]
    | mem g hg =>
      obtain ⟨b, -, η, hη, rfl⟩ := hg
      refine Submodule.iSup_induction _
        (motive := fun η => dualChart C R (fun j => (((l + m) j : ℕ) : ℤ)) i
          ((T a : R[T;T⁻¹]) • constDual C R ξ * (T b : R[T;T⁻¹]) • constDual C R η) =
            dualChart C R (fun j => (l j : ℤ)) i ((T a : R[T;T⁻¹]) • constDual C R ξ) *
              dualChart C R (fun j => (m j : ℤ)) i ((T b : R[T;T⁻¹]) • constDual C R η)) hη
        (fun μ η hη => ?_) (by simp) fun η η' h h' => by
          simp only [map_add, smul_add, mul_add, h, h']
      rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, dualChart_constDual_mul hξ hη,
        smul_mul_smul_comm]

/-- The chart is onto the span of any pieces that are stable under raising. -/
theorem laurentDualSpan_le_map_dualChart {l : I → ℕ} {i : I}
    {N : (I →₀ ℕ) → Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))}
    (hN : ∀ ν, N ν ≤ dualPiece C R R l ν)
    (hraise : ∀ ν k, ∀ ξ ∈ N ν, pullback (raising (fun j => (l j : ℤ)) i k) ξ ∈
      N (ν + Finsupp.single i k)) :
    laurentDualSpan C R (⨆ ν, N ν) Set.univ ≤
      (laurentDualSpan C R (⨆ ν, N ν) Set.univ).map
        ((dualChart C R (fun j => (l j : ℤ)) i).restrictScalars R) := by
  set φ := (dualChart C R (fun j => (l j : ℤ)) i).restrictScalars R with hφ
  suffices H : ∀ (d : ℕ) (ν : I →₀ ℕ), stringWeight C (fun j => (l j : ℤ)) i ν + ν i < d →
      ∀ (a : ℤ), ∀ ξ ∈ N ν, (T a : R[T;T⁻¹]) • constDual C R ξ ∈
        (laurentDualSpan C R (⨆ ν, N ν) Set.univ).map φ from
    laurentDualSpan_iSup_le fun ν a _ ξ hξ =>
      H (stringWeight C (fun j => (l j : ℤ)) i ν + ν i + 1).toNat ν (by omega) a ξ hξ
  intro d
  induction d with
  | zero =>
    intro ν hν a ξ hξ
    have h0 := hN ν hξ
    rw [dualPiece_eq_bot (i := i) (by simpa using hν)] at h0
    rw [(Submodule.mem_bot R).1 h0]
    simp
  | succ d ih =>
    intro ν hν a ξ hξ
    set μ := stringWeight C (fun j => (l j : ℤ)) i ν with hμ
    have h := dualChart_constDual (hN ν hξ) (N := d + 1 + 1) (i := i) (by push_cast at hν ⊢; omega)
    rw [sum_range_succ', ← hμ] at h
    have h0 : pullback (raising (fun j => (l j : ℤ)) i 0) ξ = ξ := by
      refine WithConv.ext (LinearMap.ext fun u => ?_)
      rw [pullback_apply, raising_zero]
    rw [pow_zero, one_smul, h0, Nat.cast_zero, zero_sub] at h
    have himg : (T a : R[T;T⁻¹]) • constDual C R ξ = φ ((T (a + μ) : R[T;T⁻¹]) • constDual C R ξ) -
        (T (a + μ) : R[T;T⁻¹]) • ∑ k ∈ range (d + 1), (-1 : ℤ) ^ (k + 1) •
          ((T (((k + 1 : ℕ) : ℤ) - μ) : R[T;T⁻¹]) •
            constDual C R (pullback (raising (fun j => (l j : ℤ)) i (k + 1)) ξ)) := by
      rw [hφ, LinearMap.restrictScalars_apply, map_smul, h, smul_add, add_sub_cancel_left,
        smul_smul, ← T_add, add_neg_cancel_right]
    rw [himg]
    refine sub_mem (Submodule.mem_map_of_mem (T_smul_constDual_mem_laurentDualSpan (Set.mem_univ _)
      (Submodule.mem_iSup_of_mem ν hξ))) ?_
    rw [smul_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [smul_comm, smul_smul, ← T_add]
    refine zsmul_mem (ih _ ?_ _ _ (hraise ν _ ξ hξ)) _
    rw [stringWeight_add_single, Finsupp.add_apply, Finsupp.single_eq_same, ← hμ]
    push_cast at hν ⊢
    omega

variable (C R) in
/-- The Laurent functionals on the integrable quotient that are regular on both charts. -/
def chartSectionsDual (l : I → ℕ) (i : I) : Submodule R (LaurentDual C R) :=
  laurentDualSpan C R (⨆ ν, dualPiece C R R l ν) {a | 0 ≤ a} ⊓
    (valuesBelow C R 0).comap ((dualChart C R (fun j => (l j : ℤ)) i).restrictScalars R)

/-- Products of sections are sections. -/
theorem mul_mem_chartSectionsDual {l m : I → ℕ} {i : I} {f g : LaurentDual C R}
    (hf : f ∈ chartSectionsDual C R l i) (hg : g ∈ chartSectionsDual C R m i) :
    f * g ∈ chartSectionsDual C R (l + m) i := by
  refine ⟨mul_mem_laurentDualSpan (fun a ha b hb => add_nonneg ha hb)
    (fun μ ν ξ hξ η hη => Submodule.mem_iSup_of_mem (μ + ν) (mul_mem_dualPiece hξ hη)) hf.1 hg.1,
    ?_⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply,
    dualChart_mul i hf.1 hg.1]
  simpa using mul_mem_valuesBelow hf.2 hg.2

/-- The value at `t = 0` and all translations by `x i a` make a section. -/
theorem sum_T_smul_mem_chartSectionsDual {l : I → ℕ} {i : I} {ν : I →₀ ℕ}
    {ξ : WithConv (DividedPresentation C R →ₗ[R] R)} (hξ : ξ ∈ dualPiece C R R l ν) :
    ∑ a ∈ range (ν i + 1), (T (a : ℤ) : R[T;T⁻¹]) •
        constDual C R (pullback (LinearMap.mulLeft R (x i a)) ξ) ∈
      chartSectionsDual C R l i := by
  have hmem : ∀ a : ℕ, (T (a : ℤ) : R[T;T⁻¹]) •
      constDual C R (pullback (LinearMap.mulLeft R (x i a)) ξ) ∈
        laurentDualSpan C R (⨆ ν, dualPiece C R R l ν) {a | 0 ≤ a} := fun a =>
    T_smul_constDual_mem_laurentDualSpan (show (a : ℤ) ∈ {a : ℤ | 0 ≤ a} from Int.natCast_nonneg a)
      (Submodule.mem_iSup_of_mem _ (pullback_mulLeft_x_mem_dualPiece hξ i a))
  refine Submodule.mem_inf.2 ⟨Submodule.sum_mem _ fun a _ => hmem a, Submodule.mem_comap.2 ?_⟩
  rw [LinearMap.restrictScalars_apply]
  intro u
  induction u using induction_weightPiece with
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | piece κ u hu =>
    set μ := stringWeight C (fun j => (l j : ℤ)) i κ with hμ
    set d : ℤ := (ν i : ℤ) - κ i with hd
    have hterm : ∀ k ∈ range (κ i + 1), (T (-μ - k) : R[T;T⁻¹]) *
        (∑ a ∈ range (ν i + 1), (T (a : ℤ) : R[T;T⁻¹]) •
          constDual C R (pullback (LinearMap.mulLeft R (x i a)) ξ))
            (raising (fun j => (l j : ℤ)) i k u) =
          T (d - μ) * LaurentPolynomial.C (ξ (if 0 ≤ d + k then
            x i (d + k).toNat * raising (fun j => (l j : ℤ)) i k u else 0)) := by
      intro k hk
      have hk' : k ≤ κ i := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have hz : ∀ a : ℕ, (d + k : ℤ) ≠ a →
          ξ (x i a * raising (fun j => (l j : ℤ)) i k u) = 0 := fun a ha => by
        refine hξ.2 (Finsupp.single i a + (κ - Finsupp.single i k)) (fun e => ha ?_) _
          (mul_mem_weightPiece (x_mem_weightPiece i a) (raising_mem_weightPiece _
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hk')) hu))
        rw [hd, ← e]
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      simp only [WithConv.ofConv_sum, LinearMap.sum_apply, ofConv_smul, LinearMap.smul_apply,
        constDual_apply, pullback_apply, LinearMap.mulLeft_apply, smul_eq_mul, mul_sum]
      split_ifs with h
      · rw [sum_eq_single (d + k).toNat (fun a _ ha => by rw [hz a (by omega)]; simp)
          (fun h' => absurd (mem_range.2 (by omega)) h'), ← mul_assoc, ← T_add,
          Int.toNat_of_nonneg h]
        ring_nf
      · rw [sum_eq_zero fun a _ => by rw [hz a (by omega)]; simp]
        simp
    rw [dualChart_apply _ i hu]
    rw [sum_congr rfl fun k hk => congrArg _ (hterm k hk)]
    simp only [← mul_smul_comm, ← map_zsmul, ← mul_sum, ← map_sum]
    by_cases hdμ : μ < d
    · rw [hξ.1 _ (sum_x_mul_raising_mem_integrableKernel l i hu hdμ)]
      simp
    · rw [mul_comm]
      exact C_mul_T_mem_laurentBelow (Submodule.mem_top) (by omega)

/-- The shifted sections span the constant functionals. -/
theorem constDual_mem_span_chartSectionsDual {l : I → ℕ} (i : I) {ν : I →₀ ℕ}
    {ξ : WithConv (DividedPresentation C R →ₗ[R] R)} (hξ : ξ ∈ dualPiece C R R l ν) :
    constDual C R ξ ∈ Submodule.span R (Set.image2 (fun a f => (T a : R[T;T⁻¹]) • f)
      Set.univ (chartSectionsDual C R l i : Set (LaurentDual C R))) := by
  suffices H : ∀ (d : ℕ) (ν : I →₀ ℕ), ν i < d → ∀ ξ ∈ dualPiece C R R l ν, ∀ a : ℤ,
      (T a : R[T;T⁻¹]) • constDual C R ξ ∈ Submodule.span R
        (Set.image2 (fun a f => (T a : R[T;T⁻¹]) • f) Set.univ
          (chartSectionsDual C R l i : Set (LaurentDual C R))) by
    simpa using H (ν i + 1) ν (Nat.lt_succ_self _) ξ hξ 0
  intro d
  induction d with
  | zero => intro ν hν; omega
  | succ d ih =>
    intro ν hν ξ hξ a
    have hs := sum_T_smul_mem_chartSectionsDual (i := i) hξ
    rw [sum_range_succ', isDividedFamily_x.zero i] at hs
    have h1 : pullback (LinearMap.mulLeft R (1 : DividedPresentation C R)) ξ = ξ := by
      refine WithConv.ext (LinearMap.ext fun u => ?_)
      simp
    rw [h1, Nat.cast_zero, T_zero, one_smul] at hs
    set g := ∑ b ∈ range (ν i), (T ((b + 1 : ℕ) : ℤ) : R[T;T⁻¹]) •
      constDual C R (pullback (LinearMap.mulLeft R (x i (b + 1))) ξ) with hg
    rw [show (T a : R[T;T⁻¹]) • constDual C R ξ = (T a : R[T;T⁻¹]) • (g + constDual C R ξ) -
      (T a : R[T;T⁻¹]) • g by rw [smul_add, add_sub_cancel_left]]
    refine sub_mem (Submodule.subset_span ⟨a, trivial, _, hs, rfl⟩) ?_
    rw [hg, smul_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [smul_smul, ← T_add]
    refine ih _ ?_ _ (pullback_mulLeft_x_mem_dualPiece hξ i (b + 1)) _
    have := mem_range.1 ‹b ∈ range (ν i)›
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega

end DividedPresentation

end Canon

end
