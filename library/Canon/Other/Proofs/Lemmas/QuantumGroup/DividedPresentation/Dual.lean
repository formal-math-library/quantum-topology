import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Coproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Verma
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The convolution algebra of functionals on the algebra on divided powers

The functionals with values in a commutative algebra `A` form a commutative `A`-algebra under
convolution. Composition with left multiplication by the generators and with the raising operators
obeys the rule of divided derivations. A dominant weight `l` and a weight `ν` single out the
functionals of the weight piece `ν` of the integrable quotient, and these multiply by adding both.

## Main definitions

* `Canon.DividedPresentation.pullback`: composition with a map of the algebra.
* `Canon.DividedPresentation.translate`: the translations by the powers of one generator.
* `Canon.DividedPresentation.dualPiece`: the functionals of a weight on an integrable quotient.

## Main statements

* `Canon.DividedPresentation.weightPiece_le_integrableKernel`: weights outside the string of `i`.
* `Canon.DividedPresentation.comul_raising`: the coproduct intertwines raising.
* `Canon.DividedPresentation.mul_mem_dualPiece`: products add the weights.
-/

noncomputable section

open Finset TensorProduct WithConv

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

namespace DividedPresentation

/-- The generated left ideal of the powers of one generator from `d` on. -/
private def powerIdeal (i : I) (d : ℤ) :
    Submodule (DividedPresentation C R) (DividedPresentation C R) :=
  Submodule.span _ {u | ∃ s : ℕ, d ≤ s ∧ u = x i s}

lemma stringWeight_add_add (C : GeneralizedCartanMatrix I) (l m : I → ℤ) (i : I) (μ ν : I →₀ ℕ) :
    stringWeight C (l + m) i (μ + ν) = stringWeight C l i μ + stringWeight C m i ν := by
  rw [stringWeight, stringWeight, stringWeight,
    Finsupp.sum_add_index' (fun _ => by simp) fun _ b c => by push_cast; ring, Pi.add_apply]
  ring

/-- The weights outside the string of `i` meet the quotient of weight `l` in zero. -/
theorem weightPiece_le_integrableKernel {l : I → ℕ} {i : I} {ν : I →₀ ℕ}
    (h : stringWeight C (fun j => (l j : ℤ)) i ν + ν i < 0) :
    weightPiece C R ν ≤ (integrableKernel C R l).restrictScalars R := by
  let d : (I →₀ ℕ) → ℤ := fun κ => (κ.sum fun j n => (n : ℤ) * C.a i j) - κ i
  have hd : ∀ μ κ, d (μ + κ) = d μ + d κ := fun μ κ => by
    simp only [d, Finsupp.add_apply, Nat.cast_add]
    rw [Finsupp.sum_add_index' (fun _ => by simp) fun _ b c => by push_cast; ring]
    ring
  let W : (I →₀ ℕ) → Submodule R (DividedPresentation C R) := fun κ =>
    ⨅ s : ℕ, ((powerIdeal i (s + d κ)).restrictScalars R).comap
      (LinearMap.mulLeft R (x i s))
  have hW : ∀ {κ : I →₀ ℕ} {v : DividedPresentation C R},
      v ∈ W κ ↔ ∀ s : ℕ, x i s * v ∈ powerIdeal i (s + d κ) := by
    intro κ v
    simp [W]
  have hle := weightPiece_le (W := W) (hW.2 fun s => ?_) (fun j b => hW.2 fun s => ?_)
    (fun μ κ u hu v hv => hW.2 fun s => ?_) ν
  · intro v hv
    refine (Submodule.span_le.2 ?_ : powerIdeal i (d ν) ≤ integrableKernel C R l)
      (by simpa [powerIdeal, isDividedFamily_x.zero i] using hW.1 (hle hv) 0)
    rintro _ ⟨s, hs, rfl⟩
    refine x_mem_integrableKernel ?_
    simp only [stringWeight, d] at h hs
    omega
  · exact Submodule.subset_span ⟨s, by simp [d], mul_one _⟩
  · have hdj : d (Finsupp.single j b) = (b : ℤ) * C.a i j - Finsupp.single j b i := by
      simp [d, Finsupp.sum_single_index]
    rcases eq_or_ne i j with rfl | hij
    · rw [isDividedFamily_x.mul i s b]
      refine nsmul_mem ?_ _
      refine Submodule.subset_span ⟨s + b, ?_, rfl⟩
      rw [hdj, C.a_self, Finsupp.single_eq_same]
      push_cast
      omega
    · refine Submodule.span_mono ?_ (x_mul_x_mem_span hij b s)
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t, ?_, rfl⟩
      rw [hdj, Finsupp.single_eq_of_ne hij]
      simp only [mul_neg] at ht
      push_cast
      omega
  · rw [← mul_assoc, hd]
    have hu' := hW.1 hu s
    revert hu'
    generalize x i s * u = a
    intro ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨t, ht, rfl⟩ := ha
      refine Submodule.span_mono ?_ (hW.1 hv t)
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, by omega, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The coproduct keeps the weights. -/
lemma comul_mem_span_weightPiece {ν : I →₀ ℕ} {u : DividedPresentation C R}
    (hu : u ∈ weightPiece C R ν) :
    Coalgebra.comul (R := R) u ∈ Submodule.span R {t | ∃ μ κ, μ + κ = ν ∧
      ∃ a ∈ weightPiece C R μ, ∃ b ∈ weightPiece C R κ, t = a ⊗ₜ[R] b} := by
  refine weightPiece_le (W := fun ν => (Submodule.span R {t | ∃ μ κ, μ + κ = ν ∧
    ∃ a ∈ weightPiece C R μ, ∃ b ∈ weightPiece C R κ, t = a ⊗ₜ[R] b}).comap
      (Coalgebra.comul (R := R))) ?_ (fun i n => ?_) (fun μ κ a ha b hb => ?_) ν hu
  · exact Submodule.subset_span ⟨0, 0, add_zero 0, 1, one_mem_weightPiece, 1, one_mem_weightPiece,
      Bialgebra.comul_one⟩
  · rw [Submodule.mem_comap, comul_x]
    exact Submodule.sum_mem _ fun p hp => Submodule.subset_span ⟨_, _,
      by rw [← Finsupp.single_add, mem_antidiagonal.1 hp], _, x_mem_weightPiece i p.1, _,
      x_mem_weightPiece i p.2, rfl⟩
  · rw [Submodule.mem_comap, Bialgebra.comul_mul]
    refine Submodule.span_le.2 ?_ ((Submodule.span_mul_span (R := R) _ _).le
      (Submodule.mul_mem_mul ha hb))
    rintro _ ⟨_, ⟨μ₁, κ₁, h₁, a₁, ha₁, b₁, hb₁, rfl⟩,
      _, ⟨μ₂, κ₂, h₂, a₂, ha₂, b₂, hb₂, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨μ₁ + μ₂, κ₁ + κ₂, by rw [← h₁, ← h₂]; abel, _,
      mul_mem_weightPiece ha₁ ha₂, _, mul_mem_weightPiece hb₁ hb₂,
      Algebra.TensorProduct.tmul_mul_tmul _ _ _ _⟩

/-- Regroup the exponents that pass a product of two generators by their sum. -/
private lemma sum_antidiagonal_min {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M) :
    ∑ c ∈ antidiagonal k, ∑ q ∈ antidiagonal n, ∑ s ∈ range (min q.1 c.1 + 1),
        ∑ t ∈ range (min q.2 c.2 + 1), F s t (q.1 - s) (q.2 - t) (c.1 - s) (c.2 - t) =
      ∑ r ∈ range (min n k + 1), ∑ p ∈ antidiagonal (n - r), ∑ e ∈ antidiagonal (k - r),
        ∑ w ∈ antidiagonal r, F w.1 w.2 p.1 p.2 e.1 e.2 := by
  simp only [← sum_product']
  simp_rw [sum_sigma']
  refine sum_nbij' (fun z => ⟨z.2.1 + z.2.2,
      ((z.1.2.1 - z.2.1, z.1.2.2 - z.2.2), (z.1.1.1 - z.2.1, z.1.1.2 - z.2.2), (z.2.1, z.2.2))⟩)
    (fun z => ⟨((z.2.2.1.1 + z.2.2.2.1, z.2.2.1.2 + z.2.2.2.2),
      (z.2.1.1 + z.2.2.2.1, z.2.1.2 + z.2.2.2.2)), (z.2.2.2.1, z.2.2.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨c, c'⟩, q, q'⟩, s, t⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal, mem_range, and_true] at h ⊢
    omega
  · rintro ⟨r, ⟨p, p'⟩, ⟨e, e'⟩, w, w'⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal, mem_range] at h ⊢
    omega
  · rintro ⟨⟨⟨c, c'⟩, q, q'⟩, s, t⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal, mem_range] at h
    simp only [Nat.sub_add_cancel (show s ≤ c by omega), Nat.sub_add_cancel (show s ≤ q by omega),
      Nat.sub_add_cancel (show t ≤ c' by omega), Nat.sub_add_cancel (show t ≤ q' by omega)]
  · rintro ⟨r, ⟨p, p'⟩, ⟨e, e'⟩, w, w'⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal, mem_range] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp
  · exact fun _ _ => rfl

/-- The coproduct takes raising to the sum of the products of raising on the two factors. -/
theorem comul_raising (l m : I → ℤ) (i : I) (u : DividedPresentation C R) (k : ℕ) :
    Coalgebra.comul (R := R) (raising (l + m) i k u) = ∑ c ∈ antidiagonal k,
      TensorProduct.map (raising l i c.1) (raising m i c.2) (Coalgebra.comul (R := R) u) := by
  revert k
  induction u using induction_weightPiece with
  | add u v hu hv => intro k; simp [map_add, hu, hv, sum_add_distrib]
  | piece ν u hu =>
  let P : DividedPresentation C R → Prop := fun u => ∀ k,
    Coalgebra.comul (R := R) (raising (l + m) i k u) = ∑ c ∈ antidiagonal k,
      TensorProduct.map (raising l i c.1) (raising m i c.2) (Coalgebra.comul (R := R) u)
  let W : (I →₀ ℕ) → Submodule R (DividedPresentation C R) := fun μ =>
    { carrier := {a | a ∈ weightPiece C R μ ∧ ∀ κ, ∀ v ∈ weightPiece C R κ, P v → P (a * v)}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun κ v hv hP k => by
        simp only [add_mul, map_add, ha.2 κ v hv hP k, hb.2 κ v hv hP k, sum_add_distrib]⟩
      zero_mem' := ⟨zero_mem _, fun κ v _ _ k => by simp⟩
      smul_mem' := fun r a ha => ⟨Submodule.smul_mem _ r ha.1, fun κ v hv hP k => by
        simp only [smul_mul_assoc, map_smul, ha.2 κ v hv hP k, smul_sum]⟩ }
  have h1 : P 1 := fun k => by
    rw [raising_one, Bialgebra.comul_one, apply_ite (Coalgebra.comul (R := R)), map_zero,
      Bialgebra.comul_one]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [Algebra.TensorProduct.one_def, raising_one]
    · rw [if_neg hk, sum_eq_zero fun c hc => ?_]
      rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, raising_one, raising_one]
      have := mem_antidiagonal.1 hc
      split_ifs <;> first | omega | simp
  suffices hW : weightPiece C R ν ≤ W ν by
    simpa using (hW hu).2 0 1 one_mem_weightPiece h1
  refine weightPiece_le (W := W) ⟨one_mem_weightPiece, fun κ v _ hP => by simpa using hP⟩
    (fun j n => ⟨x_mem_weightPiece j n, fun κ v hv hP k => ?_⟩)
    (fun μ μ' a ha b hb => ⟨mul_mem_weightPiece ha.1 hb.1, fun κ v hv hP => by
      rw [mul_assoc]
      exact ha.2 _ _ (mul_mem_weightPiece hb.1 hv) (hb.2 κ v hv hP)⟩) ν
  rw [Bialgebra.comul_mul]
  rcases eq_or_ne j i with rfl | hji
  · rw [raising_x_mul_self _ j n k hv, map_sum]
    simp only [map_zsmul, Bialgebra.comul_mul, comul_x, hP _]
    have hT := comul_mem_span_weightPiece hv
    revert hT
    generalize Coalgebra.comul (R := R) v = T
    intro hT
    induction hT using Submodule.span_induction with
    | zero => simp
    | add T T' _ _ hT hT' => simp only [map_add, mul_add, sum_add_distrib, smul_add, hT, hT']
    | smul r T _ hT =>
      simp only [map_smul, mul_smul_comm, ← smul_sum, smul_comm _ r, hT]
    | mem T hT =>
      obtain ⟨μ, μ', hμ, a, ha, b, hb, rfl⟩ := hT
      simp only [sum_mul, mul_sum, map_sum, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, raising_x_mul_self _ j _ _ ha,
        raising_x_mul_self _ j _ _ hb, sum_tmul, tmul_sum, smul_sum]
      let A₁ := stringWeight C l j μ
      let A₂ := stringWeight C m j μ'
      let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → DividedPresentation C R ⊗[R] DividedPresentation C R :=
        fun s t p p' e e' => (Ring.choose (A₁ + e - p) s * Ring.choose (A₂ + e' - p') t) •
          (x j p * raising l j e a) ⊗ₜ[R] (x j p' * raising m j e' b)
      calc _ = ∑ r ∈ range (min n k + 1), ∑ p ∈ antidiagonal (n - r), ∑ e ∈ antidiagonal (k - r),
            ∑ w ∈ antidiagonal r, F w.1 w.2 p.1 p.2 e.1 e.2 := by
            refine sum_congr rfl fun r hr => ?_
            rw [sum_comm]
            refine sum_congr rfl fun p hp => sum_congr rfl fun e he => ?_
            have := mem_range.1 hr
            have hp' := mem_antidiagonal.1 hp
            have he' := mem_antidiagonal.1 he
            rw [← sum_smul, ← Ring.add_choose_eq r (Commute.all _ _)]
            congr 2
            rw [← hμ, stringWeight_add_add]
            omega
        _ = _ := by
            rw [← sum_antidiagonal_min]
            refine sum_congr rfl fun c hc => sum_congr rfl fun q hq => ?_
            rw [sum_comm]
            refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
            have := mem_range.1 hs
            have := mem_range.1 ht
            simp only [F, A₁, A₂]
            rw [← smul_tmul', tmul_smul, smul_smul, Nat.cast_sub (by omega),
              Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            congr 1
            ring_nf
  · rw [raising_x_mul_of_ne _ hji, Bialgebra.comul_mul, hP, comul_x, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    generalize Coalgebra.comul (R := R) v = T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add T T' hT hT' => simp only [map_add, mul_add, hT, hT']
    | tmul a b =>
      simp [sum_mul, raising_x_mul_of_ne _ hji]

section dual

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Composition of functionals with a map of the algebra. -/
def pullback (φ : DividedPresentation C R →ₗ[R] DividedPresentation C R) :
    WithConv (DividedPresentation C R →ₗ[R] A) →ₗ[A]
      WithConv (DividedPresentation C R →ₗ[R] A) where
  toFun f := toConv (f.ofConv.comp φ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pullback_apply (φ : DividedPresentation C R →ₗ[R] DividedPresentation C R)
    (f : WithConv (DividedPresentation C R →ₗ[R] A)) (u : DividedPresentation C R) :
    pullback φ f u = f (φ u) :=
  rfl

/-- A map that the coproduct takes to a sum of products of maps acts on products by that sum. -/
lemma pullback_mul_of_comul {ι : Type*} (s : Finset ι)
    {φ : DividedPresentation C R →ₗ[R] DividedPresentation C R}
    {φ₁ φ₂ : ι → DividedPresentation C R →ₗ[R] DividedPresentation C R}
    (h : ∀ u, Coalgebra.comul (R := R) (φ u) =
      ∑ c ∈ s, TensorProduct.map (φ₁ c) (φ₂ c) (Coalgebra.comul (R := R) u))
    (f g : WithConv (DividedPresentation C R →ₗ[R] A)) :
    pullback φ (f * g) = ∑ c ∈ s, pullback (φ₁ c) f * pullback (φ₂ c) g := by
  ext u
  simp only [LinearMap.convMul_apply, pullback_apply, h, map_sum]
  rw [WithConv.ofConv_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [LinearMap.convMul_apply, TensorProduct.map_map]
  rfl

/-- The translations by one generator obey the rule of divided derivations. -/
lemma pullback_mulLeft_x_mul (i : I) (n : ℕ)
    (f g : WithConv (DividedPresentation C R →ₗ[R] A)) :
    pullback (LinearMap.mulLeft R (x i n)) (f * g) = ∑ c ∈ antidiagonal n,
      pullback (LinearMap.mulLeft R (x i c.1)) f * pullback (LinearMap.mulLeft R (x i c.2)) g := by
  refine pullback_mul_of_comul _ (fun u => ?_) f g
  rw [LinearMap.mulLeft_apply, Bialgebra.comul_mul, comul_x, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  generalize Coalgebra.comul (R := R) u = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add T T' hT hT' => simp only [map_add, mul_add, hT, hT']
  | tmul a b => simp

/-- The translations by the powers of one generator, as a map of rings to power series. -/
def translate (i : I) : WithConv (DividedPresentation C R →ₗ[R] A) →+*
    PowerSeries (WithConv (DividedPresentation C R →ₗ[R] A)) where
  toFun f := PowerSeries.mk fun n => pullback (LinearMap.mulLeft R (x i n)) f
  map_one' := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · ext u; simp [isDividedFamily_x.zero i]
    · ext u; simp [hn]
  map_mul' f g := PowerSeries.ext fun n => by
    simp [PowerSeries.coeff_mul, pullback_mulLeft_x_mul]
  map_zero' := PowerSeries.ext fun n => by simp
  map_add' f g := PowerSeries.ext fun n => by simp

@[simp] lemma coeff_translate (i : I) (n : ℕ) (f : WithConv (DividedPresentation C R →ₗ[R] A)) :
    PowerSeries.coeff n (translate i f) = pullback (LinearMap.mulLeft R (x i n)) f :=
  by simp [translate]

/-- The raising operators obey the rule of divided derivations, adding the weights. -/
theorem pullback_raising_mul (l m : I → ℤ) (i : I) (k : ℕ)
    (f g : WithConv (DividedPresentation C R →ₗ[R] A)) :
    pullback (raising (l + m) i k) (f * g) = ∑ c ∈ antidiagonal k,
      pullback (raising l i c.1) f * pullback (raising m i c.2) g :=
  pullback_mul_of_comul _ (fun u => comul_raising l m i u k) f g

lemma convMul_apply_eq_zero {f g : WithConv (DividedPresentation C R →ₗ[R] A)}
    {u : DividedPresentation C R} {S : Set (DividedPresentation C R ⊗[R] DividedPresentation C R)}
    (hu : Coalgebra.comul (R := R) u ∈ Submodule.span R S)
    (h : ∀ t ∈ S, LinearMap.mul' R A (TensorProduct.map f.ofConv g.ofConv t) = 0) :
    (f * g) u = 0 :=
  (Submodule.span_le.2 h :
    Submodule.span R S ≤
      LinearMap.ker (LinearMap.mul' R A ∘ₗ TensorProduct.map f.ofConv g.ofConv)) hu

variable (C R A) in
/-- The functionals of weight `ν` on the integrable quotient of weight `l`. -/
def dualPiece (l : I → ℕ) (ν : I →₀ ℕ) :
    Submodule A (WithConv (DividedPresentation C R →ₗ[R] A)) where
  carrier := {f | (∀ u ∈ integrableKernel C R l, f u = 0) ∧
    ∀ μ, μ ≠ ν → ∀ u ∈ weightPiece C R μ, f u = 0}
  add_mem' {f g} hf hg := ⟨fun u hu => by simp [hf.1 u hu, hg.1 u hu],
    fun μ hμ u hu => by simp [hf.2 μ hμ u hu, hg.2 μ hμ u hu]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' a f hf := ⟨fun u hu => by simp [hf.1 u hu],
    fun μ hμ u hu => by simp [hf.2 μ hμ u hu]⟩

lemma one_mem_dualPiece (l : I → ℕ) :
    (1 : WithConv (DividedPresentation C R →ₗ[R] A)) ∈ dualPiece C R A l 0 := by
  have hx : ∀ (i : I) (n : ℕ), n ≠ 0 → Coalgebra.counit (R := R)
      (x i n : DividedPresentation C R) = 0 := fun i n hn => by rw [counit_x, if_neg hn]
  refine ⟨fun u hu => ?_, fun μ hμ u hu => ?_⟩
  · suffices h : Coalgebra.counit (R := R) u = 0 by simp [h]
    induction hu using Submodule.span_induction with
    | mem v hv => obtain ⟨i, n, hn, rfl⟩ := hv; exact hx i n (by omega)
    | zero => simp
    | add v v' _ _ hv hv' => simp [hv, hv']
    | smul c v _ hv => simp [hv]
  · suffices h : Coalgebra.counit (R := R) u = 0 by simp [h]
    have h := weightPiece_le (C := C) (R := R)
      (W := fun μ => ⨅ _ : μ ≠ 0, LinearMap.ker (Coalgebra.counit (R := R)))
      (by simp) (fun i n => by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker]
        exact fun hn => hx i n fun h => hn (by simp [h]))
      (fun μ κ a ha b hb => by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker] at ha hb ⊢
        intro hne
        rw [Bialgebra.counit_mul]
        rcases eq_or_ne μ 0 with rfl | hμ'
        · rw [hb (by simpa using hne), mul_zero]
        · rw [ha hμ', zero_mul]) μ hu
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at h
    exact h hμ

/-- Products add the highest weights and the weights. -/
theorem mul_mem_dualPiece {l m : I → ℕ} {μ ν : I →₀ ℕ}
    {f g : WithConv (DividedPresentation C R →ₗ[R] A)} (hf : f ∈ dualPiece C R A l μ)
    (hg : g ∈ dualPiece C R A m ν) : f * g ∈ dualPiece C R A (l + m) (μ + ν) := by
  refine ⟨fun u hu => ?_, fun κ hκ u hu => ?_⟩
  · suffices H : ∀ c, (f * g) (c * u) = 0 by simpa using H 1
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, n, hn, rfl⟩ := hv
      intro c
      rw [LinearMap.convMul_apply, Bialgebra.comul_mul, comul_x]
      generalize Coalgebra.comul (R := R) c = T
      induction T using TensorProduct.induction_on with
      | zero => simp
      | add T T' hT hT' => simp only [add_mul, map_add, hT, hT', add_zero]
      | tmul a b =>
        simp only [mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        refine sum_eq_zero fun p hp => ?_
        rw [Pi.add_apply, ← mem_antidiagonal.1 hp] at hn
        by_cases h : l i < p.1
        · rw [hf.1 _ (mul_mem_integrableKernel a (x_mem_integrableKernel h)), zero_mul]
        · rw [hg.1 _ (mul_mem_integrableKernel b (x_mem_integrableKernel (i := i) (n := p.2)
            (by omega))), mul_zero]
    | zero => simp
    | add v v' _ _ hv hv' => intro c; simp only [mul_add, map_add, hv, hv', add_zero]
    | smul b v _ hv => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hv _
  · refine convMul_apply_eq_zero (comul_mem_span_weightPiece hu) ?_
    rintro _ ⟨κ₁, κ₂, hsum, a, ha, b, hb, rfl⟩
    by_cases h : κ₁ = μ
    · subst h
      have h' : κ₂ ≠ ν := fun h' => hκ (by rw [← hsum, h'])
      simp [hg.2 κ₂ h' b hb]
    · simp [hf.2 κ₁ h a ha]

/-- Translation by a generator lowers the weight. -/
lemma pullback_mulLeft_x_mem_dualPiece {l : I → ℕ} {ν : I →₀ ℕ}
    {f : WithConv (DividedPresentation C R →ₗ[R] A)} (hf : f ∈ dualPiece C R A l ν) (i : I)
    (a : ℕ) : pullback (LinearMap.mulLeft R (x i a)) f ∈
      dualPiece C R A l (ν - Finsupp.single i a) :=
  ⟨fun u hu => hf.1 _ (mul_mem_integrableKernel _ hu), fun μ hμ u hu =>
    hf.2 _ (fun h => hμ (by rw [← h, add_tsub_cancel_left]))
      _ (mul_mem_weightPiece (x_mem_weightPiece i a) hu)⟩

/-- Raising adds its weight. -/
lemma pullback_raising_mem_dualPiece {l : I → ℕ} {ν : I →₀ ℕ}
    {f : WithConv (DividedPresentation C R →ₗ[R] A)} (hf : f ∈ dualPiece C R A l ν) (i : I)
    (p : ℕ) : pullback (raising (fun j => (l j : ℤ)) i p) f ∈
      dualPiece C R A l (ν + Finsupp.single i p) := by
  refine ⟨fun u hu => hf.1 _ (raising_mem_integrableKernel l i p hu), fun μ hμ u hu => ?_⟩
  rw [pullback_apply]
  by_cases hp : p ≤ μ i
  · have h := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hp)
    exact hf.2 _ (fun e => hμ (by rw [← e, h])) _ (raising_mem_weightPiece _ h hu)
  · rw [raising_eq_zero_of_lt _ (not_le.1 hp) hu, map_zero]

/-- A functional of weight `ν` is determined by its values on that weight. -/
lemma eq_zero_of_mem_dualPiece {l : I → ℕ} {ν : I →₀ ℕ}
    {f : WithConv (DividedPresentation C R →ₗ[R] A)} (hf : f ∈ dualPiece C R A l ν)
    (h : ∀ u ∈ weightPiece C R ν, f u = 0) : f = 0 := by
  ext u
  induction u using induction_weightPiece with
  | piece μ u hu =>
    rcases eq_or_ne μ ν with rfl | hne
    exacts [h u hu, hf.2 μ hne u hu]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- There are no functionals outside the string of `i`. -/
lemma dualPiece_eq_bot {l : I → ℕ} {i : I} {ν : I →₀ ℕ}
    (h : stringWeight C (fun j => (l j : ℤ)) i ν + ν i < 0) : dualPiece C R A l ν = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hf =>
    eq_zero_of_mem_dualPiece hf fun u hu => hf.1 u (weightPiece_le_integrableKernel h hu)

end dual

end DividedPresentation

end Canon

end
