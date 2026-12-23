/-
The inverse of the quasi-R-matrix is its conjugate under the bar involution.
-/
import Canon.Lemmas.Links3.QuantumGroup.BarHom
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Mathlib.Data.Finsupp.Interval

/-!
# The conjugate of the quasi-R-matrix is its inverse

Let `Θ = ∑ Θ_ν` be the quasi-R-matrix at `q` and `Θ̄` the image of the one at `q⁻¹` under the bar
involution `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_(-μ)`.  Then `Δ(u) Θ Θ̄ = Θ Δ̄(u) Θ̄ = Θ Θ̄ Δ(u)`, and
the only element with this property whose components lie in `U⁻_ν ⊗ U⁺_ν` is a scalar.

## Main results

* `QuantumGroup.conv_relation`: the relations of two families give one for their convolution.
* `QuantumGroup.Uq.IsQuasiRMatrix.finsum_mul_bar`: `Θ Θ̄ = 1`, in every degree.
-/

open scoped TensorProduct

namespace QuantumGroup

section Convolution

variable {A G : Type*} [Ring A] [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
  [LocallyFiniteOrder G] {θ η : G → A}

/-- A term of the convolution of two families that vanish outside the positive cone is not zero for
finitely many indices only. -/
theorem finite_support_conv (hθ : ∀ ν, ¬ 0 ≤ ν → θ ν = 0) (hη : ∀ ν, ¬ 0 ≤ ν → η ν = 0) (ν : G) :
    Function.HasFiniteSupport fun μ => θ μ * η (ν - μ) :=
  (Set.finite_Icc 0 ν).subset fun μ hμ => by
    refine ⟨by_contra fun h => hμ ?_, sub_nonneg.1 (by_contra fun h => hμ ?_)⟩
    · simp only [hθ μ h, zero_mul]
    · simp only [hη _ h, mul_zero]

/-- If `a θ + b θ[α] = θ a + θ[α] c` and `a η + c η[α] = η a + η[α] b`, with `[α]` the shift of the
index, then `a` and `b` satisfy the same relation with the convolution of `θ` and `η` on both
sides. -/
theorem conv_relation (hθ : ∀ ν, ¬ 0 ≤ ν → θ ν = 0) (hη : ∀ ν, ¬ 0 ≤ ν → η ν = 0) {a b c : A}
    {α : G} (h : ∀ ν, a * θ ν + b * θ (ν - α) = θ ν * a + θ (ν - α) * c)
    (h' : ∀ ν, a * η ν + c * η (ν - α) = η ν * a + η (ν - α) * b) (ν : G) :
    a * (∑ᶠ μ, θ μ * η (ν - μ)) + b * (∑ᶠ μ, θ μ * η (ν - α - μ)) =
      (∑ᶠ μ, θ μ * η (ν - μ)) * a + (∑ᶠ μ, θ μ * η (ν - α - μ)) * b := by
  have hf := finite_support_conv hθ hη
  have shift : ∀ f : G → G → A, ∑ᶠ μ, f μ (ν - α - μ) = ∑ᶠ μ, f (μ - α) (ν - μ) := fun f => by
    rw [← finsum_comp_equiv (Equiv.subRight α)]
    refine finsum_congr fun μ => ?_
    rw [Equiv.subRight_apply, sub_sub_sub_cancel_right]
  have hθ' : ∀ x : A, ∀ ν, ¬ 0 ≤ ν → θ ν * x = 0 := fun x ν hν => by rw [hθ ν hν, zero_mul]
  have hθ'' : ∀ x : A, ∀ ν, ¬ 0 ≤ ν → x * θ ν = 0 := fun x ν hν => by rw [hθ ν hν, mul_zero]
  have hη' : ∀ x : A, ∀ ν, ¬ 0 ≤ ν → η ν * x = 0 := fun x ν hν => by rw [hη ν hν, zero_mul]
  have hs : ∀ f : G → G → A, (∀ ν, Function.HasFiniteSupport fun μ => f μ (ν - μ)) →
      Function.HasFiniteSupport fun μ => f (μ - α) (ν - μ) := fun f hf =>
    ((hf (ν - α)).preimage (Equiv.subRight α).injective.injOn).subset fun μ hμ => by
      rw [Set.mem_preimage, Function.mem_support, Equiv.subRight_apply, sub_sub_sub_cancel_right]
      exact hμ
  calc _ = ∑ᶠ μ, (a * θ μ + b * θ (μ - α)) * η (ν - μ) := by
        rw [mul_finsum' _ _ (hf ν), mul_finsum' _ _ (hf (ν - α)), shift fun x y => b * (θ x * η y),
          ← finsum_add_distrib]
        · exact finsum_congr fun μ => by rw [add_mul, mul_assoc, mul_assoc]
        · simpa only [mul_assoc] using finite_support_conv (hθ'' a) hη ν
        · exact hs (fun x y => b * (θ x * η y)) fun ν => by
            simpa only [mul_assoc] using finite_support_conv (hθ'' b) hη ν
    _ = ∑ᶠ μ, (θ μ * a * η (ν - μ) + θ (μ - α) * c * η (ν - μ)) :=
        finsum_congr fun μ => by rw [h, add_mul]
    _ = ∑ᶠ μ, θ μ * (a * η (ν - μ) + c * η (ν - μ - α)) := by
        rw [finsum_add_distrib (finite_support_conv (hθ' a) hη ν)
            (hs (fun x y => θ x * c * η y) (finite_support_conv (hθ' c) hη)),
          ← shift fun x y => θ x * c * η y, ← finsum_add_distrib (finite_support_conv (hθ' a) hη ν)
            (finite_support_conv (hθ' c) hη (ν - α))]
        exact finsum_congr fun μ => by rw [mul_add, mul_assoc, mul_assoc, sub_right_comm]
    _ = ∑ᶠ μ, (θ μ * η (ν - μ) * a + θ μ * η (ν - α - μ) * b) :=
        finsum_congr fun μ => by rw [h', mul_add, mul_assoc, mul_assoc, sub_right_comm]
    _ = _ := by
        rw [finsum_mul' _ _ (hf ν), finsum_mul' _ _ (hf (ν - α)), ← finsum_add_distrib]
        · simpa only [mul_assoc] using finite_support_conv hθ (hη' a) ν
        · simpa only [mul_assoc] using finite_support_conv hθ (hη' b) (ν - α)

end Convolution

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {p q : kˣ} {C : CartanDatum I} (h : q = p⁻¹)

/-- The bar involution maps the combinations of the words of degree `ν` in a family of generators
to those in the family of their images. -/
theorem barHom_mem_monomialSpan {x : I → Uq k p (RootDatum.rootLattice C)}
    {y : I → Uq k q (RootDatum.rootLattice C)}
    (hxy : ∀ i, Published3.QuantumGroup.barHom k _ h (x i) = y i) {ν : I →₀ ℤ}
    {u : Uq k p (RootDatum.rootLattice C)} (hu : u ∈ monomialSpan k p C x ν) :
    Published3.QuantumGroup.barHom k _ h u ∈ monomialSpan k q C y ν := by
  refine (Submodule.span_le.2 ?_ : monomialSpan k p C x ν ≤ (monomialSpan k q C y ν).comap
    (Published3.QuantumGroup.barHom k _ h).toLinearMap) hu
  rintro _ ⟨l, hl, rfl⟩
  refine Submodule.subset_span ⟨l, hl, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => hxy i)

variable {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
  {Θ' : (I →₀ ℤ) → Uq k p (RootDatum.rootLattice C) ⊗[k] Uq k p (RootDatum.rootLattice C)}

/-- The conjugate of the component of degree `ν` lies in `U⁻_ν ⊗ U⁺_ν`. -/
theorem IsQuasiRMatrix.bar_mem_span (hΘ' : IsQuasiRMatrix k p C Θ') (ν : I →₀ ℤ) :
    Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
        (Published3.QuantumGroup.barHom k _ h) (Θ' ν) ∈
      Submodule.span k {t | ∃ x ∈ monomialSpan k q C (F k q _) ν,
        ∃ y ∈ monomialSpan k q C (E k q _) ν, t = x ⊗ₜ[k] y} := by
  have h1 := hΘ'.mem_span ν
  generalize Θ' ν = t at h1
  induction h1 using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    rw [Algebra.TensorProduct.map_tmul]
    exact Submodule.subset_span ⟨_, barHom_mem_monomialSpan h (fun i => by simp) hx, _,
      barHom_mem_monomialSpan h (fun i => by simp) hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- **The conjugate of the quasi-R-matrix is its inverse**: `Θ Θ̄ = 1`, in every degree, for the
image `Θ̄` of the quasi-R-matrix at `q⁻¹` under the bar involution. -/
theorem IsQuasiRMatrix.finsum_mul_bar [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hΘ : IsQuasiRMatrix k q C Θ)
    (hΘ' : IsQuasiRMatrix k p C Θ') (ν : I →₀ ℤ) :
    ∑ᶠ μ, Θ μ * Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
        (Published3.QuantumGroup.barHom k _ h) (Θ' (ν - μ)) = if ν = 0 then 1 else 0 := by
  set η : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
    fun ν => Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
      (Published3.QuantumGroup.barHom k _ h) (Θ' ν) with hη
  have hη0 : ∀ ν, ¬ 0 ≤ ν → η ν = 0 := fun ν hν => eq_zero_of_mem_span hν (hΘ'.bar_mem_span h ν)
  have hΘ0 : ∀ ν, ¬ 0 ≤ ν → Θ ν = 0 := fun ν hν => hΘ.eq_zero hν
  change ∑ᶠ μ, Θ μ * η (ν - μ) = _
  have hneg : ∀ ν, ¬ 0 ≤ ν → ∑ᶠ μ, Θ μ * η (ν - μ) = 0 := fun ν hν => by
    refine (finsum_congr fun μ => ?_).trans finsum_zero
    by_cases hμ : 0 ≤ μ
    · rw [hη0 (ν - μ) fun h => hν (hμ.trans (sub_nonneg.1 h)), mul_zero]
    · rw [hΘ0 μ hμ, zero_mul]
  have hzero : ∑ᶠ μ, Θ μ * η (0 - μ) = 1 := by
    rw [finsum_eq_single _ 0 fun μ hμ => ?_]
    · rw [hΘ.zero, one_mul, sub_zero, hη]
      simp only [hΘ'.zero, map_one]
    · by_cases h0 : 0 ≤ μ
      · rw [hη0 (0 - μ) fun h => hμ (le_antisymm (by simpa using h) h0), mul_zero]
      · rw [hΘ0 μ h0, zero_mul]
  have hrel : ∀ (i : I) (ν : I →₀ ℤ), (1 ⊗ₜ[k] F k q _ i) * η ν +
        (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i)) *
          η (ν - (RootDatum.rootLattice C).root i) =
      η ν * (1 ⊗ₜ[k] F k q _ i) + η (ν - (RootDatum.rootLattice C).root i) *
        (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) := fun i ν => by
    have := congrArg (Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
      (Published3.QuantumGroup.barHom k _ h)) (hΘ'.comul_F_mul ν i)
    simpa using this
  have key : ∀ n : ℕ, ∀ ν : I →₀ ℤ, height ν = n → ν ≠ 0 → ∑ᶠ μ, Θ μ * η (ν - μ) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν hν hν0
      by_cases h0 : 0 ≤ ν
      · have hn : n ≠ 0 := fun hn => hν0 (eq_zero_of_height_eq_zero h0 (by rw [hν, hn]; rfl))
        refine Words.eq_zero_of_mem_tensorSpan_of_commute (ε := F k q (RootDatum.rootLattice C))
          (fun u hu hc => eq_zero_of_mem_wordSpan_E hC hq hn hu hc) ?_ fun i => ?_
        · refine finsum_induction (· ∈ Words.tensorSpan (Uq k q (RootDatum.rootLattice C))
            (Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n)) (zero_mem _)
            (fun _ _ => add_mem) fun μ => ?_
          by_cases hμ : 0 ≤ μ
          · by_cases hμ' : 0 ≤ ν - μ
            · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (height_nonneg hμ)
              obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (height_nonneg hμ')
              have hab : n = a + b := by
                have := map_add height μ (ν - μ)
                rw [add_sub_cancel, hν, ha, hb] at this
                exact_mod_cast this
              rw [hab]
              exact Words.mul_mem_tensorSpan (fun _ hu _ hu' => Words.mul_mem_wordSpan hu hu')
                (hΘ.mem_tensorSpan ha) (mem_tensorSpan_of_mem_span hb (hΘ'.bar_mem_span h _))
            · rw [hη0 _ hμ', mul_zero]
              exact zero_mem _
          · rw [hΘ0 μ hμ, zero_mul]
            exact zero_mem _
        · have h1 := conv_relation hΘ0 hη0 (fun ν => hΘ.comul_F_mul ν i) (hrel i) ν
          have h2 : ∑ᶠ μ, Θ μ * η (ν - (RootDatum.rootLattice C).root i - μ) =
              if ν = (RootDatum.rootLattice C).root i then 1 else 0 := by
            split_ifs with hi
            · rw [hi, sub_self, hzero]
            by_cases h3 : 0 ≤ ν - (RootDatum.rootLattice C).root i
            · refine ih (n - 1) (by omega) _ ?_ (sub_ne_zero.2 hi)
              rw [map_sub, hν, height_root]
              omega
            · exact hneg _ h3
          rw [h2] at h1
          split_ifs at h1
          · rwa [mul_one, one_mul, add_left_inj] at h1
          · rwa [mul_zero, zero_mul, add_zero, add_zero] at h1
      · exact hneg ν h0
  split_ifs with hν
  · rw [hν, hzero]
  · by_cases h0 : 0 ≤ ν
    · exact key (height ν).toNat ν (Int.toNat_of_nonneg (height_nonneg h0)).symm hν
    · exact hneg ν h0

end Uq

end QuantumGroup
