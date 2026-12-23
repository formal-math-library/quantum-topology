import Canon.Lemmas.FrobeniusSchur.LoopConj
import Canon.Lemmas.TensorCat.DimensionSignature
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.LowRank.GaloisSymmetry
import Canon.Lemmas.TensorCat.ModularGaussSum

/-!
# Higher Gauss sums and Galois conjugates

Let `C` be a modular category with dimensions `d`, twists `θ`, a square root `D` of the global
dimension and a cube root `γ` of the quotient of the Gauss sum `τ = ∑ d ² θ` by `D`.  For a
field automorphism `σ` let `c` be the label with `σ (d i) = s i c / s 0 c`.  The Galois symmetry
of Dong, Lin and Ng gives `θ c = γ / σ² γ` and, for an exponent `n` with `σ (θ ^ n) = θ` at all
labels, the formula `τ_n = D² / σ D² * θ c ^ n * σ τ` of Ng, Schopieray and Wang, from which
Ng, Rowell, Wang and Zhang read off the higher central charges.

* `TensorCat.IsModular.exists_galois_gaussSum`: the label and the formula;
* `TensorCat.IsModular.eq_of_sMatrix_div_eq`,
  `TensorCat.IsModular.existsUnique_galois_label`: the label is unique;
* `TensorCat.IsModular.norm_map_gaussSum`: the absolute value of `σ τ`;
* `TensorCat.IsModular.exists_galois_centralCharge`: the higher central charges.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory ComplexConjugate

section Field

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C] [Fintype (SimpleClass C)]

/-- **Galois conjugates and higher Gauss sums.**  A field automorphism `σ` sends the dimensions
to a character given by a label `c` with twist `γ / σ² γ`, and it relates the Gauss sums. -/
theorem IsModular.exists_galois_gaussSum {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {D γ : k}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2)
    (hγ : γ ^ 3 * D =
      ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 * twistScalar k θ x.out)
    (σ : k ≃+* k) :
    ∃ c : SimpleClass C,
      (∀ i, σ (ribbonScalarDim k θ i.out) =
        sMatrix k θ i c / sMatrix k θ (SimpleClass.unit k C) c) ∧
      twistScalar k θ c.out = γ / σ (σ γ) ∧
      ∀ n : ℤ, (∀ i : SimpleClass C, σ (twistScalar k θ i.out ^ n) = twistScalar k θ i.out) →
        ∑ i : SimpleClass C, ribbonScalarDim k θ i.out ^ 2 * twistScalar k θ i.out ^ n =
          D ^ 2 / σ (D ^ 2) * twistScalar k θ c.out ^ n *
            σ (∑ i : SimpleClass C, ribbonScalarDim k θ i.out ^ 2 * twistScalar k θ i.out) := by
  classical
  have hpre := h.1.2.isPremodularData k
  have hdet := h.isUnit_det_sMatrix k
  obtain ⟨π, ε, hε, hS, hθ⟩ := h.exists_perm_sign_galois k hD hγ σ
  have hε0 : ∀ x, ε x ≠ 0 := fun x => by rcases hε x with e | e <;> rw [e] <;> norm_num
  have hc : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero hdet hpre.hdual hpre.hN1 hpre.hfrob hpre.hcomm hpre.hS
      hpre.hsymm hpre.hone hpre.hSdual hpre.hd hpre.hddual hpre.hd1
  have hD0 : D ≠ 0 := by
    intro h0
    exact hc (by rw [← hD, h0, zero_pow two_ne_zero])
  have hγ0 : γ ≠ 0 := by
    intro h0
    refine (h.isUnit_gaussSum_one k).ne_zero ?_
    rw [IsPremodular.gaussSum_eq_sum k h.1]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (hγ.symm.trans (by rw [h0]; ring))
    simp [mul_comm]
  set o := SimpleClass.unit k C with ho
  set c := π o with hcdef
  -- the twist of the label
  have hg : twistScalar k θ c.out = γ / σ (σ γ) := by
    have h1 := hθ o
    rw [hpre.hθ1, one_div, map_inv₀, map_inv₀, ← hcdef, eq_div_iff hγ0] at h1
    rw [← h1]; ring
  -- the twist of the image of a label
  have hπ : ∀ x, twistScalar k θ (π x).out =
      twistScalar k θ c.out * σ (σ (twistScalar k θ x.out)) := by
    intro x
    have h1 := hθ x
    rw [map_div₀, map_div₀, eq_div_iff hγ0] at h1
    rw [hg, ← h1]; ring
  -- the dimension of the image of a label
  have hdim : ∀ x, ribbonScalarDim k θ (π x).out ^ 2 =
      D ^ 2 / σ (D ^ 2) * σ (ribbonScalarDim k θ x.out ^ 2) := by
    intro x
    have h1 := congrArg (· ^ 2) (hS x o)
    simp only [hpre.hone, map_div₀, mul_pow, div_pow, map_pow] at h1 ⊢
    have h2 : ε x ^ 2 = 1 := by rcases hε x with e | e <;> rw [e] <;> norm_num
    have hσD : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
    rw [h2, one_mul] at h1
    field_simp at h1 ⊢
    linear_combination -h1
  refine ⟨c, fun i => ?_, hg, fun n hn => ?_⟩
  · have h1 := hS o i
    have h2 := hS o o
    rw [hpre.hsymm o i, hpre.hone, ← hcdef, hpre.hsymm c i, map_div₀] at h1
    rw [hpre.hone, hpre.hd1, hpre.hone, ← hcdef, map_div₀, map_one] at h2
    rw [hpre.hsymm o c, hpre.hone]
    have hσD : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
    have hdc := hpre.hd c
    have hεo := hε0 o
    field_simp at h1 h2 ⊢
    refine mul_left_cancel₀ (mul_ne_zero hεo hD0) ?_
    linear_combination (ε o * ribbonScalarDim k θ c.out) * h1 -
      (ε o * sMatrix k θ i c) * h2
  · rw [← Equiv.sum_comp π, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hdim, hπ, mul_zpow, ← map_zpow₀ σ, ← map_zpow₀ σ, hn x, map_mul]
    ring

/-- The characters of the fusion rules given by different labels are different. -/
theorem IsModular.eq_of_sMatrix_div_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {c c' : SimpleClass C}
    (he : ∀ i, sMatrix k θ i c / sMatrix k θ (SimpleClass.unit k C) c =
      sMatrix k θ i c' / sMatrix k θ (SimpleClass.unit k C) c') : c = c' := by
  classical
  have hpre := h.1.2.isPremodularData k
  have hdet := h.isUnit_det_sMatrix k
  by_contra hne
  have h1 := hpre.sum_S_mul_S_dual hdet c c'
  rw [if_neg hne] at h1
  have h2 := (hpre.sum_S_mul_S_dual hdet c c).trans (if_pos rfl)
  have hc : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero hdet hpre.hdual hpre.hN1 hpre.hfrob hpre.hcomm hpre.hS
      hpre.hsymm hpre.hone hpre.hSdual hpre.hd hpre.hddual hpre.hd1
  have h3 : ∀ v, sMatrix k θ c' v =
      ribbonScalarDim k θ c'.out / ribbonScalarDim k θ c.out * sMatrix k θ c v := by
    intro v
    have h4 := he v
    rw [hpre.hsymm (SimpleClass.unit k C) c, hpre.hsymm (SimpleClass.unit k C) c', hpre.hone,
      hpre.hone, hpre.hsymm v c, hpre.hsymm v c'] at h4
    have := hpre.hd c
    have := hpre.hd c'
    field_simp at h4 ⊢
    linear_combination -h4
  refine mul_ne_zero (div_ne_zero (hpre.hd c') (hpre.hd c)) hc ?_
  rw [← h2, Finset.mul_sum, ← h1]
  exact Finset.sum_congr rfl fun v _ => by rw [h3]; ring

/-- A field automorphism sends the dimensions to the character of exactly one label. -/
theorem IsModular.existsUnique_galois_label {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (σ : k ≃+* k) :
    ∃! c : SimpleClass C, ∀ i, σ (ribbonScalarDim k θ i.out) =
      sMatrix k θ i c / sMatrix k θ (SimpleClass.unit k C) c := by
  classical
  have hpre := h.1.2.isPremodularData k
  have hc : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero (h.isUnit_det_sMatrix k) hpre.hdual hpre.hN1 hpre.hfrob
      hpre.hcomm hpre.hS hpre.hsymm hpre.hone hpre.hSdual hpre.hd hpre.hddual hpre.hd1
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2) two_pos
  have hD0 : D ≠ 0 := fun h0 => hc (by rw [← hD, h0, zero_pow two_ne_zero])
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 * twistScalar k θ x.out) / D) three_pos
  obtain ⟨c, hc', -, -⟩ :=
    h.exists_galois_gaussSum k hD (by rw [hγ, div_mul_cancel₀ _ hD0]) σ
  exact ⟨c, hc', fun c' h' =>
    h.eq_of_sMatrix_div_eq k fun i => by rw [← h' i, hc' i]⟩

omit [IsAlgClosed k] [CharZero k] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C] in
/-- A field automorphism that raises a primitive root of unity of the order `N` of the T-matrix
to a power prime to `N` maps the inverse power of every twist to the twist. -/
theorem map_twistScalar_zpow [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (σ : k ≃+* k)
    {ζ : k} (hζ : IsPrimitiveRoot ζ (orderOf (twistMatrix k θ)))
    [NeZero (orderOf (twistMatrix k θ))] {m n : ℤ} (hσ : σ ζ = ζ ^ m)
    (hmn : m * n ≡ 1 [ZMOD (orderOf (twistMatrix k θ) : ℤ)]) (i : SimpleClass C) :
    σ (twistScalar k θ i.out ^ n) = twistScalar k θ i.out := by
  have hθ := twistScalar_pow_orderOf_diagonal k θ i
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hθ
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne _)
  rw [← hj, map_zpow₀, map_pow, hσ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  obtain ⟨q, hq⟩ := hmn.symm.dvd
  have hexp : m * (j : ℤ) * n = (j : ℤ) + (orderOf (twistMatrix k θ) : ℤ) * (q * j) := by
    linear_combination (j : ℤ) * hq
  rw [← mul_assoc, hexp, zpow_add₀ hζ0, zpow_mul, zpow_natCast ζ (orderOf _),
    hζ.pow_eq_one, one_zpow, mul_one]

end Field

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [Fintype (SimpleClass C)]

/-- The absolute value of the image of the Gauss sum of a modular category under a field
automorphism `σ` is the square root of the image of the global dimension. -/
theorem IsModular.norm_map_gaussSum {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (σ : ℂ ≃+* ℂ) :
    ‖σ (∑ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ^ 2 * twistScalar ℂ θ i.out)‖ =
      Real.sqrt (σ (globalDim ℂ C)).re := by
  classical
  have hpre := h.1.2.isPremodularData ℂ
  have hdim := h.1.2.globalDim_eq_sum ℂ
  obtain ⟨r, hr, hrσ⟩ := exists_pos_ringEquiv_eq_of_isTotallyPositiveB
    (isTotallyPositive_globalDim ℂ C) σ
  obtain ⟨hg, hgeq⟩ := re_pos_and_eq_of_isTotallyPositiveB (isTotallyPositive_globalDim ℂ C)
  obtain ⟨π, ε, hε, hS⟩ := hpre.exists_perm_sign_map_div (h.isUnit_det_sMatrix ℂ)
    (D := ((Real.sqrt (globalDim ℂ C).re : ℝ) : ℂ))
    (by rw [← Complex.ofReal_pow, Real.sq_sqrt hg.le, ← hgeq, hdim]) σ
  -- the conjugates of the squares of the dimensions are real
  have hreal : ∀ i : SimpleClass C, conj (σ (ribbonScalarDim ℂ θ i.out ^ 2)) =
      σ (ribbonScalarDim ℂ θ i.out ^ 2) := by
    intro i
    have h1 := congrArg (· ^ 2) (hS i (SimpleClass.unit ℂ C))
    have h2 : ε i ^ 2 = 1 := by rcases hε i with e | e <;> rw [e] <;> norm_num
    simp only [hpre.hone, map_div₀, mul_pow, div_pow, h2, one_mul, ← map_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt hg.le] at h1
    rw [← hgeq, hrσ] at h1
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [div_eq_iff hr0] at h1
    rw [h1, map_mul, map_div₀, map_pow, h.1.conj_ribbonScalarDim, Complex.conj_ofReal]
    congr 2
    rw [hgeq, Complex.conj_ofReal]
  have hθ : ∀ i : SimpleClass C,
      conj (σ (twistScalar ℂ θ i.out)) = σ (twistScalar ℂ θ i.out)⁻¹ := by
    intro i
    have hN := (h.isOfFinOrder_diagonal_twistScalar ℂ).orderOf_pos
    have h1 := congrArg σ (twistScalar_pow_orderOf_diagonal ℂ θ i)
    rw [map_pow, map_one] at h1
    rw [map_inv₀, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h1 hN.ne')]
  have hconj : conj (σ (∑ i : SimpleClass C,
      ribbonScalarDim ℂ θ i.out ^ 2 * twistScalar ℂ θ i.out)) = σ (gaussSum ℂ θ (-1)) := by
    rw [IsPremodular.gaussSum_eq_sum ℂ h.1, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, map_mul, hreal, hθ, map_mul, mul_comm]
      simp
  have h1 : gaussSum ℂ θ 1 =
      ∑ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ^ 2 * twistScalar ℂ θ i.out := by
    rw [IsPremodular.gaussSum_eq_sum ℂ h.1]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have key := congrArg σ (h.globalDim_eq_gaussSum_mul_gaussSum ℂ)
  rw [map_mul, h1, ← hconj, Complex.mul_conj, hrσ, Complex.ofReal_inj] at key
  rw [hrσ, Complex.ofReal_re, key, Complex.norm_def]

/-- The quotient of the Gauss sum of a modular category by its absolute value is a root of
unity. -/
theorem IsModular.isOfFinOrder_gaussSum_div_norm {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) :
    IsOfFinOrder (gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ)) := by
  classical
  have hτ : gaussSum ℂ θ 1 ≠ 0 := (h.isUnit_gaussSum_one ℂ).ne_zero
  have h1 : gaussSum ℂ θ 1 =
      ∑ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ^ 2 * twistScalar ℂ θ i.out := by
    rw [IsPremodular.gaussSum_eq_sum ℂ h.1]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hn := h.norm_map_gaussSum (RingEquiv.refl ℂ)
  rw [RingEquiv.refl_apply, RingEquiv.refl_apply, ← h1] at hn
  obtain ⟨hg, hgeq⟩ := re_pos_and_eq_of_isTotallyPositiveB (isTotallyPositive_globalDim ℂ C)
  have hsq : (gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ)) ^ 2 =
      gaussSum ℂ θ 1 / gaussSum ℂ θ (-1) := by
    have hn0 : (‖gaussSum ℂ θ 1‖ : ℂ) ^ 2 = gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) := by
      rw [← h.globalDim_eq_gaussSum_mul_gaussSum ℂ, hn, ← Complex.ofReal_pow,
        Real.sq_sqrt hg.le, ← hgeq]
    rw [div_pow, hn0, sq, mul_div_mul_left _ _ hτ]
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (h.isOfFinOrder_gaussSum_div_gaussSum ℂ)
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2 * m, by omega, by rw [pow_mul, hsq, hpow]⟩

/-- **Higher central charges.**  For a field automorphism `σ` of `ℂ`, an exponent `n` with
`σ (θ ^ n) = θ` at all labels and a cube root `γ` of the central charge `ξ = τ / |τ|`, the sum
`τ_n` is not zero, it is given by the formula of Ng, Schopieray and Wang, and `τ_n / |τ_n|` is
the product of `σ τ / √(σ dim)` and `(γ / σ² γ) ^ n`, the first factor being the sign of
`σ √dim` times `σ ξ`, a root of unity. -/
theorem IsModular.exists_galois_centralCharge {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    (σ : ℂ ≃+* ℂ) {γ : ℂ} {n : ℤ}
    (hn : ∀ i : SimpleClass C, σ (twistScalar ℂ θ i.out ^ n) = twistScalar ℂ θ i.out)
    (hγ : γ ^ 3 = gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ)) :
    ∃ c : SimpleClass C,
      (∀ i, σ (ribbonScalarDim ℂ θ i.out) =
        sMatrix ℂ θ i c / sMatrix ℂ θ (SimpleClass.unit ℂ C) c) ∧
      (∑ i : SimpleClass C, twistScalar ℂ θ i.out ^ n * ribbonScalarDim ℂ θ i.out ^ 2 =
          globalDim ℂ C / σ (globalDim ℂ C) * twistScalar ℂ θ c.out ^ n *
            σ (gaussSum ℂ θ 1)) ∧
      (∑ i : SimpleClass C, twistScalar ℂ θ i.out ^ n * ribbonScalarDim ℂ θ i.out ^ 2 ≠ 0) ∧
      twistScalar ℂ θ c.out = γ / σ (σ γ) ∧
      (∑ i : SimpleClass C, twistScalar ℂ θ i.out ^ n * ribbonScalarDim ℂ θ i.out ^ 2) /
          (‖∑ i : SimpleClass C,
            twistScalar ℂ θ i.out ^ n * ribbonScalarDim ℂ θ i.out ^ 2‖ : ℂ) =
        σ (gaussSum ℂ θ 1) / (Real.sqrt (σ (globalDim ℂ C)).re : ℂ) *
          (γ ^ n / σ (σ γ) ^ n) ∧
      σ (gaussSum ℂ θ 1) / (Real.sqrt (σ (globalDim ℂ C)).re : ℂ) =
        ((SignType.sign (σ (Real.sqrt (globalDim ℂ C).re : ℂ)).re : SignType) : ℂ) *
          σ (gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ)) ∧
      IsOfFinOrder (σ (gaussSum ℂ θ 1) / (Real.sqrt (σ (globalDim ℂ C)).re : ℂ)) := by
  classical
  have hτ : gaussSum ℂ θ 1 ≠ 0 := (h.isUnit_gaussSum_one ℂ).ne_zero
  have h1 : gaussSum ℂ θ 1 =
      ∑ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ^ 2 * twistScalar ℂ θ i.out := by
    rw [IsPremodular.gaussSum_eq_sum ℂ h.1]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  obtain ⟨hg, hgeq⟩ := re_pos_and_eq_of_isTotallyPositiveB (isTotallyPositive_globalDim ℂ C)
  obtain ⟨r, hr, hrσ⟩ := exists_pos_ringEquiv_eq_of_isTotallyPositiveB
    (isTotallyPositive_globalDim ℂ C) σ
  obtain ⟨s, hs0, hs⟩ := exists_ne_zero_ringEquiv_sqrt_eq (isTotallyPositive_globalDim ℂ C) σ
  have hn1 := h.norm_map_gaussSum (RingEquiv.refl ℂ)
  rw [RingEquiv.refl_apply, RingEquiv.refl_apply, ← h1] at hn1
  have hnσ := h.norm_map_gaussSum σ
  rw [← h1, hrσ, Complex.ofReal_re] at hnσ
  have hD : ((Real.sqrt (globalDim ℂ C).re : ℝ) : ℂ) ^ 2 = globalDim ℂ C := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hg.le, ← hgeq]
  have hD0 : ((Real.sqrt (globalDim ℂ C).re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hg).ne'
  obtain ⟨c, hc, hθc, hsum⟩ := h.exists_galois_gaussSum ℂ
    (D := ((Real.sqrt (globalDim ℂ C).re : ℝ) : ℂ)) (γ := γ)
    (by rw [hD, h.1.2.globalDim_eq_sum ℂ])
    (by rw [hγ, ← h1, hn1, div_mul_cancel₀ _ hD0]) σ
  have hτn := hsum n hn
  rw [hD, ← h1] at hτn
  simp only [mul_comm (twistScalar ℂ θ _ ^ n) (ribbonScalarDim ℂ θ _ ^ 2)]
  have hσγ : γ ^ n / σ (σ γ) ^ n = twistScalar ℂ θ c.out ^ n := by rw [hθc, div_zpow]
  have hγ0 : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, eq_comm, div_eq_zero_iff] at hγ
    exact hτ (hγ.resolve_right (by simpa using hτ))
  have hgn : ‖twistScalar ℂ θ c.out ^ n‖ = 1 := by
    rw [norm_zpow, Complex.norm_eq_one_of_pow_eq_one (twistScalar_pow_orderOf_diagonal ℂ θ c)
      (h.isOfFinOrder_diagonal_twistScalar ℂ).orderOf_pos.ne', one_zpow]
  have hnorm : ‖globalDim ℂ C / σ (globalDim ℂ C) * twistScalar ℂ θ c.out ^ n *
      σ (gaussSum ℂ θ 1)‖ = (globalDim ℂ C).re / r * Real.sqrt r := by
    rw [norm_mul, norm_mul, hgn, mul_one, norm_div, hrσ, hnσ, hgeq, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hg.le, Real.norm_of_nonneg hr.le, Complex.ofReal_re]
  have hsqr : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hsig : σ (gaussSum ℂ θ 1) / (Real.sqrt (σ (globalDim ℂ C)).re : ℂ) =
      ((SignType.sign (σ (Real.sqrt (globalDim ℂ C).re : ℂ)).re : SignType) : ℂ) *
        σ (gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ)) := by
    have hs2 : s ^ 2 = r := by
      have h2 := congrArg σ hD
      rw [map_pow, hs, hrσ] at h2
      exact_mod_cast h2
    rw [hn1, map_div₀, hs, hrσ, Complex.ofReal_re, Complex.ofReal_re, ← hs2, Real.sqrt_sq_eq_abs]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    rcases lt_or_gt_of_ne hs0 with hlt | hlt
    · rw [sign_neg hlt, abs_of_neg hlt, Complex.ofReal_neg]
      simp [div_neg]
    · rw [sign_pos hlt, abs_of_pos hlt]
      simp
  refine ⟨c, hc, hτn, ?_, hθc, ?_, hsig, ?_⟩
  · intro h0
    rw [h0, eq_comm] at hτn
    have := congrArg norm hτn
    rw [hnorm, norm_zero] at this
    exact (mul_pos (div_pos hg hr) (Real.sqrt_pos.mpr hr)).ne' this
  · rw [hτn, hnorm, hσγ, hrσ, Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_div, ← hgeq]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hg0 : globalDim ℂ C ≠ 0 := by
      rw [hgeq]; exact Complex.ofReal_ne_zero.mpr hg.ne'
    field_simp
  · rw [hsig]
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h.isOfFinOrder_gaussSum_div_norm
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * m, by omega, ?_⟩
    rw [mul_pow, ← map_pow σ, mul_comm 2 m, pow_mul (gaussSum ℂ θ 1 / _) m 2, hpow, one_pow,
      map_one, mul_one, mul_comm m 2, pow_mul, hs, Complex.ofReal_re]
    rcases lt_or_gt_of_ne hs0 with hlt | hlt
    · simp [sign_neg hlt]
    · simp [sign_pos hlt]

end Complex

end TensorCat
