import Canon.NumberTheory.ModularForms.Lattice
import Mathlib.NumberTheory.ModularForms.SlashActions

open Matrix UpperHalfPlane ModularGroup PeriodPair
open scoped MatrixGroups Pointwise ModularForm Modular

noncomputable section

namespace LatticeSanity

/-- The pair `(1, τ)`: the basis `(τ, 1)` of `Λ_τ` listed in the opposite order. -/
def swapPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := LinearIndependent.pair_symm_iff.1 (periodPair τ).indep

/-- The Eisenstein sum `G_k(Λ) = ∑_{ω ∈ Λ} ω^{-k}` (the term `ω = 0` is `0` for `k ≥ 1`; the value
is Lean's `tsum`, `0` when the sum does not converge). -/
def eisensteinSum (k : ℤ) (Λ : Submodule ℤ ℂ) : ℂ := ∑' ω : Λ, (ω : ℂ) ^ (-k)

/-- The homothety `ω₂⁻¹` carries `ℤ ω₁ + ℤ ω₂` to `ℤ (ω₁ / ω₂) + ℤ`. -/
theorem smul_span_pair_eq (ω₁ ω₂ : ℂ) (h2 : ω₂ ≠ 0) :
    (Units.mk0 ω₂ h2)⁻¹ • Submodule.span ℤ {ω₁, ω₂} = Submodule.span ℤ {ω₁ / ω₂, 1} := by
  rw [Units.smul_def, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton,
    smul_eq_mul, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ h2,
    inv_mul_eq_div]

/-- `(c z + d) Λ_{γ z} = Λ_z` for `γ = (a b; c d) ∈ SL(2, ℤ)`. -/
theorem lattice_smul_denom (γ : SL(2, ℤ)) (z : ℍ) :
    Units.mk0 (denom γ z) (denom_ne_zero γ z) • (periodPair (γ • z)).lattice =
      (periodPair z).lattice := by
  have hd : denom γ z = (γ 1 0 : ℂ) * z + γ 1 1 := denom_apply γ z
  have hd0 : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := hd ▸ denom_ne_zero γ z
  have hγ : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [coe_specialLinearGroup_apply]; simp
  have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have e : ((γ 1 0 : ℂ) * z + γ 1 1) * (((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1))
      = (γ 0 0 : ℂ) * z + γ 0 1 := by field_simp
  change Units.mk0 _ _ • Submodule.span ℤ {((γ • z : ℍ) : ℂ), 1} = Submodule.span ℤ {(z : ℂ), 1}
  rw [Units.smul_def, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton,
    smul_eq_mul, smul_eq_mul, mul_one, Units.val_mk0, hγ, hd, e]
  apply le_antisymm <;>
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
    refine ⟨?_, ?_⟩
  · exact Submodule.mem_span_pair.2 ⟨γ 0 0, γ 0 1, by simp [zsmul_eq_mul]⟩
  · exact Submodule.mem_span_pair.2 ⟨γ 1 0, γ 1 1, by simp [zsmul_eq_mul]⟩
  · exact Submodule.mem_span_pair.2 ⟨γ 1 1, -γ 0 1, by
      simp only [zsmul_eq_mul, Int.cast_neg]; linear_combination (z : ℂ) * hdet⟩
  · exact Submodule.mem_span_pair.2 ⟨-γ 1 0, γ 0 0, by
      simp only [zsmul_eq_mul, Int.cast_neg]; linear_combination hdet⟩

/-- The classifying map at `z = ω₁ / ω₂` is the class of `ℤ ω₁ + ℤ ω₂`. -/
theorem latticeClass_mk_div (ω₁ ω₂ : ℂ) (h : 0 < (ω₁ / ω₂).im) :
    ModuliSpace.latticeClass (Quotient.mk _ (UpperHalfPlane.mk (ω₁ / ω₂) h)) =
      Quotient.mk _ (Submodule.span ℤ {ω₁, ω₂}) := by
  have h2 : ω₂ ≠ 0 := by
    rintro rfl
    rw [div_zero, Complex.zero_im] at h
    exact lt_irrefl _ h
  show Quotient.mk _ (periodPair (UpperHalfPlane.mk (ω₁ / ω₂) h)).lattice = _
  exact Quotient.sound (MulAction.orbitRel_apply.2
    (MulAction.mem_orbit_iff.2 ⟨(Units.mk0 ω₂ h2)⁻¹, smul_span_pair_eq ω₁ ω₂ h2⟩))

/-- `(τ, 1)` is an oriented basis of `Λ_τ = ℤ τ + ℤ`. -/
theorem isOrientedBasis_periodPair (τ : ℍ) :
    (periodPair τ).IsOrientedBasis (periodPair τ).lattice := by
  refine ⟨rfl, ?_⟩
  show 0 < ((τ : ℂ) / 1).im
  rw [div_one]
  exact τ.im_pos

/-- `(1, τ)` spans `Λ_τ` but is not an oriented basis of it: `Im (1 / τ) < 0`. -/
theorem not_isOrientedBasis_swapPair (τ : ℍ) :
    ¬ (swapPair τ).IsOrientedBasis (periodPair τ).lattice := by
  intro h
  have h2 := h.im_div_pos
  change 0 < ((1 : ℂ) / τ).im at h2
  rw [one_div, Complex.inv_im] at h2
  have hn : 0 < Complex.normSq (τ : ℂ) := Complex.normSq_pos.2 τ.ne_zero
  have h3 : -(τ : ℂ).im / Complex.normSq (τ : ℂ) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos τ.im_pos) hn
  linarith

/-- Points of `ℍ` in the same `SL(2, ℤ)`-orbit give the same point of `Γ₁ \ ℍ`. -/
theorem moduliSpace_mk_smul (γ : SL(2, ℤ)) (z : ℍ) :
    (Quotient.mk _ (γ • z) : ModuliSpace) = Quotient.mk _ z :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨γ, rfl⟩))

/-- `2i` and `3i` are distinct points of `Γ₁ \ ℍ`. -/
theorem moduliSpace_mk_two_I_ne_three_I :
    (Quotient.mk _ (UpperHalfPlane.mk (2 * Complex.I) (by simp)) : ModuliSpace) ≠
      Quotient.mk _ (UpperHalfPlane.mk (3 * Complex.I) (by simp)) := by
  intro h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
  have hmem : ∀ (t : ℝ) (ht : 1 < t),
      UpperHalfPlane.mk (t * Complex.I) (by simpa using zero_lt_one.trans ht) ∈ 𝒟ᵒ := by
    intro t ht
    refine ⟨?_, ?_⟩
    · change 1 < Complex.normSq (t * Complex.I)
      rw [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, mul_one]
      nlinarith
    · change |(t * Complex.I).re| < 1 / 2
      simp
  have h3 := hmem 3 (by norm_num)
  have h2 := hmem 2 (by norm_num)
  push_cast at h3 h2
  have := eq_smul_self_of_mem_fdo_mem_fdo h3 (by rw [hg]; exact h2)
  rw [hg] at this
  have := congrArg (fun w : ℍ => (w : ℂ).im) this
  norm_num [UpperHalfPlane.coe_mk] at this

/-- For an oriented basis `(ω₁, ω₂)` of `Λ`, the classifying map sends `Γ₁ (ω₁ / ω₂)` to the
homothety class of `Λ`. -/
theorem latticeClass_mk_of_isOrientedBasis {Λ : Submodule ℤ ℂ} {L : PeriodPair}
    (h : L.IsOrientedBasis Λ) :
    ModuliSpace.latticeClass (Quotient.mk _ (UpperHalfPlane.mk (L.ω₁ / L.ω₂) h.im_div_pos)) =
      Quotient.mk _ Λ := by
  exact (latticeClass_mk_div L.ω₁ L.ω₂ h.im_div_pos).trans (congrArg (Quotient.mk _) h.lattice_eq)

/-- Every lattice is homothetic to some `Λ_z`: the classifying map hits every lattice class. -/
theorem latticeClass_surjective (L : PeriodPair) :
    ∃ x : ModuliSpace, x.latticeClass = Quotient.mk _ L.lattice := by
  have h2 : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
  have h1 : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have him : (L.ω₁ / L.ω₂).im ≠ 0 := by
    intro h0
    have hr : L.ω₁ / L.ω₂ = ((L.ω₁ / L.ω₂).re : ℂ) :=
      Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact h0)
    have hm : L.ω₁ / L.ω₂ * L.ω₂ = L.ω₁ := by field_simp
    have := LinearIndependent.pair_iff.1 L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
      rw [one_smul, Complex.real_smul, Complex.ofReal_neg, ← hr, neg_mul, hm]; ring)
    exact one_ne_zero this.1
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hpos' : 0 < (L.ω₂ / L.ω₁).im := by
      rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.2 hneg) (Complex.normSq_pos.2 (div_ne_zero h1 h2))
    refine ⟨Quotient.mk _ (UpperHalfPlane.mk _ hpos'), ?_⟩
    rw [latticeClass_mk_div L.ω₂ L.ω₁ hpos', Set.pair_comm]
    rfl
  · exact ⟨Quotient.mk _ (UpperHalfPlane.mk _ hpos), latticeClass_mk_div L.ω₁ L.ω₂ hpos⟩

/-- For a homothety-invariant lattice function `F`, the modular function it defines takes the
value `F (Λ_z)` at `Γ₁ z`. -/
theorem ofLatticeFunction_mk {F : Submodule ℤ ℂ → ℂ} (hF : IsLatticeFunctionOfWeight 0 F)
    (z : ℍ) : ModuliSpace.ofLatticeFunction F (Quotient.mk _ z) = F (periodPair z).lattice := by
  have h : MulAction.orbitRel ℂˣ (Submodule ℤ ℂ)
      (Quotient.out (Quotient.mk'' (periodPair z).lattice :
        MulAction.orbitRel.Quotient ℂˣ (Submodule ℤ ℂ))) (periodPair z).lattice :=
    Quotient.mk_out' _
  obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
  have hFc := hF (periodPair z) c
  rw [neg_zero, zpow_zero, one_mul] at hFc
  change F (Quotient.out (Quotient.mk'' (periodPair z).lattice :
    MulAction.orbitRel.Quotient ℂˣ (Submodule ℤ ℂ))) = _
  rw [← hc]
  exact hFc

/-- For a homothety-invariant `F` and an oriented basis `(ω₁, ω₂)` of `Λ`, the modular function of
`F` takes the value `F (Λ)` at `Γ₁ (ω₁ / ω₂)`. -/
theorem ofLatticeFunction_mk_of_isOrientedBasis {F : Submodule ℤ ℂ → ℂ}
    (hF : IsLatticeFunctionOfWeight 0 F) {Λ : Submodule ℤ ℂ} {L : PeriodPair}
    (h : L.IsOrientedBasis Λ) :
    ModuliSpace.ofLatticeFunction F
      (Quotient.mk _ (UpperHalfPlane.mk (L.ω₁ / L.ω₂) h.im_div_pos)) = F Λ := by
  have h2 : L.ω₂ ≠ 0 := by
    intro h0
    have := h.im_div_pos
    rw [h0, div_zero, Complex.zero_im] at this
    exact lt_irrefl _ this
  rw [ofLatticeFunction_mk hF]
  have hFc := hF L (Units.mk0 L.ω₂ h2)⁻¹
  rw [neg_zero, zpow_zero, one_mul] at hFc
  exact (congrArg F (smul_span_pair_eq L.ω₁ L.ω₂ h2)).symm.trans
    (hFc.trans (congrArg F h.lattice_eq))

/-- A function on `Γ₁ \ ℍ`, pulled back to `ℍ`, is invariant under Mathlib's weight-`0` slash
action of `SL(2, ℤ)`: it is a `SlashInvariantForm 𝒮ℒ 0`. -/
theorem slash_zero_moduliSpace (f : ModuliSpace → ℂ) (γ : SL(2, ℤ)) :
    (fun z : ℍ => f (Quotient.mk _ z)) ∣[(0 : ℤ)] γ = fun z : ℍ => f (Quotient.mk _ z) := by
  ext z
  simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, moduliSpace_mk_smul]

/-- The Eisenstein sum `G_k(Λ) = ∑ ω^{-k}` is a lattice function of weight `k`. -/
theorem isLatticeFunctionOfWeight_eisensteinSum (k : ℤ) :
    IsLatticeFunctionOfWeight k (eisensteinSum k) := by
  intro L c
  unfold eisensteinSum
  rw [Units.smul_def, ← tsum_mul_left]
  let e : L.lattice ≃ ↥((c : ℂ) • L.lattice) :=
    { toFun := fun x => ⟨(c : ℂ) • (x : ℂ), Submodule.smul_mem_pointwise_smul _ _ _ x.2⟩
      invFun := fun y => ⟨(c : ℂ)⁻¹ • (y : ℂ), by
        obtain ⟨x, hx, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 y.2
        rw [← hxy, inv_smul_smul₀ c.ne_zero]
        exact hx⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul₀ c.ne_zero (x : ℂ))
      right_inv := fun y => Subtype.ext (smul_inv_smul₀ c.ne_zero (y : ℂ)) }
  rw [← e.tsum_eq]
  congr 1
  funext x
  change ((c : ℂ) * x) ^ (-k) = _
  rw [mul_zpow]

/-- A nonzero constant is not a lattice function of weight `1`. -/
theorem not_isLatticeFunctionOfWeight_one_const :
    ¬ IsLatticeFunctionOfWeight 1 (fun _ => 1) := by
  intro h
  have := h (periodPair UpperHalfPlane.I) (Units.mk0 2 two_ne_zero)
  norm_num [Units.val_mk0] at this

/-- A lattice function `F` of weight `k` gives `f (z) = F (Λ_z)` with `f ∣[k] γ = f` for all
`γ ∈ SL(2, ℤ)`, i.e. `f (γ z) = (c z + d) ^ k f (z)`: Zagier's equation (2). -/
theorem slash_latticeFunction (k : ℤ) {F : Submodule ℤ ℂ → ℂ}
    (hF : IsLatticeFunctionOfWeight k F) (γ : SL(2, ℤ)) :
    (fun z : ℍ => F (periodPair z).lattice) ∣[k] γ = fun z : ℍ => F (periodPair z).lattice := by
  ext z
  simp only [ModularForm.SL_slash_apply]
  have h := hF (periodPair (γ • z)) (Units.mk0 (denom γ z) (denom_ne_zero γ z))
  rw [lattice_smul_denom, Units.val_mk0] at h
  rw [h, mul_comm]

end LatticeSanity
