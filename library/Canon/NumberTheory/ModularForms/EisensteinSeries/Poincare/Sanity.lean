import Canon.NumberTheory.ModularForms.EisensteinSeries.Poincare
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.Modular

open Matrix
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

namespace ModularForm.PoincareSanity

/-- Degenerate case `Γ₀ = Γ`: there is one coset, and the Poincaré series is `v₀` itself. -/
theorem poincareSeries_top {G : Type*} [Group G] [SlashAction ℤ G (ℍ → ℂ)] (k : ℤ)
    (v₀ : ℍ → ℂ) (hv₀ : ∀ h ∈ (⊤ : Subgroup G), v₀ ∣[k] h = v₀) :
    poincareSeries k ⊤ v₀ hv₀ = v₀ := by
  funext z
  have hsub : ∀ c : Quotient (QuotientGroup.rightRel (⊤ : Subgroup G)),
      c = Quotient.mk _ (1 : G) := by
    intro c
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _))
  rw [poincareSeries, tsum_eq_single (Quotient.mk _ (1 : G)) (fun c hc ↦ absurd (hsub c) hc)]
  simp

/-- The Poincaré series of a `Γ₀ ⊆ SL(2, ℤ)` is invariant under the weight-`k` action of
`SL(2, ℤ)` (summability is not needed: right translation permutes the cosets). -/
theorem poincareSeries_slash_SL (k : ℤ) (Γ₀ : Subgroup SL(2, ℤ)) (v₀ : ℍ → ℂ)
    (hv₀ : ∀ h ∈ Γ₀, v₀ ∣[k] h = v₀) (g : SL(2, ℤ)) :
    poincareSeries k Γ₀ v₀ hv₀ ∣[k] g = poincareSeries k Γ₀ v₀ hv₀ := by
  funext z
  let e : Quotient (QuotientGroup.rightRel Γ₀) ≃ Quotient (QuotientGroup.rightRel Γ₀) :=
    Quotient.congr (Equiv.mulRight g) fun a b ↦ by
      refine QuotientGroup.rightRel_apply.trans (Iff.trans ?_ QuotientGroup.rightRel_apply.symm)
      simp [mul_assoc]
  rw [ModularForm.SL_slash_apply]
  simp only [poincareSeries]
  rw [← tsum_mul_right]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun c ↦ ?_
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
  show (v₀ ∣[k] γ) (g • z) * _ = (v₀ ∣[k] (γ * g)) z
  rw [SlashAction.slash_mul, ModularForm.SL_slash_apply (v₀ ∣[k] γ) g z]

end ModularForm.PoincareSanity

namespace EisensteinSeries.PoincareSanity

/-- The stabiliser `Γ_∞` of `∞` in `SL(2, ℤ)`, as in `poincareE`. -/
abbrev gammaInfty : Subgroup SL(2, ℤ) :=
  (MulAction.stabilizer (GL (Fin 2) ℝ) (OnePoint.infty : OnePoint ℝ)).comap
    (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)

/-- The bottom row `(c, d)` of `γ ∈ SL(2, ℤ)`. -/
abbrev row (γ : SL(2, ℤ)) : Fin 2 → ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1

/-- The coprime pairs `(c, d)` with `c > 0`, or `c = 0` and `d > 0`. -/
def posCoprime : Set (Fin 2 → ℤ) :=
  {v | IsCoprime (v 0) (v 1) ∧ (0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1))}

/-- The pairs `(c, d)` with `c > 0`, or `c = 0` and `d > 0`. -/
def posSet : Set (Fin 2 → ℤ) := {v | 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1)}

/-- The representative of `±v` in `posSet`. -/
def nrm (v : Fin 2 → ℤ) : Fin 2 → ℤ := if 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1) then v else -v

lemma mem_gammaInfty {γ : SL(2, ℤ)} : γ ∈ gammaInfty ↔ γ 1 0 = 0 := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, OnePoint.smul_infty_eq_self_iff]
  simp [algebraMap_int_eq]

lemma ne_zero_of_coprime {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) :
    ¬ (v 0 = 0 ∧ v 1 = 0) := by
  rintro ⟨h0, h1⟩
  rw [h0, h1] at hv
  exact not_isCoprime_zero_zero hv

lemma nrm_eq_or (v : Fin 2 → ℤ) : nrm v = v ∨ nrm v = -v := by
  unfold nrm
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma nrm_of_pos {v : Fin 2 → ℤ} (hv : 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1)) : nrm v = v := if_pos hv

lemma nrm_neg {v : Fin 2 → ℤ} (hv : ¬ (v 0 = 0 ∧ v 1 = 0)) : nrm (-v) = nrm v := by
  unfold nrm
  simp only [Pi.neg_apply]
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rfl
  · exact neg_neg v
  · exfalso; omega

lemma nrm_mem {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) : nrm v ∈ posCoprime := by
  have hne := ne_zero_of_coprime hv
  simp only [posCoprime, Set.mem_ofPred_eq, nrm]
  split_ifs with h
  · exact ⟨hv, h⟩
  · simp only [Pi.neg_apply, IsCoprime.neg_neg_iff]
    exact ⟨hv, by omega⟩

lemma eisSummand_neg {k : ℤ} (hk : Even k) (v : Fin 2 → ℤ) (z : ℍ) :
    eisSummand k (-v) z = eisSummand k v z := by
  simp only [eisSummand, Pi.neg_apply, Int.cast_neg]
  rw [show -(v 0 : ℂ) * z + -(v 1 : ℂ) = -((v 0 : ℂ) * z + v 1) by ring, hk.neg.neg_zpow]

lemma eisSummand_nrm {k : ℤ} (hk : Even k) (v : Fin 2 → ℤ) (z : ℍ) :
    eisSummand k (nrm v) z = eisSummand k v z := by
  rcases nrm_eq_or v with h | h <;> rw [h]
  exact eisSummand_neg hk v z

lemma slash_one_apply (k : ℤ) (γ : SL(2, ℤ)) (z : ℍ) :
    ((1 : ℍ → ℂ) ∣[k] γ) z = eisSummand k (row γ) z := by
  rw [ModularForm.SL_slash_apply]
  simp only [Pi.one_apply, one_mul, eisSummand, UpperHalfPlane.denom]
  rfl

lemma row_eq_or_neg {γ δ : SL(2, ℤ)} (h : δ * γ⁻¹ ∈ gammaInfty) :
    row δ = row γ ∨ row δ = -row γ := by
  obtain ⟨h', hh', rfl⟩ : ∃ h' ∈ gammaInfty, δ = h' * γ := ⟨δ * γ⁻¹, h, by group⟩
  have hc : h' 1 0 = 0 := mem_gammaInfty.mp hh'
  obtain ⟨-, hd⟩ | ⟨-, hd⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' (show h' 0 0 * h' 1 1 = 1 by
    have hdet := h'.det_coe
    rwa [det_fin_two, hc, mul_zero, sub_zero] at hdet)
  · left; funext j; simp [row, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
  · right; funext j; simp [row, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]

lemma mem_of_row {γ δ : SL(2, ℤ)} (h : row δ = row γ ∨ row δ = -row γ) :
    δ * γ⁻¹ ∈ gammaInfty := by
  rw [mem_gammaInfty]
  rcases h with h | h <;>
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [row, Pi.neg_apply] at h0 h1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h0, h1]
    ring

lemma exists_row {p : Fin 2 → ℤ} (hp : IsCoprime (p 0) (p 1)) : ∃ g : SL(2, ℤ), row g = p := by
  obtain ⟨g, -, hg⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show p ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from hp)
  exact ⟨g, hg⟩

lemma mk_choose_eq (γ : SL(2, ℤ)) {p : Fin 2 → ℤ} (hp : IsCoprime (p 0) (p 1))
    (hrow : p = row γ ∨ p = -row γ) :
    Quotient.mk (QuotientGroup.rightRel gammaInfty) (exists_row hp).choose =
      Quotient.mk _ γ := by
  have hg := (exists_row hp).choose_spec
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  apply mem_of_row
  rw [hg]
  rcases hrow with rfl | rfl <;> simp

/-- The cosets `Γ_∞ \ SL(2, ℤ)` are in bijection with the positive coprime pairs, through the
bottom row up to sign. -/
def cosetEquiv : Quotient (QuotientGroup.rightRel gammaInfty) ≃ posCoprime where
  toFun c := ⟨nrm (row c.out), nrm_mem (ModularGroup.bottom_row_coprime c.out)⟩
  invFun p := Quotient.mk _ (exists_row p.2.1).choose
  left_inv c :=
    (mk_choose_eq c.out (nrm_mem (ModularGroup.bottom_row_coprime c.out)).1
      (nrm_eq_or _)).trans (Quotient.out_eq c)
  right_inv p := by
    apply Subtype.ext
    have hg := (exists_row p.2.1).choose_spec
    have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq
      (Quotient.mk (QuotientGroup.rightRel gammaInfty) (exists_row p.2.1).choose)))
    show nrm (row (Quotient.mk (QuotientGroup.rightRel gammaInfty)
      (exists_row p.2.1).choose).out) = p
    set out := (Quotient.mk (QuotientGroup.rightRel gammaInfty) (exists_row p.2.1).choose).out
    rcases row_eq_or_neg hmem with h | h
    · rw [← h, hg]
      exact nrm_of_pos p.2.2
    · have hrow : row out = -(p : Fin 2 → ℤ) := by
        simpa [hg] using (congrArg Neg.neg h).symm
      rw [hrow, nrm_neg (ne_zero_of_coprime p.2.1), nrm_of_pos p.2.2]

/-- Agreement with Mathlib: for even `k ≥ 4` the Poincaré series `E_k` is Mathlib's normalised
Eisenstein series `ModularForm.E`, `½ ∑_{(c, d) = 1} (c z + d)^{-k}`. -/
theorem poincareE_eq_E {k : ℕ} (hk : 3 ≤ k) (hke : Even (k : ℤ)) (z : ℍ) :
    poincareE k hke z = ModularForm.E hk z := by
  have h1 : poincareE k hke z = ∑' p : posCoprime, eisSummand k p z := by
    rw [← cosetEquiv.tsum_eq]
    simp only [poincareE, ModularForm.poincareSeries]
    refine tsum_congr fun c ↦ ?_
    conv_lhs => rw [← Quotient.out_eq c]
    rw [Quotient.lift_mk, slash_one_apply]
    exact (eisSummand_nrm hke _ z).symm
  set g := (gammaSet 1 1 0).indicator (fun v : Fin 2 → ℤ ↦ eisSummand k v z) with hgdef
  have hsum : Summable g :=
    ((summable_norm_eisSummand (by exact_mod_cast hk) z).of_norm).indicator _
  have hpt : ∀ v : Fin 2 → ℤ, posSetᶜ.indicator g (-v) = posSet.indicator g v := by
    intro v
    have hg : g (-v) = g v := by
      simp only [hgdef, Set.indicator, mem_gammaSet_one, Pi.neg_apply, IsCoprime.neg_neg_iff,
        eisSummand_neg hke]
    by_cases h0 : v 0 = 0 ∧ v 1 = 0
    · have hv : v = 0 := funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2]
      subst hv
      simp [hgdef, posSet, Set.indicator, mem_gammaSet_one, not_isCoprime_zero_zero]
    · by_cases hP : v ∈ posSet
      · have hm : -v ∈ posSetᶜ := by
          simp only [posSet, Set.mem_compl_iff, Set.mem_ofPred_eq, Pi.neg_apply] at hP ⊢
          omega
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hP, hg]
      · have hm : -v ∉ posSetᶜ := by
          simp only [posSet, Set.mem_compl_iff, Set.mem_ofPred_eq, Pi.neg_apply, not_not]
            at hP ⊢
          omega
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hP]
  have hpos : posSet ∩ gammaSet 1 1 0 = posCoprime := by
    ext v
    simp [posSet, posCoprime, mem_gammaSet_one, and_comm]
  have h2 : ∑' v : gammaSet 1 1 0, eisSummand k v z =
      2 * ∑' p : posCoprime, eisSummand k p z := by
    have e1 : ∑' v : gammaSet 1 1 0, eisSummand k v z = ∑' v, g v :=
      tsum_subtype (gammaSet 1 1 0) (fun v ↦ eisSummand k v z)
    have e2 : ∑' v : ↥posSetᶜ, g v = ∑' v : posSet, g v := by
      rw [tsum_subtype posSetᶜ g, tsum_subtype posSet g, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
      exact tsum_congr fun v ↦ hpt v
    have e3 : ∑' v : posSet, g v = ∑' p : posCoprime, eisSummand k p z := by
      rw [tsum_subtype posSet g, hgdef, Set.indicator_indicator, hpos,
        ← tsum_subtype posCoprime (fun v ↦ eisSummand k v z)]
    rw [e1, ← hsum.tsum_subtype_add_tsum_subtype_compl posSet, e2, e3]
    ring
  rw [h1, show ModularForm.E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, eisensteinSeries, smul_eq_mul, h2]
  ring

/-- `E_k` is invariant under the weight-`k` action of `SL(2, ℤ)`. -/
theorem poincareE_slash {k : ℤ} (hk : Even k) (g : SL(2, ℤ)) :
    poincareE k hk ∣[k] g = poincareE k hk := by
  unfold poincareE
  exact ModularForm.PoincareSanity.poincareSeries_slash_SL _ _ _ _ g

/-- The period pair `(z, 1)` of `z ∈ ℍ`. -/
def periodPairOf (z : ℍ) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re,
      mul_one, sub_zero, Complex.zero_re]
      at him hre
    have hs : s = 0 := by
      rcases mul_eq_zero.mp him with hs | hs
      · exact hs
      · exact absurd hs z.im_ne_zero
    subst hs
    simpa using hre

/-- Homogeneity: `G_k(c Λ) = c^{-k} G_k(Λ)` for `c ≠ 0`. -/
theorem latticeG_map_mul (k : ℕ) (Λ : Submodule ℤ ℂ) {c : ℂ} (hc : c ≠ 0) :
    latticeG k (Λ.map (LinearMap.mulLeft ℤ c)) = (c ^ k)⁻¹ * latticeG k Λ := by
  have hinj : Function.Injective (LinearMap.mulLeft ℤ c) := fun a b h ↦ by
    simpa [hc] using h
  unfold latticeG
  rw [← (Submodule.equivMapOfInjective _ hinj Λ).toEquiv.tsum_eq]
  simp only [LinearEquiv.coe_toEquiv, Submodule.coe_equivMapOfInjective_apply,
    LinearMap.mulLeft_apply, mul_pow, mul_inv, tsum_mul_left]
  ring

/-- For odd `k` the lattice sum vanishes (the terms at `λ` and `-λ` cancel). -/
theorem latticeG_odd {k : ℕ} (hk : Odd k) (Λ : Submodule ℤ ℂ) : latticeG k Λ = 0 := by
  unfold latticeG
  have h : ∑' l : Λ, ((l : ℂ) ^ k)⁻¹ = -∑' l : Λ, ((l : ℂ) ^ k)⁻¹ := by
    conv_lhs => rw [← (Equiv.neg Λ).tsum_eq]
    rw [← tsum_neg]
    refine tsum_congr fun l ↦ ?_
    simp [hk.neg_pow]
  have h2 : ∑' l : Λ, ((l : ℂ) ^ k)⁻¹ = 0 := by linear_combination h / 2
  rw [h2, mul_zero]

/-- Agreement with Mathlib: `G_k(Λ)` is half of Mathlib's `PeriodPair.G` (which has no `½`). -/
theorem latticeG_lattice (k : ℕ) (L : PeriodPair) : latticeG k L.lattice = L.G k / 2 := by
  simp only [latticeG, PeriodPair.G]
  ring

/-- `G_k(z) = ½ ∑_{(m, n) ∈ ℤ²} (m z + n)^{-k}`, with Mathlib's summand `eisSummand`. -/
theorem G_eq_tsum_eisSummand (k : ℕ) (z : ℍ) :
    G k z = (1 / 2 : ℂ) * ∑' v : Fin 2 → ℤ, eisSummand k v z := by
  have hlat : Submodule.span ℤ {(z : ℂ), 1} = (periodPairOf z).lattice := rfl
  rw [G, hlat, latticeG, ← (periodPairOf z).latticeEquivProd.symm.toEquiv.tsum_eq,
    ← (finTwoArrowEquiv ℤ).tsum_eq]
  congr 1
  refine tsum_congr fun v ↦ ?_
  show ((((periodPairOf z).latticeEquivProd.symm (finTwoArrowEquiv ℤ v)) : ℂ) ^ k)⁻¹ =
    eisSummand k v z
  rw [(periodPairOf z).latticeEquiv_symm_apply]
  simp [eisSummand, periodPairOf, zpow_neg, zpow_natCast]

/-- `G_k(z + 1) = G_k(z)`: `Λ_{z+1} = Λ_z`. -/
theorem G_vadd_one (k : ℕ) (z : ℍ) : G k ((1 : ℝ) +ᵥ z) = G k z := by
  unfold G
  rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  congr 1
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro w (rfl | rfl) <;>
    simp only [SetLike.mem_coe]
  · exact add_mem (Submodule.mem_span_of_mem (by simp)) (Submodule.mem_span_of_mem (by simp))
  · exact Submodule.mem_span_of_mem (by simp)
  · have := Submodule.sub_mem _
      (Submodule.mem_span_of_mem (R := ℤ) (by simp : 1 + (z : ℂ) ∈ ({1 + (z : ℂ), 1} : Set ℂ)))
      (Submodule.mem_span_of_mem (R := ℤ) (by simp : (1 : ℂ) ∈ ({1 + (z : ℂ), 1} : Set ℂ)))
    simpa using this
  · exact Submodule.mem_span_of_mem (by simp)

end EisensteinSeries.PoincareSanity
