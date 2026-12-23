/-
The braiding of an Ising braided category over an algebraically closed field of characteristic
other than two.
-/
import Canon.Lemmas.ModularExtension.Sixteen.IsingType
import Canon.Lemmas.FSymbol.Restrict
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.TensorCat.IsingBraided

/-!
# The braiding of an Ising braided category

Let `k` be an algebraically closed field in which `2` is not zero and `M` a braided fusion
category over `k` with simple objects `𝟙`, `ψ`, `σ` and the Ising fusion rules.

* `TensorCat.isingHexagonRelations`: for the Tambara–Yamagami F-symbols of the group with two
  elements, the hexagon equations for the R-symbols and for those of the inverse braiding give
  `R^{ψψ}_1 = -1`, `R^{ψσ}_σ R^{σψ}_σ = -1` and `(R^{σσ}_ψ)² = -(R^{σσ}_1)²`.
* `TensorCat.exists_isingBraidingScalars`: the fermion braids with itself by `-1`, its double
  braiding with `σ` is `-1`, and the braiding of `σ` with itself is a scalar `r` on
  `Hom(𝟙, σ ⊗ σ)` and `r'` on `Hom(ψ, σ ⊗ σ)` with `r ≠ 0` and `r' ^ 2 = - r ^ 2`.
* `TensorCat.hasTrivialMugerCenter_of_isIsing`,
  `TensorCat.IsIsingBraided.hasTrivialMugerCenter`: an Ising braided category is
  non-degenerate.

No spherical structure and no unitarity is used.
-/

open CategoryTheory MonoidalCategory BraidedCategory Limits
open Multiplicative (ofAdd)

universe w v u

namespace TensorCat

open Sixteen

section Hexagon

variable {k : Type w} [Field k]

/-- The R-symbols of Ising type: with the standard F-symbols for a bicharacter with value `-1`
on the generator, the hexagon equations for `R` and for the R-symbols `R'` of the inverse
braiding force the three relations below. -/
theorem isingHexagonRelations [NeZero (2 : k)]
    (χ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* kˣ)
    (hχ : χ (ofAdd 1) (ofAdd 1) = -1) {τ : k} (hτ : 2 * τ ^ 2 = 1)
    {R R' : IsingLabel → IsingLabel → IsingLabel → k}
    (hex : FSymbol.HexagonForward (TambaraYamagami.fSymbol (fun a b => χ a b) τ) R)
    (hex' : FSymbol.HexagonForward (TambaraYamagami.fSymbol (fun a b => χ a b) τ) R')
    (hinv : ∀ s t u, TambaraYamagami.fusion s t u → R s t u * R' t s u = 1)
    (hl : ∀ s, R (some 1) s s = 1) (hr : ∀ s, R s (some 1) s = 1) :
    R isingFermion isingFermion (some 1) = -1 ∧
      R isingFermion none none * R none isingFermion none = -1 ∧
      R none none (some 1) ≠ 0 ∧
      R none none isingFermion ^ 2 = -R none none (some 1) ^ 2 := by
  have hw := hinv isingFermion none none (by simp [TambaraYamagami.fusion])
  have hw' := hinv none isingFermion none (by simp [TambaraYamagami.fusion])
  have hr₁ := hinv none none (some 1) (by simp [TambaraYamagami.fusion])
  have hr'1 := hinv (some 1) none none (by simp [TambaraYamagami.fusion])
  rw [hl none, one_mul] at hr'1
  -- the relations for the fermion
  have e1 := hex isingFermion isingFermion none none (some 1) none
  have e2 := hex none isingFermion isingFermion none none none
  have e3 := hex isingFermion none none (some 1) none none
  -- the relation for three copies of `σ`, for `R` and for `R'`
  have e4 := hex none none none none (some 1) (some 1)
  have e5 := hex none none none none (some 1) isingFermion
  have e6 := hex' none none none none (some 1) (some 1)
  rw [sum_isingLabel_eq_none_add] at e1 e2 e3 e4 e5 e6
  simp [TambaraYamagami.fSymbol, ofAdd_one_mul_self, one_ne_ofAdd_one, hχ,
    hr none] at e1 e2 e3 e4 e5 e6
  rw [hr'1] at e6
  set w := R isingFermion none none
  set w' := R none isingFermion none
  set r₁ := R none none (some 1)
  set r₂ := R none none isingFermion
  set p := R isingFermion isingFermion (some 1)
  set u := R' none isingFermion none
  set s₁ := R' none none (some 1)
  have hr₁0 : r₁ ≠ 0 := left_ne_zero_of_mul_eq_one hr₁
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    norm_num at hτ
  have hp : p = -1 := mul_right_cancel₀ hw0 (by linear_combination -e1)
  have hw2 : w ^ 2 = -1 := by linear_combination -e3 + hp
  have hw'2 : w' ^ 2 = -1 := by linear_combination e2
  have f4 : τ * (1 + w') = r₁ ^ 2 := mul_left_cancel₀ hτ0 (by linear_combination e4)
  have f5 : τ * (1 - w') = r₁ * r₂ := mul_left_cancel₀ hτ0 (by linear_combination e5)
  have f6 : τ * (1 + u) = s₁ ^ 2 := mul_left_cancel₀ hτ0 (by linear_combination e6)
  have hu : u = -w := mul_left_cancel₀ hw0 (by linear_combination hw + hw2)
  have hmul : (1 + w') * (1 - w) = 2 := by
    rw [hu] at f6
    have h : τ ^ 2 * ((1 + w') * (1 - w)) = 1 := by
      linear_combination (τ * (1 - w)) * f4 + r₁ ^ 2 * f6 + (r₁ * s₁ + 1) * hr₁
    linear_combination 2 * h - (1 + w') * (1 - w) * hτ
  have hww' : w' = w := by
    have h : (w' - w) * (w' + w) = 0 := by linear_combination hw'2 - hw2
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      rw [eq_neg_of_add_eq_zero_left h] at hmul
      have hm : w = -1 := mul_left_cancel₀ (two_ne_zero (α := k))
        (by linear_combination -hmul + hw2)
      rw [hm] at hw2
      exact two_ne_zero (α := k) (by linear_combination hw2)
  refine ⟨hp, by rw [hww']; linear_combination hw2, hr₁0, ?_⟩
  have h : r₂ = -w' * r₁ := mul_left_cancel₀ hr₁0
    (by linear_combination -f5 - w' * f4 + τ * hw'2)
  rw [h]
  linear_combination r₁ ^ 2 * hw'2

end Hexagon

section Category

variable (k : Type w) [Field k] [IsAlgClosed k] [NeZero (2 : k)] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear k M] [MonoidalCategory M] [IsFusion k M] [BraidedCategory M]

/-- **The braiding of an Ising braided category.**  Let `𝟙`, `ψ`, `σ` be the simple objects of a
braided fusion category with the Ising fusion rules.  Then `c_{ψ,ψ} = -1`, the double braiding
of `ψ` with `σ` is `-1`, and `c_{σ,σ}` multiplies the morphisms `𝟙 ⟶ σ ⊗ σ` by some `r ≠ 0` and
the morphisms `ψ ⟶ σ ⊗ σ` by some `r'` with `r' ^ 2 = - r ^ 2`. -/
theorem exists_isingBraidingScalars {ψ σ : M} (hψ : Simple ψ) (hσ : Simple σ)
    (hψ1 : IsEmpty (ψ ≅ 𝟙_ M)) (hσ1 : IsEmpty (σ ≅ 𝟙_ M)) (hσψ : IsEmpty (σ ≅ ψ))
    (hall : ∀ Y : M, Simple Y → Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ))
    (hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ M)) (hψσ : Nonempty (ψ ⊗ σ ≅ σ)) (hσψ' : Nonempty (σ ⊗ ψ ≅ σ))
    (hσσ : ∃ b : BinaryBicone (𝟙_ M) ψ, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) :
    (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ) ∧
      (β_ ψ σ).hom ≫ (β_ σ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ σ) ∧
      ∃ r r' : k, r ≠ 0 ∧ r' ^ 2 = -r ^ 2 ∧
        (∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom = r • f) ∧
        ∀ g : ψ ⟶ σ ⊗ σ, g ≫ (β_ σ σ).hom = r' • g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  obtain ⟨Q, ε, hu, -, hX⟩ := exists_realization_isingObj (k := k) hψ hσ hψ1 hσ1 hσψ hall
    hψψ hψσ hσψ' hσσ
  obtain ⟨χ, τ, g, -, hinj, hcard, -, hgauge, hunital⟩ :=
    TambaraYamagami.exists_gauge_eq_fSymbol Q.fSymbol_supported Q.fSymbol_pentagon
      Q.fSymbol_isInverse
  have hχ : χ (ofAdd 1) (ofAdd 1) = -1 := by
    obtain ⟨c, hc⟩ : ∃ c, c = χ (ofAdd 1) (ofAdd 1) := ⟨_, rfl⟩
    rw [← hc]
    have hsq : c ^ 2 = 1 := by rw [hc, sq, ← map_mul, ofAdd_one_mul_self, map_one]
    rcases sq_eq_one_iff.mp (show (c : k) ^ 2 = 1 by rw [← Units.val_pow_eq_pow_val, hsq]; simp)
      with h | h
    · refine absurd (hinj (MonoidHom.ext fun b => ?_)) ofAdd_one_ne_one
      rcases eq_one_or_eq_ofAdd_one b with rfl | rfl
      · simp
      · rw [← hc, Units.val_eq_one.mp h]
        simp
    · exact Units.ext (by simpa using h)
  have hτ : 2 * τ ^ 2 = 1 := by
    have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
    rw [h2] at hcard
    exact_mod_cast hcard
  have hu' := hu.rescale Q (hunital (Q.fSymbol_normalized hu))
  have hF : (Q.rescale g).fSymbol = TambaraYamagami.fSymbol (fun a b => χ a b) τ := by
    rw [Q.rescale_fSymbol]
    exact hgauge
  have key : ∀ (P : FSymbol.Realization k M
      (TambaraYamagami.fusion (A := Multiplicative (ZMod 2)))) (η : 𝟙_ M ≅ P.X (some 1)),
      P.IsUnital (some 1) η → P.fSymbol = TambaraYamagami.fSymbol (fun a b => χ a b) τ →
      ∀ (s t : M), s = P.X isingFermion → t = P.X none →
      (β_ s s).hom = (-1 : k) • 𝟙 (s ⊗ s) ∧
        (β_ s t).hom ≫ (β_ t s).hom = (-1 : k) • 𝟙 (s ⊗ t) ∧
        ∃ r r' : k, r ≠ 0 ∧ r' ^ 2 = -r ^ 2 ∧
          (∀ f : 𝟙_ M ⟶ t ⊗ t, f ≫ (β_ t t).hom = r • f) ∧
          ∀ g : s ⟶ t ⊗ t, g ≫ (β_ t t).hom = r' • g := by
    rintro P η hη hP _ _ rfl rfl
    obtain ⟨hp, hodd, hr0, hr2⟩ := isingHexagonRelations χ hχ hτ (hP ▸ P.rSymbol_hexagon)
      (hP ▸ P.rSymbolInv_hexagon) (fun s t u h => P.rSymbol_mul_rSymbolInv h)
      hη.rSymbol_left hη.rSymbol_right
    refine ⟨P.braiding_self_eq_smul fun u hN => ?_, P.braiding_comp_braiding_eq_smul
      fun u hN => ?_, _, _, hr0, hr2, fun f => ?_, fun g => ?_⟩
    · obtain rfl : u = some 1 := by simpa [TambaraYamagami.fusion, ofAdd_one_mul_self] using hN
      exact hp
    · obtain rfl : u = none := by simpa [TambaraYamagami.fusion] using hN
      exact hodd
    · rw [← cancel_epi η.inv, ← Category.assoc, Linear.comp_smul]
      conv_lhs => rw [P.eq_coeff_smul_v (η.inv ≫ f), Linear.smul_comp, P.v_braiding, smul_comm]
      rw [← P.eq_coeff_smul_v (η.inv ≫ f)]
    · conv_lhs => rw [P.eq_coeff_smul_v g, Linear.smul_comp, P.v_braiding, smul_comm]
      rw [← P.eq_coeff_smul_v g]
  have hX' : (Q.rescale g).X = isingObj ψ σ := hX
  exact key (Q.rescale g) _ hu' hF ψ σ (by rw [hX', isingObj_fermion])
    (by rw [hX', isingObj_none])

include k in
/-- A braided fusion category with the Ising fusion rules has trivial Müger centre. -/
theorem hasTrivialMugerCenter_of_isIsing (h : IsIsing M) : HasTrivialMugerCenter M := by
  obtain ⟨h1, ψ, σ, hψ, hσ, hψ1, hall, hψψ, hψσ, hσψ', b, hb, hσσ⟩ := h
  have hd : IsEmpty (σ ≅ 𝟙_ M) ∧ IsEmpty (σ ≅ ψ) := by
    obtain ⟨e⟩ := hσσ
    obtain ⟨d⟩ := hψψ
    have hns : ¬ Simple b.pt := fun hs => by
      have : Mono b.inl := (SplitMono.mk b.fst b.inl_fst).mono
      have hne0 : b.inl ≠ 0 := fun h0 => id_nonzero (𝟙_ M) (by rw [← b.inl_fst, h0, zero_comp])
      have hiso : IsIso b.inl := (Simple.mono_isIso_iff_nonzero _).mpr hne0
      have h0 : b.snd = 0 := by rw [← cancel_epi b.inl, b.inl_snd, comp_zero]
      exact id_nonzero ψ (by rw [← b.inr_snd, h0, comp_zero])
    exact ⟨⟨fun i => hns (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ (𝟙_ M)))⟩,
      ⟨fun i => hns (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ d))⟩⟩
  obtain ⟨-, hmon, -⟩ := exists_isingBraidingScalars k hψ hσ hψ1 hd.1 hd.2 hall hψψ hψσ hσψ'
    ⟨b, hb, hσσ⟩
  have := IsMultifusion.toIsSemisimple (k := k) (C := M)
  have hne : ¬ Centralize ψ σ := by
    intro hc
    obtain ⟨e⟩ := hψσ
    have : Simple (ψ ⊗ σ) := Simple.of_iso e
    have h2 : (2 : k) • 𝟙 (ψ ⊗ σ) = 0 := by
      rw [show (2 : k) = 1 - -1 by norm_num, sub_smul, one_smul, ← hmon, centralize_iff.mp hc,
        sub_self]
    rcases smul_eq_zero.1 h2 with h2 | h2
    · exact two_ne_zero h2
    · exact id_nonzero _ h2
  rw [hasTrivialMugerCenter_iff_forall_simple k]
  intro X hX hT
  rcases hall X hX with hX' | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact hX'
  · exact absurd ((hT σ trivial).of_iso_left e) hne
  · exact absurd (((hT ψ trivial).of_iso_left e).symm) hne

/-- An Ising braided category over an algebraically closed field in which `2` is not zero has
trivial Müger centre. -/
theorem IsIsingBraided.hasTrivialMugerCenter (h : IsIsingBraided k M) :
    HasTrivialMugerCenter M :=
  hasTrivialMugerCenter_of_isIsing k ((isIsing_iff_FPdimCat_eq_four k).2 h)

end Category

end TensorCat
