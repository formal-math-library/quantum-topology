/-
Proof of the sixteen-fold way: the minimal modular extensions of super vector spaces by central
charge.
-/
import Canon.ModularExtension.SixteenFold.Statements
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# The sixteen-fold way: proof

The theorem `TensorCat.minimalExtension_sVec_of_centralCharge_proved` is assembled from the
lemmas of `Canon/Lemmas/ModularExtension/SixteenFold.lean`.  Let `ψ` be the image of the
fermion in a minimal modular extension `C` of the super vector spaces in which all simple
objects have positive dimension.

* `ψ` is simple, `ψ ⊗ ψ ≅ 𝟙`, the braiding of `ψ` with itself is `-1`, and a simple object
  centralizing `ψ` is `𝟙` or `ψ`; so `ψ` has dimension `1` and twist `-1`.
* The columns of `𝟙` and `ψ` of the S-matrix are orthogonal, which leaves two cases
  (`TensorCat.exists_ising_or_pointed_of_fermion`): one further simple object `σ`, with
  `σ ⊗ σ ≅ 𝟙 ⊕ ψ`, or two further simple objects `a` and `ψ ⊗ a`, both invertible.
* In the first case `θ_σ^8 = -1` and the central charge is `θ_σ`; in the second case
  `θ_a^8 = 1`, the central charge is `θ_a`, and `a ⊗ a` is `𝟙` or `ψ` according to
  `θ_a^4 = 1` or `-1`.  Writing the central charge as `exp(2πi (n/2)/8)`, the first case is
  the case of odd `n`.
* When `θ_a = 1` or `θ_a = -1`, the four simple objects carry a strictly associative system
  of isomorphisms `x g ⊗ x h ≅ x (g h)` indexed by `ℤ/2 × ℤ/2`, on which the braiding is that
  of the toric code, respectively of the three-fermion category; this gives the braided
  equivalence.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- **The sixteen-fold way** (Lan–Kong–Wen, Theorem 4.25): a minimal modular extension `C` of
the super vector spaces, with the spherical structure for which all simple objects have positive
dimension, has central charge `exp(2πi (n/2)/8)` for an integer `n` determined modulo `16`; it is an
Ising modular category of rank `3` when `n` is odd and a pointed category of rank `4` when `n` is
even, the toric code when `16` divides `n` and the three-fermion category when `16` divides
`n - 8`, with the dimensions, twists and groups of simple objects of the statement.

Route: the source gives no argument of its own: it quotes the classification of the braided
categories with the Ising fusion rules ([DGNO2, Prop. B.5, Cor. B.12, B.13, Prop. B.14]), their
twists and S-matrix ([DGNO2, Prop. B.20, Cor. B.21]), and for the pointed extensions the metric
groups of order four with an element `u` of order two with `q(u) = -1` ([Kit1], [DGNO2, Example
A.10, Lemma A.11]), a pointed extension being determined by its metric group.

Departures: no classification is quoted; the structure of the given extension is derived directly.
That an extension is of Ising type or pointed of rank four is
`TensorCat.exists_ising_or_pointed_of_fermion`, from the orthogonality of the columns of `𝟙` and `ψ`
of the S-matrix (`TensorCat.IsModular.sum_ribbonScalarDim_mul_sMatrix`) instead of a count of
Frobenius–Perron dimensions; the input on `ψ` is `TensorCat.braiding_map_fermion`,
`TensorCat.IsMinimalExtension.bijective_algebraMap_end_fermion`,
`TensorCat.IsMinimalExtension.isEmpty_fermion_iso_unit` and
`TensorCat.IsMinimalExtension.nonempty_iso_of_centralize_fermion`, and its twist is
`TensorCat.braiding_self_scalar_mul_dim_sq`. [DGNO2, Prop. B.14, B.20] (`ζ^8 = -1`, `θ_σ = ζ^(-1)`)
is replaced by `TensorCat.twistScalar_pow_eight_of_tensor_self_iso` (`θ_σ^8 = -1`), and [DGNO2, Cor.
B.21] by the direct evaluation of the Gauss sum, `TensorCat.centralCharge_eq_twistScalar_of_three`.
[DGNO2, Example A.10, Lemma A.11] is replaced by `TensorCat.pointed_twists_of_fermion` (`a ⊗ a ≅ 𝟙`
and `θ_a^4 = 1`, or `a ⊗ a ≅ ψ` and `θ_a^4 = -1`), `TensorCat.centralCharge_eq_twistScalar_of_four`,
`TensorCat.isGroupOfSimples_klein` and `TensorCat.isGroupOfSimples_zmod_four`. That a pointed
extension is determined by its metric group is used only for `θ_a = 1` and `θ_a = -1` and is proved
there: `TensorCat.isBraidedEquivalent_toricCode_of_fermion_klein` and
`TensorCat.isBraidedEquivalent_threeFermion_of_fermion_klein`, through a strictly associative system
of representatives (`TensorCat.exists_kleinSystem`) and the braided equivalence of a pointed braided
fusion category carrying such a system with graded vector spaces
(`TensorCat.isBraidedEquivalent_vecG_of_pointedSystem`). The arithmetic of the sixteenth roots of
unity is `TensorCat.exists_int_exp_half_eighth_eq`,
`TensorCat.sixteen_dvd_sub_of_exp_half_eighth_eq`, `TensorCat.exp_half_eighth_pow_eq_one_iff` and
`TensorCat.exp_half_eighth_eq_neg_one_iff`. The spherical structure of the statement enters only
through its twist: by `TensorCat.IsPositiveSpherical.isPositiveTwist_pivotalTwist` the twist of a
positive spherical structure is a ribbon structure for which every simple object has a positive
dimension, and the argument is run for that ribbon structure. -/
theorem minimalExtension_sVec_of_centralCharge_proved {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] (hmod : IsModular ℂ (pivotalTwist C pivotalIso pivotalIso_naturality))
    (hpos : IsPositiveSpherical maxCyclotomicReal.toReal C)
    (ι : SVec.1 ⥤ C) [ι.Braided] (hι : IsMinimalExtension ι) :
    ribbonScalarDim ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) (ι.obj SVec.fermion) = 1 ∧
    twistScalar ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) (ι.obj SVec.fermion) = -1 ∧
    (∃ n : ℤ, centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
      Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8)) ∧
    (∀ m n : ℤ, centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
        Complex.exp (2 * Real.pi * Complex.I * (m / 2) / 8) →
      centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
        Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) →
      (16 : ℤ) ∣ m - n) ∧
    ∀ n : ℤ, centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
        Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) →
      (Odd n →
        IsIsingModular ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) ∧ rank C = 3 ∧
        ∃ σ : C, Simple σ ∧
          (∀ Y : C, Simple Y →
            Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ σ)) ∧
          (∃ b : BinaryBicone (𝟙_ C) (ι.obj SVec.fermion),
            Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) ∧
          ribbonScalarDim ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) σ = Real.sqrt 2 ∧
          twistScalar ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) σ =
            Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8)) ∧
      (Even n →
        IsPointed C ∧ rank C = 4 ∧
        ((4 : ℤ) ∣ n →
          ∃ x : Multiplicative (ZMod 2 × ZMod 2) → C, IsGroupOfSimples x ∧
            ∃ g, orderOf g = 2 ∧ Nonempty (x g ≅ ι.obj SVec.fermion)) ∧
        (¬ (4 : ℤ) ∣ n →
          ∃ x : Multiplicative (ZMod 4) → C, IsGroupOfSimples x ∧
            ∃ g, orderOf g = 2 ∧ Nonempty (x g ≅ ι.obj SVec.fermion) ∧
              ∀ h, orderOf h = 2 → h = g) ∧
        ∀ Y : C, Simple Y → IsEmpty (Y ≅ 𝟙_ C) → IsEmpty (Y ≅ ι.obj SVec.fermion) →
          ribbonScalarDim ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) Y = 1 ∧
          twistScalar ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) Y =
            Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8)) ∧
      ((16 : ℤ) ∣ n → IsBraidedEquivalent ℂ C ToricCode.1) ∧
      ((16 : ℤ) ∣ n - 8 → IsBraidedEquivalent ℂ C ThreeFermion.1) := by
  have hpos : IsPositiveTwist (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) :=
    hpos.isPositiveTwist_pivotalTwist
  generalize pivotalTwist C pivotalIso pivotalIso_naturality = θ at hmod hpos ⊢
  have hF : IsFusion ℂ C := hmod.1.1
  have hpre : IsPremodular ℂ θ := hmod.1
  have hθ : IsTwist θ := hpre.2.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  have h1s : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have := hι.additive
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  have hβ := braiding_map_fermion ι
  have hbij := hι.bijective_algebraMap_end_fermion
  have hψ : Simple (ι.obj SVec.fermion) :=
    (IsSemisimple.isSemisimpleObject _).simple_of_bijective ℂ hbij
  have hne := hι.isEmpty_fermion_iso_unit
  have hcen : ∀ X : C, Simple X → Centralize X (ι.obj SVec.fermion) →
      Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ ι.obj SVec.fermion) :=
    fun X hX h => hι.nonempty_iso_of_centralize_fermion hX h
  have hposs : ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ) :=
    ((isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).1 hpos).2
  -- the dimension and the twist of the fermion
  have hdψ : ribbonScalarDim ℂ θ (ι.obj SVec.fermion) = 1 := by
    obtain ⟨r, hr0, hr⟩ := hposs _ hψ
    have h1 : ribbonScalarDim ℂ θ (ι.obj SVec.fermion) *
        ribbonScalarDim ℂ θ (ι.obj SVec.fermion) = 1 := by
      rw [← hθ.ribbonScalarDim_tensor ℂ hU, ribbonScalarDim_eq_of_iso ℂ θ e]
      exact hθ.ribbonScalarDim_unit ℂ (id_nonzero _)
    rw [hr] at h1 ⊢
    have h2 : r * r = 1 := by exact_mod_cast h1
    have h3 : r = 1 := by nlinarith
    rw [h3, Complex.ofReal_one]
  have htψ : twistScalar ℂ θ (ι.obj SVec.fermion) = -1 := by
    have h := braiding_self_scalar_mul_dim_sq hθ hbij (q := -1) (by rw [hβ, neg_smul, one_smul])
    rw [hdψ] at h
    linear_combination -h
  refine ⟨hdψ, htψ, ?_⟩
  rcases exists_ising_or_pointed_of_fermion hmod hpos e hne hβ hcen with
    ⟨σ, hσ, hσ1, hσf, hall, hfσ, hdσ, b, ⟨hb⟩, ⟨i⟩⟩ | ⟨a, ha, ha1, haf, hfa, hall, hda, hinva⟩
  · -- one further simple object: the Ising case
    have ht8 := twistScalar_pow_eight_of_tensor_self_iso hθ hne hdψ htψ hdσ b hb i
    obtain ⟨hξ, hrank⟩ :=
      centralCharge_eq_twistScalar_of_three hpre hne hσ1 hσf hall hdψ htψ hdσ
    have h16 : centralCharge (RingHom.id ℂ) θ ^ 16 = 1 := by
      rw [hξ, show twistScalar ℂ θ σ ^ 16 = (twistScalar ℂ θ σ ^ 8) ^ 2 by ring, ht8]
      norm_num
    refine ⟨exists_int_exp_half_eighth_eq h16, fun m n hm hn =>
      sixteen_dvd_sub_of_exp_half_eighth_eq (hm.symm.trans hn), fun n hn => ?_⟩
    have hnev : ¬ Even n := by
      rintro ⟨m, rfl⟩
      have h1 := (exp_half_eighth_pow_eq_one_iff (m + m) 8).2 ⟨m, by push_cast; ring⟩
      rw [← hn, hξ, ht8] at h1
      norm_num at h1
    refine ⟨fun _ => ?_, fun hev => absurd hev hnev, fun h => ?_, fun h => ?_⟩
    · have hI : IsIsing C := ⟨h1s, ι.obj SVec.fermion, σ, hψ, hσ, hne, hall, ⟨e⟩, hfσ,
        ⟨(β_ σ _) ≪≫ hfσ.some⟩, b, ⟨hb⟩, ⟨i⟩⟩
      refine ⟨⟨hmod, hF, hI.FPdimCat_eq_four ℂ, hI.not_isPointed_of_isFusion ℂ⟩, hrank, σ, hσ,
        hall, ⟨b, ⟨hb⟩, ⟨i⟩⟩, ?_, ?_⟩
      · obtain ⟨r, hr0, hr⟩ := hposs σ hσ
        rw [hr] at hdσ ⊢
        have h2 : r ^ 2 = 2 := by exact_mod_cast hdσ
        rw [(Real.sqrt_eq_iff_mul_self_eq (by norm_num) hr0.le).2 (by nlinarith)]
      · rw [← hn, hξ]
    · exact absurd (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h)) hnev
    · refine absurd (even_iff_two_dvd.2 ?_) hnev
      have h2 : (2 : ℤ) ∣ n - 8 := Dvd.dvd.trans (by norm_num) h
      omega
  · -- two further simple objects: the pointed case
    obtain ⟨hmon, htb, hsq⟩ := pointed_twists_of_fermion hpre e hcen ha1 haf htψ hda hinva
    obtain ⟨hξ, hrank⟩ :=
      centralCharge_eq_twistScalar_of_four hpre e hne ha1 haf hfa hall hdψ htψ hda htb
    have ht8 : twistScalar ℂ θ a ^ 8 = 1 := by
      rw [show twistScalar ℂ θ a ^ 8 = (twistScalar ℂ θ a ^ 4) ^ 2 by ring]
      rcases hsq with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    have h16 : centralCharge (RingHom.id ℂ) θ ^ 16 = 1 := by
      rw [hξ, show twistScalar ℂ θ a ^ 16 = (twistScalar ℂ θ a ^ 8) ^ 2 by ring, ht8]
      norm_num
    refine ⟨exists_int_exp_half_eighth_eq h16, fun m n hm hn =>
      sixteen_dvd_sub_of_exp_half_eighth_eq (hm.symm.trans hn), fun n hn => ?_⟩
    have hev : Even n := by
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) ^ 8 = 1 := by
        rw [← hn, hξ]
        exact ht8
      obtain ⟨c, hc⟩ := (exp_half_eighth_pow_eq_one_iff n 8).1 h1
      push_cast at hc
      exact ⟨c, by omega⟩
    have h4iff : (4 : ℤ) ∣ n ↔ twistScalar ℂ θ a ^ 4 = 1 := by
      rw [← hξ, hn, exp_half_eighth_pow_eq_one_iff]
      push_cast
      constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, by omega⟩
    refine ⟨fun hodd => absurd hev (Int.not_even_iff_odd.2 hodd), fun _ => ?_, fun h => ?_,
      fun h => ?_⟩
    · have hlast : ∀ Y : C, Simple Y → IsEmpty (Y ≅ 𝟙_ C) → IsEmpty (Y ≅ ι.obj SVec.fermion) →
          ribbonScalarDim ℂ θ Y = 1 ∧
            twistScalar ℂ θ Y = Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) := by
        intro Y hY hY1 hYf
        rcases hall Y hY with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
        · exact (hY1.false u).elim
        · exact (hYf.false u).elim
        · rw [ribbonScalarDim_eq_of_iso ℂ θ u, twistScalar_eq_of_iso ℂ θ u, ← hn, hξ]
          exact ⟨hda, rfl⟩
        · rw [ribbonScalarDim_eq_of_iso ℂ θ u, twistScalar_eq_of_iso ℂ θ u, ← hn, hξ,
            hθ.ribbonScalarDim_tensor ℂ hU, hdψ, hda, htb]
          exact ⟨by norm_num, rfl⟩
      rcases hsq with ⟨⟨eaa⟩, h4⟩ | ⟨⟨eaa⟩, h4⟩
      · obtain ⟨hx, ⟨u⟩⟩ := isGroupOfSimples_klein e hne ha1 haf hfa hall eaa
        refine ⟨hx.isPointed, hrank, fun _ => ⟨_, hx, Multiplicative.ofAdd (1, 0), ?_, ⟨u⟩⟩,
          fun h => absurd (h4iff.2 h4) h, hlast⟩
        exact orderOf_eq_prime (by decide) (by decide)
      · obtain ⟨hx, ⟨u⟩⟩ := isGroupOfSimples_zmod_four e hne ha1 haf hfa hall eaa
        refine ⟨hx.isPointed, hrank, fun h => ?_,
          fun _ => ⟨_, hx, Multiplicative.ofAdd 2, ?_, ⟨u⟩, ?_⟩, hlast⟩
        · have h5 := h4iff.1 h
          rw [h4] at h5
          norm_num at h5
        · exact orderOf_eq_prime (by decide) (by decide)
        · intro g hg
          have h5 : g ^ 2 = 1 := by rw [← hg, pow_orderOf_eq_one]
          have h6 : g ≠ 1 := by
            intro h7
            rw [h7, orderOf_one] at hg
            norm_num at hg
          have key : ∀ g : Multiplicative (ZMod 4), g ^ 2 = 1 → g ≠ 1 →
              g = Multiplicative.ofAdd 2 := by decide
          exact key g h5 h6
    · have ht : twistScalar ℂ θ a = 1 := by
        have h1 := (exp_half_eighth_pow_eq_one_iff n 1).2 (by simpa using h)
        rw [pow_one, ← hn, hξ] at h1
        exact h1
      obtain ⟨⟨eaa⟩, hβa, hβb⟩ := pointed_klein_of_twist_sq hpre e hdψ hda hinva htb
        (hsq.imp_left And.left) (by rw [ht, mul_one])
      rw [ht] at hβa hβb
      exact isBraidedEquivalent_toricCode_of_fermion_klein e hne ha1 haf hfa hall eaa hβa hβb
        hmon
    · have ht : twistScalar ℂ θ a = -1 := by
        rw [← hξ, hn]
        exact (exp_half_eighth_eq_neg_one_iff n).2 h
      obtain ⟨⟨eaa⟩, hβa, hβb⟩ := pointed_klein_of_twist_sq hpre e hdψ hda hinva htb
        (hsq.imp_left And.left) (by rw [ht]; norm_num)
      rw [ht] at hβa hβb
      exact isBraidedEquivalent_threeFermion_of_fermion_klein e hne ha1 haf hfa hall eaa hβa
        hβb hmon

end TensorCat
