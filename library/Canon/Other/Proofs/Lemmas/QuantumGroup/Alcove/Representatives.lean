import Canon.Other.Proofs.Lemmas.QuantumGroup.AlternatingCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylFundamentalDomain
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylAntisymmetric
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace
import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The alcove represents the regular orbits at integer level

Let `ℓ` be a multiple of the lacing number and `s` a primitive root of unity of order `2 ℓ L`.
Then the weights with trivial monodromy character are the translations of the affine Weyl group,
and a weight is either killed by all alternating sums of characters or is, up to such a
translation, conjugate under the Weyl group to a weight of the fundamental alcove plus `ρ`:
the shortest weight in its orbit is one.

## Main statements

* `Canon.CartanDatum.IsFiniteType.trivialWeights_eq_affineTranslations`
* `Canon.CartanDatum.IsNormalisedSimple.alternatingCharacter_eq_zero_or_exists`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] {s : kˣ} {ℓ : ℕ}

/-- The exponent of a weight against itself is non-negative. -/
lemma IsFiniteType.weightExponent_self_nonneg (h : D.IsFiniteType) (μ : I → ℤ) :
    0 ≤ D.weightExponent μ μ := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have e := D.weightExponent_zsmul_left 0 μ μ
    rw [show (0 : ℤ) • μ = μ from Subsingleton.elim _ _, zero_mul] at e
    exact e.ge
  obtain ⟨m, hm, hsurj⟩ := h.exists_smul_eq_rootHom
  obtain ⟨x, hx⟩ := hsurj μ
  have e : (m * (m * D.weightExponent μ μ) : ℚ) =
      D.weightDenominator * (D.form x x / D.symmetriserGcd) := by
    rw [← D.weightPairing_rootHom x x, ← h.weightForm_rootHom, ← weightExponent_cast, hx,
      weightExponent_zsmul_left, weightExponent_zsmul_right]
    push_cast
    ring
  have hnn : (0 : ℚ) ≤ (D.form x x : ℚ) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · exact_mod_cast (h.2 x hx0).le
  have h2 : (0 : ℚ) ≤ (m : ℚ) * (m * D.weightExponent μ μ) := e ▸ by positivity
  have hm2 : (0 : ℚ) < (m : ℚ) * m := mul_self_pos.2 (Int.cast_ne_zero.2 hm)
  rw [← mul_assoc] at h2
  exact_mod_cast nonneg_of_mul_nonneg_right h2 hm2

/-- A weight against a simple root reads off a coordinate. -/
lemma IsFiniteType.weightExponent_root (h : D.IsFiniteType) {i₀ : I} (hi₀ : D.d i₀ = 1)
    (μ : I → ℤ) (j : I) :
    D.weightExponent μ (D.weightLattice.root j) = D.weightDenominator * (D.d j * μ j) := by
  have := h.gcd_mul_weightExponent_root μ j
  rwa [symmetriserGcd_eq_one i₀ hi₀, RootDatum.rootHom_single, one_smul, Nat.cast_one,
    one_mul] at this

/-- A weight with trivial character pairs into `ℓ ℤ` with all weights, and conversely. -/
lemma mem_trivialWeights_iff_dvd {i₀ : I} (hi₀ : D.d i₀ = 1)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) {t : I → ℤ} :
    t ∈ D.trivialWeights s ↔
      ∀ η, ((ℓ * D.weightDenominator : ℕ) : ℤ) ∣ D.weightExponent t η := by
  rw [mem_trivialWeights]
  refine forall_congr' fun η => ?_
  simp only [monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    symmetriserGcd_eq_one i₀ hi₀, Nat.cast_one, one_mul, Units.val_eq_one]
  rw [hs.zpow_eq_one_iff_dvd, Nat.cast_mul 2, Nat.cast_ofNat,
    mul_dvd_mul_iff_left two_ne_zero]

/-- The multiple of a translation at a root of unity of order `2 ℓ`. -/
lemma translationMultiple_two_mul {i₀ : I} (hi₀ : D.d i₀ = 1) {j : I} (hj : D.d j ∣ ℓ) :
    D.translationMultiple (2 * ℓ) j = ℓ / D.d j := by
  rw [translationMultiple, symmetriserGcd_eq_one i₀ hi₀, Nat.div_one, reducedOrder,
    Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ two_pos,
    Nat.gcd_eq_right hj]

/-- In a simple datum with a symmetriser one every symmetriser divides the lacing number. -/
lemma IsSimple.d_dvd_lacingNumber (h : D.IsSimple) {i : I} (hi : D.d i = 1) (j : I) :
    D.d j ∣ D.lacingNumber := by
  rcases h.d_eq_or_eq j with e | e <;> rw [e, symmetriserGcd_eq_one i hi] <;> simp

/-- When the symmetrisers divide `ℓ`, the weights with trivial character at a root of unity of
order `2 ℓ L` are the translations of the affine Weyl group at order `2 ℓ`. -/
theorem IsFiniteType.trivialWeights_eq_affineTranslations (h : D.IsFiniteType) {i₀ : I}
    (hi₀ : D.d i₀ = 1) (hd : ∀ j, D.d j ∣ ℓ)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) :
    D.trivialWeights s = D.affineTranslations (2 * ℓ) := by
  classical
  refine le_antisymm (fun t ht => ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rw [mem_trivialWeights_iff_dvd hi₀ hs] at ht
    choose n hn using fun j => ht (Pi.single j 1)
    set u : I →₀ ℤ := equivFunOnFinite.symm fun j => ((ℓ / D.d j : ℕ) : ℤ) * n j with hu
    have hL : (D.weightDenominator : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.2 D.weightDenominator_pos.ne'
    have hroot : ∀ j, D.weightExponent (D.weightLattice.rootHom u) (Pi.single j 1) =
        D.weightExponent t (Pi.single j 1) := fun j => by
      have e := h.gcd_mul_weightExponent_rootHom_single u j
      rw [symmetriserGcd_eq_one i₀ hi₀, Nat.cast_one, one_mul] at e
      rw [e, hn j, hu, coe_equivFunOnFinite_symm, ← mul_assoc (D.d j : ℤ), ← Nat.cast_mul (D.d j),
        Nat.mul_div_cancel' (hd j)]
      push_cast
      ring
    have hall : ∀ η, D.weightExponent (D.weightLattice.rootHom u - t) η = 0 := by
      intro η
      set φ : (I → ℤ) →+ ℤ := AddMonoidHom.mk'
        (fun η => D.weightExponent (D.weightLattice.rootHom u - t) η)
        fun a b => weightExponent_add_right _ a b
      change φ η = 0
      rw [show η = ∑ j, η j • Pi.single j (1 : ℤ) from funext fun i => by
        simp [Finset.sum_apply, Pi.single_apply], map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_zsmul, AddMonoidHom.mk'_apply, sub_eq_add_neg, ← neg_one_zsmul,
        weightExponent_add_left, weightExponent_zsmul_left, hroot j]
      simp
    have heq : t = D.weightLattice.rootHom u := funext fun j => by
      have e := hall (D.weightLattice.root j)
      rw [h.weightExponent_root hi₀, mul_eq_zero, mul_eq_zero] at e
      simp only [hL, Int.natCast_ne_zero.2 (D.d_pos j).ne', false_or, Pi.sub_apply] at e
      exact (sub_eq_zero.1 e).symm
    rw [heq, ← sum_single u, map_finsuppSum]
    refine sum_mem fun j _ => ?_
    simp only [RootDatum.rootHom_single]
    rw [hu, coe_equivFunOnFinite_symm, mul_comm _ (n j), mul_smul]
    refine AddSubgroup.zsmul_mem _ ?_ _
    rw [← translationMultiple_two_mul hi₀ (hd j)]
    exact AddSubgroup.subset_closure ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, mem_trivialWeights_iff_dvd hi₀ hs]
    intro η
    rw [weightExponent_zsmul_left, weightExponent_comm, h.weightExponent_root hi₀,
      translationMultiple_two_mul hi₀ (hd j)]
    refine ⟨η j, ?_⟩
    have e : ((ℓ / D.d j : ℕ) : ℤ) * (D.d j : ℤ) = ℓ := by
      exact_mod_cast Nat.div_mul_cancel (hd j)
    push_cast at e ⊢
    linear_combination ((D.weightDenominator : ℤ) * η j) * e

/-- Every weight is killed by the alternating sums of characters or is conjugate to the
fundamental alcove plus `ρ` up to a trivial weight. -/
theorem IsNormalisedSimple.alternatingCharacter_eq_zero_or_exists [CharZero k]
    (hD : D.IsNormalisedSimple) {i₀ : I} (hi₀ : D.d i₀ = 1) (hℓ : D.lacingNumber ∣ ℓ)
    (hℓ0 : 0 < ℓ) (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) (y : I → ℤ) :
    (∀ x, D.alternatingCharacter s x y = 0) ∨
      ∃ n : I → ℕ, (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ ∧
        ∃ w ∈ D.weightLattice.weylGroup,
          y - w ((fun i => (n i : ℤ)) + D.weylVector) ∈ D.trivialWeights s := by
  classical
  obtain ⟨hsimple, hshort⟩ := hD
  have h : D.IsFiniteType := hsimple.1
  have hd : ∀ j, D.d j ∣ ℓ := fun j => (hsimple.d_dvd_lacingNumber hi₀ j).trans hℓ
  have hL : (0 : ℤ) < D.weightDenominator := by exact_mod_cast D.weightDenominator_pos
  set S : Set (I → ℤ) :=
    {z | ∃ w ∈ D.weightLattice.weylGroup, y - w z ∈ D.trivialWeights s} with hS
  have hSw : ∀ z ∈ S, ∀ g ∈ D.weightLattice.weylGroup, g z ∈ S := by
    rintro z ⟨w, hw, hz⟩ g hg
    refine ⟨w * g⁻¹, mul_mem hw (inv_mem hg), ?_⟩
    rw [← LinearEquiv.mul_apply, inv_mul_cancel_right]
    exact hz
  have hSt : ∀ z ∈ S, ∀ t ∈ D.trivialWeights s, z + t ∈ S := by
    rintro z ⟨w, hw, hz⟩ t ht
    refine ⟨w, hw, ?_⟩
    rw [map_add, ← sub_sub]
    exact sub_mem hz (h.map_mem_trivialWeights hw ht)
  have hex : ∃ m : ℕ, ∃ z ∈ S, (D.weightExponent z z).toNat = m :=
    ⟨_, y, ⟨1, one_mem _, by simp⟩, rfl⟩
  obtain ⟨z₀, hz₀, hmin₀⟩ := Nat.find_spec hex
  obtain ⟨g₀, hg₀⟩ := h.exists_isDominant_apply z₀
  set z := g₀.1 z₀
  have hzS : z ∈ S := hSw z₀ hz₀ _ g₀.2
  have hmin : ∀ z' ∈ S, D.weightExponent z z ≤ D.weightExponent z' z' := by
    intro z' hz'
    rw [h.weightExponent_weylGroup g₀.2]
    have := Nat.find_min' hex ⟨z', hz', rfl⟩
    have := h.weightExponent_self_nonneg z'
    omega
  -- what kills the representative kills the weight
  have hkill : ∀ g ∈ D.weightLattice.weylGroup, (LinearEquiv.det g : ℤ) = -1 →
      g z - z ∈ D.trivialWeights s → ∀ x, D.alternatingCharacter s x y = 0 := by
    intro g hg hdet hgz x
    obtain ⟨w, hw, hwz⟩ := hzS
    rw [← add_sub_cancel (w z) y, h.alternatingCharacter_add_right x _ hwz,
      h.alternatingCharacter_apply_right x z hw, h.alternatingCharacter_eq_zero x hg hdet hgz,
      mul_zero]
  by_cases hzero : ∃ i, z i = 0
  · obtain ⟨i, hi⟩ := hzero
    refine Or.inl (hkill _ (Subgroup.subset_closure ⟨i, rfl⟩)
      (D.det_weightLattice_reflection i) ?_)
    rw [RootDatum.reflection_apply, show D.weightLattice.coroot i z = z i from rfl, hi]
    simp
  push Not at hzero
  have hpos : ∀ i, 0 < z i := fun i => lt_of_le_of_ne (hg₀ i) (hzero i).symm
  by_cases hwall : ∃ θ ∈ D.positiveRoots, (ℓ : ℤ) ≤ D.weightPairing z θ
  · obtain ⟨θ, ⟨⟨a, ha, j, rfl⟩, -⟩, hθ⟩ := hwall
    obtain ⟨v, rfl⟩ := D.exists_wordProd_eq ha
    obtain ⟨g, hg, hge⟩ := D.exists_weightPairing_wordProd v
    set μ := g⁻¹ z with hμ
    have hgμ : g μ = z := g.apply_symm_apply z
    have hμj : D.weightPairing z (D.wordProd v (single j 1)) = D.d j * μ j := by
      conv_lhs => rw [← hgμ]
      rw [hge, weightPairing_single, one_mul]
    set c : ℤ := ((ℓ / D.d j : ℕ) : ℤ) with hc
    have hcd : c * D.d j = ℓ := by rw [hc]; exact_mod_cast Nat.div_mul_cancel (hd j)
    have ht : g (c • D.weightLattice.root j) ∈ D.trivialWeights s := by
      refine h.map_mem_trivialWeights hg ?_
      rw [h.trivialWeights_eq_affineTranslations hi₀ hd hs]
      rw [hc, ← translationMultiple_two_mul hi₀ (hd j)]
      exact AddSubgroup.subset_closure ⟨j, rfl⟩
    have hle := hmin (g (μ - c • D.weightLattice.root j)) (by
      rw [map_sub, hgμ, sub_eq_add_neg]; exact hSt z hzS _ (neg_mem ht))
    rw [h.weightExponent_weylGroup hg] at hle
    conv_lhs at hle => rw [← hgμ, h.weightExponent_weylGroup hg]
    have hr : (D.weightLattice.root j) j = 2 := D.a_self j
    simp only [sub_eq_add_neg, ← neg_smul, weightExponent_add_left, weightExponent_add_right,
      weightExponent_zsmul_left, weightExponent_zsmul_right, h.weightExponent_root hi₀,
      weightExponent_comm (D.weightLattice.root j) μ, hr, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hle
    have hdj : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
    rw [hμj] at hθ
    have hμc : μ j = c := by
      have hc0 : 0 < c := by
        have : (0 : ℤ) < ℓ := by exact_mod_cast hℓ0
        nlinarith
      have h1 : μ j ≤ c := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < c * D.weightDenominator * D.d j)
        nlinarith
      nlinarith [mul_comm (D.d j : ℤ) (μ j)]
    refine Or.inl (hkill (g * D.weightLattice.reflection j * g⁻¹)
      (mul_mem (mul_mem hg (Subgroup.subset_closure ⟨j, rfl⟩)) (inv_mem hg)) ?_ ?_)
    · rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul,
        D.det_weightLattice_reflection]
      rcases Int.units_eq_one_or (LinearEquiv.det g) with e | e <;> simp [e]
    · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← hμ, RootDatum.reflection_apply,
        show D.weightLattice.coroot j μ = μ j from rfl, hμc, map_sub, hgμ, sub_sub_cancel_left]
      exact neg_mem ht
  push Not at hwall
  obtain ⟨w, hw, hwz⟩ := hzS
  have hn : (fun i => ((z i - 1).toNat : ℤ)) + D.weylVector = z := funext fun i => by
    have := hpos i
    simp [weylVector]
    omega
  refine Or.inr ⟨fun i => (z i - 1).toNat, ⟨fun i => by rw [hn]; exact hpos i,
    fun φ θ hφ hθ => ?_⟩, w, hw, by rwa [hn]⟩
  rw [hn, hshort φ hφ.1]
  rw [IsAlcoveWallRoot, if_pos hℓ] at hθ
  have := hwall θ hθ.1
  linarith

end Canon.CartanDatum

end
