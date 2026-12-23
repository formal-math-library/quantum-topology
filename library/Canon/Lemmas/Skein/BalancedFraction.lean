import Canon.Skein.ChekhovFock.Fraction
import Canon.Lemmas.RingTheory.OreFractionSubalgebra
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Lemmas.QuantumTorus.FractionField

/-!
# The square root fraction algebra as a skew field of fractions

The square root fraction algebra `Skein.ChekhovFock.balancedFraction ω side` is defined inside
the skew field of fractions of the Chekhov–Fock algebra. This file gives its first properties
and identifies it, when there are finitely many edges, with the skew field of fractions of the
quantum torus on the lattice of balanced weights. Automorphisms of the latter, such as the
mutations of quantum tori, are carried to the square root fraction algebra in this way.

## Main definitions and results

* `Skein.ChekhovFock.toFractionField_mem_balancedFraction`: balanced elements lie in the square
  root fraction algebra.
* `Skein.ChekhovFock.inv_mem_balancedFraction`: the square root fraction algebra is closed under
  inverses.
* `Skein.ChekhovFock.balancedTorusHom`: the quantum torus of the balanced weights inside the
  skew field of fractions of the Chekhov–Fock algebra.
* `Skein.ChekhovFock.balancedFractionEquiv`: the isomorphism from the skew field of fractions of
  the quantum torus of the balanced weights onto the square root fraction algebra.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- In a quantum torus over a domain, the subalgebra spanned by the generators of a subgroup `L`
of the lattice is closed under division: if `x * y` and `y ≠ 0` lie in it, so does `x`. -/
theorem mem_latticeSubalgebra_of_mul_mem (L : AddSubgroup Λ) {x y : QuantumTorus R q ω}
    (hy : y ∈ latticeSubalgebra q ω L.toAddSubmonoid) (hy0 : y ≠ 0)
    (hxy : x * y ∈ latticeSubalgebra q ω L.toAddSubmonoid) :
    x ∈ latticeSubalgebra q ω L.toAddSubmonoid := by
  classical
  have hdec : ∀ x : QuantumTorus R q ω, ∃ x₀ ∈ latticeSubalgebra q ω L.toAddSubmonoid,
      ∃ x₁ ∈ Submodule.span R (e q ω '' {k | k ∉ L}), x = x₀ + x₁ := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range (e q ω)) := by
      rw [span_e]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k ∈ L
      · exact ⟨e q ω k, e_mem_latticeSubalgebra hk, 0, Submodule.zero_mem _, (add_zero _).symm⟩
      · exact ⟨0, Subalgebra.zero_mem _, e q ω k, Submodule.subset_span ⟨k, hk, rfl⟩,
          (zero_add _).symm⟩
    · exact ⟨0, Subalgebra.zero_mem _, 0, Submodule.zero_mem _, (add_zero _).symm⟩
    · rintro u v _ _ ⟨u₀, hu₀, u₁, hu₁, rfl⟩ ⟨v₀, hv₀, v₁, hv₁, rfl⟩
      exact ⟨u₀ + v₀, Subalgebra.add_mem _ hu₀ hv₀, u₁ + v₁, Submodule.add_mem _ hu₁ hv₁,
        by abel⟩
    · rintro r u _ ⟨u₀, hu₀, u₁, hu₁, rfl⟩
      exact ⟨r • u₀, Subalgebra.smul_mem _ hu₀ r, r • u₁, Submodule.smul_mem _ r hu₁,
        smul_add r u₀ u₁⟩
  have hmul : ∀ u ∈ Submodule.span R (e q ω '' {k | k ∉ L}),
      ∀ v ∈ latticeSubalgebra q ω L.toAddSubmonoid,
        u * v ∈ Submodule.span R (e q ω '' {k | k ∉ L}) := by
    intro u hu v hv
    refine Submodule.span_induction (p := fun u _ => u * v ∈
      Submodule.span R (e q ω '' {k | k ∉ L})) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, hk, rfl⟩
      refine Submodule.span_induction (p := fun v _ => e q ω k * v ∈
        Submodule.span R (e q ω '' {k | k ∉ L})) ?_ ?_ ?_ ?_ (mem_latticeSubalgebra.mp hv)
      · rintro _ ⟨l, hl, rfl⟩
        rw [e_mul_e]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + l, ?_, rfl⟩)
        intro hkl
        refine hk ?_
        have h := L.sub_mem hkl hl
        rwa [add_sub_cancel_right] at h
      · rw [mul_zero]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [mul_add]
        exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r ha
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [add_mul]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r ha
  have hint : ∀ z ∈ Submodule.span R (e q ω '' {k | k ∉ L}),
      z ∈ latticeSubalgebra q ω L.toAddSubmonoid → z = 0 := by
    intro z hzN hzL
    have h1 : coeff q ω z ∈ Finsupp.supported R R {k | k ∉ L} := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hzN
      · rintro _ ⟨a, ha, rfl⟩
        rw [coeff_e]
        exact Finsupp.single_mem_supported R 1 ha
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
      · intro r u _ hu
        rw [map_smul]
        exact Submodule.smul_mem _ _ hu
    have h2 := mem_latticeSubalgebra_iff_coeff.mp hzL
    apply coeff_injective
    rw [map_zero]
    ext k
    by_contra h
    have hk : k ∈ (coeff q ω z).support := Finsupp.mem_support_iff.mpr h
    exact h1 (Finset.mem_coe.mpr hk) (h2 (Finset.mem_coe.mpr hk))
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hdec x
  have h1 : x₁ * y ∈ latticeSubalgebra q ω L.toAddSubmonoid := by
    have h : x₁ * y = (x₀ + x₁) * y - x₀ * y := by
      rw [add_mul]
      abel
    rw [h]
    exact Subalgebra.sub_mem _ hxy (Subalgebra.mul_mem _ hx₀ hy)
  have h2 := hint _ (hmul x₁ hx₁ y hy) h1
  rcases mul_eq_zero.mp h2 with h | h
  · rw [h, add_zero]
    exact hx₀
  · exact absurd h hy0

end QuantumTorus

namespace ChekhovFock

open QuantumTorus

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
  (side : F → Fin 3 → E)

/-- The image of a balanced element lies in the square root fraction algebra. -/
theorem toFractionField_mem_balancedFraction {P : ChekhovFock R ω side}
    (hP : P ∈ balanced ω side) :
    toFractionField ω (Surface.edgeForm side) P ∈ balancedFraction ω side :=
  ⟨P, hP, 1, Subalgebra.one_mem _,
    (one_ne_zero : (1 : QuantumTorus R ω (Surface.edgeForm side)) ≠ 0), by
      rw [map_one, inv_one, mul_one]⟩

/-- The square root fraction algebra of finitely many edges is closed under inverses. -/
theorem inv_mem_balancedFraction [Finite E]
    {x : QuantumTorus.FractionField R ω (Surface.edgeForm side)}
    (hx : x ∈ balancedFraction ω side) : x⁻¹ ∈ balancedFraction ω side :=
  @fraction_inv_mem _ _ _ _ _ ω side (QuantumTorus.FractionField R ω (Surface.edgeForm side))
    inferInstance inferInstance (QuantumTorus.toFractionField ω (Surface.edgeForm side))
    inferInstance inferInstance QuantumTorus.toFractionField_injective x hx

/-- A fraction of two balanced elements lies in the square root fraction algebra of finitely
many edges, whatever the denominator. -/
theorem toFractionField_mul_inv_mem_balancedFraction [Finite E] {P Q : ChekhovFock R ω side}
    (hP : P ∈ balanced ω side) (hQ : Q ∈ balanced ω side) :
    toFractionField ω (Surface.edgeForm side) P *
      (toFractionField ω (Surface.edgeForm side) Q)⁻¹ ∈ balancedFraction ω side :=
  Subalgebra.mul_mem _ (toFractionField_mem_balancedFraction ω side hP)
    (inv_mem_balancedFraction ω side (toFractionField_mem_balancedFraction ω side hQ))

/-- The edge form restricted to the lattice of balanced weights. -/
abbrev balancedForm (side : F → Fin 3 → E) :
    Surface.balancedExponents side →+ Surface.balancedExponents side →+ ℤ :=
  ((Surface.edgeForm side).compl₂ (Surface.balancedExponents side).subtype).comp
    (Surface.balancedExponents side).subtype

/-- The lattice of balanced weights has unique sums, being a subgroup of a lattice of integer
weights. -/
instance instUniqueSumsBalancedExponents (side : F → Fin 3 → E) :
    UniqueSums (Surface.balancedExponents side) :=
  UniqueSums.of_injective_addHom
    ((Surface.balancedExponents side).subtype : Surface.balancedExponents side →ₙ+ (E → ℤ))
    Subtype.val_injective inferInstance

/-- The quantum torus of the lattice of balanced weights, mapped into the skew field of fractions
of the Chekhov–Fock algebra: the generator of a balanced weight goes to the image of the monomial
with that exponent. -/
noncomputable def balancedTorusHom :
    QuantumTorus R ω (balancedForm side) →ₐ[R]
      QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  (toFractionField ω (Surface.edgeForm side)).comp
    (QuantumTorus.map (Surface.balancedExponents side).subtype
      (restrict_apply (Surface.edgeForm side) (Surface.balancedExponents side)))

/-- The generator of a balanced weight goes to the image of the monomial with that exponent. -/
theorem balancedTorusHom_e (k : Surface.balancedExponents side) :
    balancedTorusHom ω side (e ω (balancedForm side) k) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side k) := by
  unfold balancedTorusHom
  rw [AlgHom.comp_apply, map_e, monomial_eq_e]
  rfl

/-- The map from the quantum torus of the balanced weights is injective. -/
theorem balancedTorusHom_injective : Function.Injective (balancedTorusHom (R := R) ω side) :=
  toFractionField_injective.comp
    (map_injective _ _ Subtype.val_injective)

/-- The values of the map from the quantum torus of the balanced weights are the images of the
balanced elements of the Chekhov–Fock algebra. -/
theorem exists_balancedTorusHom_eq_iff
    (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) :
    (∃ a, balancedTorusHom ω side a = x) ↔
      ∃ P ∈ balanced ω side, toFractionField ω (Surface.edgeForm side) P = x := by
  have h := range_map_subtype (R := R) (q := ω) (ω := Surface.edgeForm side)
    (Surface.balancedExponents side)
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨QuantumTorus.map (Surface.balancedExponents side).subtype
      (restrict_apply (Surface.edgeForm side) (Surface.balancedExponents side)) a, ?_, rfl⟩
    change _ ∈ latticeSubalgebra ω (Surface.edgeForm side)
      (Surface.balancedExponents side).toAddSubmonoid
    rw [← h]
    exact AlgHom.mem_range_self _ a
  · rintro ⟨P, hP, rfl⟩
    have hP' : P ∈ latticeSubalgebra ω (Surface.edgeForm side)
        (Surface.balancedExponents side).toAddSubmonoid := hP
    rw [← h] at hP'
    obtain ⟨a, rfl⟩ := hP'
    exact ⟨a, rfl⟩

/-- The elements of the square root fraction algebra of finitely many edges are the fractions
of values of the map from the quantum torus of the balanced weights. -/
theorem mem_balancedFraction_iff_exists_balancedTorusHom [Finite E]
    (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) :
    x ∈ balancedFraction ω side ↔
      ∃ a b : QuantumTorus R ω (balancedForm side), b ≠ 0 ∧
        x = balancedTorusHom ω side a * (balancedTorusHom ω side b)⁻¹ := by
  constructor
  · rintro ⟨P, hP, Q, hQ, hQ0, rfl⟩
    obtain ⟨a, ha⟩ := (exists_balancedTorusHom_eq_iff ω side _).2 ⟨P, hP, rfl⟩
    obtain ⟨b, hb⟩ := (exists_balancedTorusHom_eq_iff ω side _).2
      ⟨Q, range_squareHom_le_balanced ω side hQ, rfl⟩
    refine ⟨a, b, ?_, by rw [ha, hb]⟩
    rintro rfl
    rw [map_zero] at hb
    exact hQ0 (toFractionField_eq_zero_iff.1 hb.symm)
  · rintro ⟨a, b, -, rfl⟩
    obtain ⟨P, hP, hPa⟩ := (exists_balancedTorusHom_eq_iff ω side _).1 ⟨a, rfl⟩
    obtain ⟨Q, hQ, hQb⟩ := (exists_balancedTorusHom_eq_iff ω side _).1 ⟨b, rfl⟩
    rw [← hPa, ← hQb]
    exact toFractionField_mul_inv_mem_balancedFraction ω side hP hQ

/-- The isomorphism from the skew field of fractions of the quantum torus of the balanced
weights onto the square root fraction algebra, for finitely many edges: it extends the map that
sends the generator of a balanced weight to the image of the monomial with that exponent. -/
noncomputable def balancedFractionEquiv [Finite E] :
    QuantumTorus.FractionField R ω (balancedForm side) ≃ₐ[R] balancedFraction ω side :=
  OreLocalization.equivSubalgebra (balancedTorusHom ω side) (balancedTorusHom_injective ω side)
    (balancedFraction ω side) (fun _ _ ha hb => exists_right_common_multiple ha hb)
    (mem_balancedFraction_iff_exists_balancedTorusHom ω side)

/-- The isomorphism onto the square root fraction algebra is the extension to fractions of the
map from the quantum torus of the balanced weights. -/
theorem coe_balancedFractionEquiv [Finite E]
    (y : QuantumTorus.FractionField R ω (balancedForm side)) :
    (balancedFractionEquiv ω side y : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      FractionField.lift (balancedTorusHom ω side) (balancedTorusHom_injective ω side) y :=
  rfl

/-- The isomorphism onto the square root fraction algebra sends the generator of a balanced
weight to the image of the monomial with that exponent. -/
theorem coe_balancedFractionEquiv_e [Finite E] (k : Surface.balancedExponents side) :
    (balancedFractionEquiv ω side
        (toFractionField ω (balancedForm side) (e ω (balancedForm side) k)) :
      QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side k) := by
  rw [coe_balancedFractionEquiv, FractionField.lift_toFractionField, balancedTorusHom_e]

/-- The inverse of the isomorphism onto the square root fraction algebra sends the image of a
balanced monomial to the generator of its exponent. -/
theorem balancedFractionEquiv_symm_apply [Finite E] (x : balancedFraction ω side)
    (k : Surface.balancedExponents side)
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side k)) :
    (balancedFractionEquiv ω side).symm x =
      toFractionField ω (balancedForm side) (e ω (balancedForm side) k) := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (hx.trans (coe_balancedFractionEquiv_e ω side k).symm)

/-- An element of the Chekhov–Fock algebra whose product with a non-zero balanced element is
balanced is itself balanced. -/
theorem mem_balanced_of_mul_mem {P Q : ChekhovFock R ω side} (hQ : Q ∈ balanced ω side)
    (hQ0 : Q ≠ 0) (h : P * Q ∈ balanced ω side) : P ∈ balanced ω side :=
  QuantumTorus.mem_latticeSubalgebra_of_mul_mem (Surface.balancedExponents side) hQ hQ0 h

/-- The image of an element of the Chekhov–Fock algebra lies in the square root fraction algebra
exactly when the element is balanced. -/
theorem toFractionField_mem_balancedFraction_iff {P : ChekhovFock R ω side} :
    toFractionField ω (Surface.edgeForm side) P ∈ balancedFraction ω side ↔
      P ∈ balanced ω side := by
  constructor
  · rintro ⟨P', hP', Q, hQ, hQ0, h⟩
    have hQ0' : toFractionField ω (Surface.edgeForm side) Q ≠ 0 := toFractionField_ne_zero hQ0
    have h' : toFractionField ω (Surface.edgeForm side) (P * Q) =
        toFractionField ω (Surface.edgeForm side) P' := by
      rw [map_mul, h, inv_mul_cancel_right₀ hQ0']
    have h'' : P * Q = P' := toFractionField_injective h'
    refine mem_balanced_of_mul_mem ω side (range_squareHom_le_balanced ω side hQ) hQ0 ?_
    rw [h'']
    exact hP'
  · exact toFractionField_mem_balancedFraction ω side

/-- Any two non-zero elements of the image of `squareHom` have a non-zero common left multiple
in that image. -/
theorem exists_left_common_multiple_range_squareHom {a b : ChekhovFock R ω side}
    (ha : a ∈ (squareHom ω side).range) (hb : b ∈ (squareHom ω side).range) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) :
    ∃ u ∈ (squareHom (R := R) ω side).range, ∃ v ∈ (squareHom (R := R) ω side).range,
      u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  obtain ⟨x, hxa⟩ := ha
  obtain ⟨y, hyb⟩ := hb
  have hxa' : squareHom ω side x = a := hxa
  have hyb' : squareHom ω side y = b := hyb
  subst hxa' hyb'
  have hx : x ≠ 0 := fun h => ha0 (by rw [h, map_zero])
  have hy : y ≠ 0 := fun h => hb0 (by rw [h, map_zero])
  obtain ⟨u, v, hu, hv, h⟩ := QuantumTorus.exists_left_common_multiple hx hy
  refine ⟨squareHom ω side u, ⟨u, rfl⟩, squareHom ω side v, ⟨v, rfl⟩, ?_, ?_, ?_⟩
  · exact fun h0 => hu (squareHom_injective ω side (by rw [h0, map_zero]))
  · exact fun h0 => hv (squareHom_injective ω side (by rw [h0, map_zero]))
  · rw [← map_mul, ← map_mul, h]

/-- Every element of the square root fraction algebra is also a left fraction: the inverse of a
non-zero element of the image of the squares times a balanced element. -/
theorem exists_eq_inv_mul_of_mem_balancedFraction
    {x : QuantumTorus.FractionField R ω (Surface.edgeForm side)}
    (hx : x ∈ balancedFraction ω side) :
    ∃ P ∈ balanced ω side, ∃ Q ∈ (squareHom ω side).range, Q ≠ 0 ∧
      x = (toFractionField ω (Surface.edgeForm side) Q)⁻¹ *
        toFractionField ω (Surface.edgeForm side) P := by
  obtain ⟨P, hP, Q, hQ, hQ0, rfl⟩ := hx
  have hιQ : toFractionField ω (Surface.edgeForm side) Q ≠ 0 := toFractionField_ne_zero hQ0
  refine Submodule.span_induction (p := fun P _ => ∃ P' ∈ balanced ω side,
    ∃ Q' ∈ (squareHom ω side).range, Q' ≠ 0 ∧
      toFractionField ω (Surface.edgeForm side) P *
          (toFractionField ω (Surface.edgeForm side) Q)⁻¹ =
        (toFractionField ω (Surface.edgeForm side) Q')⁻¹ *
          toFractionField ω (Surface.edgeForm side) P') ?_ ?_ ?_ ?_
    ((mem_balanced_iff ω side).mp hP)
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨b, hb, hconj⟩ := exists_squareHom_conj ω side (-l) hQ
    have hinv : monomial (R := R) ω side (-l) * monomial ω side l = 1 := by
      rw [monomial_eq_e, monomial_eq_e, e_neg_mul_e, Surface.edgeForm_self, neg_zero, zpow_zero,
        Units.val_one, one_smul]
    have hinv' : monomial (R := R) ω side l * monomial ω side (-l) = 1 := by
      rw [monomial_eq_e, monomial_eq_e, e_mul_e_neg, Surface.edgeForm_self, neg_zero, zpow_zero,
        Units.val_one, one_smul]
    have hcomm : monomial ω side l * Q = b * monomial ω side l := by
      calc monomial ω side l * Q = monomial ω side l * (Q * monomial ω side (-l)) *
            monomial ω side l := by rw [mul_assoc, mul_assoc, hinv, mul_one]
        _ = b * monomial ω side l := by rw [hconj, ← mul_assoc, hinv', one_mul]
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hcomm
      rcases mul_eq_zero.mp hcomm with h1 | h1
      · exact monomial_ne_zero ω side l h1
      · exact hQ0 h1
    have hιb : toFractionField ω (Surface.edgeForm side) b ≠ 0 := toFractionField_ne_zero hb0
    refine ⟨monomial ω side l, monomial_mem_balanced ω side hl, b, hb, hb0, ?_⟩
    rw [mul_inv_eq_iff_eq_mul₀ hιQ, mul_assoc, ← map_mul, hcomm, map_mul,
      inv_mul_cancel_left₀ hιb]
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _,
      (one_ne_zero : (1 : QuantumTorus R ω (Surface.edgeForm side)) ≠ 0), by
        rw [map_zero, zero_mul, mul_zero]⟩
  · rintro u v _ _ ⟨P₁, hP₁, Q₁, hQ₁, hQ₁0, h₁⟩ ⟨P₂, hP₂, Q₂, hQ₂, hQ₂0, h₂⟩
    obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ :=
      exists_left_common_multiple_range_squareHom ω side hQ₁ hQ₂ hQ₁0 hQ₂0
    have hιa : toFractionField ω (Surface.edgeForm side) a ≠ 0 := toFractionField_ne_zero ha0
    have hιb : toFractionField ω (Surface.edgeForm side) b ≠ 0 := toFractionField_ne_zero hb0
    refine ⟨a * P₁ + b * P₂, Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (range_squareHom_le_balanced ω side ha) hP₁)
      (Subalgebra.mul_mem _ (range_squareHom_le_balanced ω side hb) hP₂), a * Q₁,
      Subalgebra.mul_mem _ ha hQ₁, mul_ne_zero ha0 hQ₁0, ?_⟩
    rw [map_add, add_mul, h₁, h₂, map_add, mul_add]
    congr 1
    · rw [map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hιa]
    · rw [hab, map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hιb]
  · rintro r u _ ⟨P₁, hP₁, Q₁, hQ₁, hQ₁0, h₁⟩
    refine ⟨r • P₁, Subalgebra.smul_mem _ hP₁ r, Q₁, hQ₁, hQ₁0, ?_⟩
    rw [map_smul, smul_mul_assoc, h₁, map_smul, mul_smul_comm]

/-- For finitely many edges, the square root fraction algebra is the set of the left fractions
with balanced numerator and non-zero denominator in the image of the squares. -/
theorem mem_balancedFraction_iff_exists_inv_mul [Finite E]
    (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) :
    x ∈ balancedFraction ω side ↔
      ∃ P ∈ balanced ω side, ∃ Q ∈ (squareHom ω side).range, Q ≠ 0 ∧
        x = (toFractionField ω (Surface.edgeForm side) Q)⁻¹ *
          toFractionField ω (Surface.edgeForm side) P := by
  constructor
  · exact exists_eq_inv_mul_of_mem_balancedFraction ω side
  · rintro ⟨P, hP, Q, hQ, -, rfl⟩
    exact Subalgebra.mul_mem _
      (inv_mem_balancedFraction ω side (toFractionField_mem_balancedFraction ω side
        (range_squareHom_le_balanced ω side hQ)))
      (toFractionField_mem_balancedFraction ω side hP)

end ChekhovFock

end Skein
