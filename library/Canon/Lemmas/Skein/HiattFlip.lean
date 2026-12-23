import Canon.Lemmas.Skein.BalancedFraction
import Canon.Lemmas.Surface.FlipBalanced
import Canon.Lemmas.QuantumTorus.FlipRelations
import Canon.Lemmas.QuantumTorus.DilogTwist

/-!
# Hiatt's coordinate change for a diagonal exchange: construction

Let `side'` be the labelling after the diagonal exchange of `side` at an edge `i` shared by two
different faces and a side at these two places only, with finitely many edges. This file builds
an isomorphism from the square root fraction algebra of `side'` onto that of `side` and computes
its values on the balanced monomials: they are the values by which Hiatt's coordinate change is
characterised. It also proves that a homomorphism out of a square root fraction algebra is
determined by its values on the balanced monomials.

The construction goes through the skew fields of fractions of the quantum tori of the balanced
weights: the exponent map of the exchange is an isometry between the lattices of balanced
weights, which gives a monomial isomorphism, and this is followed by the mutation in the
direction of twice the basis weight of `i`.

## Main definitions and results

* `Skein.ChekhovFock.hiattFlipEquiv`: Hiatt's isomorphism for a diagonal exchange.
* `Skein.ChekhovFock.coe_hiattFlipEquiv_monomial`: its values on the balanced monomials.
* `Skein.ChekhovFock.algHom_ext_balancedFraction`: homomorphisms out of a square root fraction
  algebra that agree on the balanced monomials are equal.
* `Skein.ChekhovFock.monomialChange`: the isomorphism of square root fraction algebras induced
  by an isometry of the lattices of balanced weights, with its special cases
  `Skein.ChekhovFock.inversionEquiv` and `Skein.ChekhovFock.reindexEquiv`.
* `Skein.ChekhovFock.coe_flip_flip_monomial`: the coordinate changes of two successive exchanges
  of the same diagonal compose to the identification of the balanced monomials.
* `Skein.ChekhovFock.coe_flip_bonahonWong`: for a square with four distinct sides, the values on
  the balanced monomials give the formula of Bonahon and Wong for the coordinate change, on
  their normal form of the balanced monomials. Its proof compares two families of elements
  multiplying like the monomials of a quantum torus (`Skein.IsTwisted.exists_prod_zpow_eq`,
  `Skein.IsTwisted.dilogRatio_mul`).
* `Skein.ChekhovFock.commute_flip_sq_gen`: the coordinate change of a diagonal exchange is local:
  the image of an element commuting with the squares of the generators of a set of edges away
  from the square, or containing its diagonal, commutes with these squares again.
* `Skein.ChekhovFock.zpow_two_mul_edgeForm_eq_one_of_commute`: two monomials commute in the skew
  field of fractions only if `ω` to the power twice the edge form of their exponents is `1`.
-/

namespace Skein

namespace IsTwisted

variable {K : Type*} [CommRing K] {D D' : Type*} [DivisionRing D] [Algebra K D]
  [DivisionRing D'] [Algebra K D'] {L L' : Type*} [AddCommGroup L] [AddCommGroup L']
  {q : Kˣ} {ω : L →+ L →+ ℤ} {E : L → D} {E' : L → D'}

/-- Two families twisted by the same form have the same structure constants: an ordered product
of members of one family and the product of the corresponding members of the other are the same
unit multiple of the members at the sum. -/
theorem exists_list_prod_eq (h : IsTwisted q ω E) (h' : IsTwisted q ω E') (l : List L) :
    ∃ c : Kˣ, (l.map E).prod = (c : K) • E l.sum ∧ (l.map E').prod = (c : K) • E' l.sum := by
  induction l with
  | nil => exact ⟨1, by simp [h.map_zero], by simp [h'.map_zero]⟩
  | cons a l ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    refine ⟨c * q ^ ω a l.sum, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hc, mul_smul_comm, h.mul, smul_smul, List.sum_cons,
        Units.val_mul]
    · rw [List.map_cons, List.prod_cons, hc', mul_smul_comm, h'.mul, smul_smul, List.sum_cons,
        Units.val_mul]

/-- Twisting a twisted family by dilogarithm ratios: if every member `E k` satisfies
`E k * x = q ^ (2 * s k) • x * E k` for an additive map `s`, then the family
`k ↦ F_(s k)(x) * E k` is twisted by the same form. -/
theorem dilogRatio_mul {t : Kˣ} (h : IsTwisted t ω E) {x : D} (s : L →+ ℤ)
    (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0)
    (hs : ∀ k, E k * x = (((q ^ (2 * s k) : Kˣ) : K) • x) * E k) :
    IsTwisted t ω (fun k => dilogRatio q x (s k) * E k) := by
  refine ⟨by simp [h.map_zero, dilogRatio_zero], fun k l => ?_⟩
  change dilogRatio q x (s k) * E k * (dilogRatio q x (s l) * E l) = _
  rw [mul_assoc, ← mul_assoc (E k), ← mul_assoc, dilogRatio_mul_mul_dilogRatio hx (hs k),
    mul_assoc, h.mul, mul_smul_comm]
  simp only [_root_.map_add]

/-- Precomposing a twisted family with an additive map from another lattice, along which the
form pulls back to `ω'`, gives a family twisted by `ω'`. -/
theorem comp_hom (h : IsTwisted q ω E) (P : L' →+ L) {ω' : L' →+ L' →+ ℤ}
    (hP : ∀ x y, ω (P x) (P y) = ω' x y) : IsTwisted q ω' (fun x => E (P x)) := by
  refine ⟨by simp only [_root_.map_zero, h.map_zero], fun x y => ?_⟩
  simp only [h.mul, hP, _root_.map_add]

/-- A power of a unit multiple of an element of a division algebra. -/
theorem units_smul_zpow (c : Kˣ) (y : D) (n : ℤ) :
    ((c : K) • y) ^ n = ((c ^ n : Kˣ) : K) • y ^ n := by
  have hc : Commute (algebraMap K D (c : K)) y := Algebra.commutes _ _
  rw [Algebra.smul_def, Algebra.smul_def, hc.mul_zpow]
  congr 1
  have h := map_zpow (Units.map (algebraMap K D : K →* D)) c n
  have h2 := congrArg Units.val h
  rw [Units.coe_map, Units.val_zpow_eq_zpow_val, Units.coe_map] at h2
  exact h2.symm

/-- Words in two families twisted by the same alternating form have the same structure
constants: the ordered product of the powers `(c • E b) ^ n`, for a list of units `c`, weights
`b` and exponents `n`, is a unit multiple of the member at the total weight `∑ n • b`, and the
product of the corresponding powers in the other family is the same multiple of its member at
that weight. -/
theorem exists_prod_zpow_eq (h : IsTwisted q ω E) (h' : IsTwisted q ω E')
    (hω : ∀ x, ω x x = 0) (l : List (Kˣ × L × ℤ)) :
    ∃ c : Kˣ,
      (l.map fun p => ((p.1 : K) • E p.2.1) ^ p.2.2).prod =
          (c : K) • E (l.map fun p => p.2.2 • p.2.1).sum ∧
        (l.map fun p => ((p.1 : K) • E' p.2.1) ^ p.2.2).prod =
          (c : K) • E' (l.map fun p => p.2.2 • p.2.1).sum := by
  induction l with
  | nil => exact ⟨1, by simp [h.map_zero], by simp [h'.map_zero]⟩
  | cons p l ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    refine ⟨p.1 ^ p.2.2 * c * q ^ ω (p.2.2 • p.2.1) (l.map fun p => p.2.2 • p.2.1).sum, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hc, units_smul_zpow, h.zpow hω, smul_mul_smul_comm,
        h.mul, smul_smul, List.map_cons, List.sum_cons, Units.val_mul, Units.val_mul]
    · rw [List.map_cons, List.prod_cons, hc', units_smul_zpow, h'.zpow hω, smul_mul_smul_comm,
        h'.mul, smul_smul, List.map_cons, List.sum_cons, Units.val_mul, Units.val_mul]

end IsTwisted

namespace ChekhovFock

open QuantumTorus

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
  (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
  (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))

/-- In a division ring, `(1 + u)⁻¹ * u = (1 + u⁻¹)⁻¹` for `u ≠ 0`. -/
theorem inv_one_add_mul_self {D : Type*} [DivisionRing D] {u : D} (hu : u ≠ 0) :
    (1 + u)⁻¹ * u = (1 + u⁻¹)⁻¹ := by
  have h : 1 + u⁻¹ = u⁻¹ * (1 + u) := by
    rw [mul_add, mul_one, inv_mul_cancel₀ hu, add_comm]
  rw [h, mul_inv_rev, inv_inv]

/-- In an algebra over `R` that is a division ring, the inverse of a unit scalar multiple is the
inverse scalar multiple of the inverse. -/
theorem inv_units_smul {R D : Type*} [CommRing R] [DivisionRing D] [Algebra R D] (c : Rˣ)
    (x : D) : ((c : R) • x)⁻¹ = ((c⁻¹ : Rˣ) : R) • x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero, inv_zero, smul_zero]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [smul_mul_smul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
      mul_inv_cancel₀ hx]

omit [DecidableEq F] [DecidableEq E] in
/-- The images of two monomials multiply in the skew field of fractions as in the Chekhov–Fock
algebra. -/
theorem toFractionField_monomial_mul (k l : E → ℤ) :
    toFractionField ω (Surface.edgeForm side) (monomial ω side k) *
        toFractionField ω (Surface.edgeForm side) (monomial ω side l) =
      ((ω ^ Surface.edgeForm side k l : Rˣ) : R) •
        toFractionField ω (Surface.edgeForm side) (monomial ω side (k + l)) := by
  simp only [monomial_eq_e]
  exact FractionField.toFractionField_e_mul k l

omit [DecidableEq F] [DecidableEq E] in
/-- The inverse of the image of a monomial in the skew field of fractions is the image of the
monomial with the opposite exponent. -/
theorem inv_toFractionField_monomial (k : E → ℤ) :
    (toFractionField ω (Surface.edgeForm side) (monomial ω side k))⁻¹ =
      toFractionField ω (Surface.edgeForm side) (monomial ω side (-k)) := by
  have h := FractionField.inv_toFractionField_e (q := ω) (ω := Surface.edgeForm side) k
  rw [Surface.edgeForm_self, zpow_zero, Units.val_one, one_smul] at h
  rw [monomial_eq_e, monomial_eq_e]
  exact h

omit [DecidableEq F] [DecidableEq E] in
/-- The image of a monomial in the skew field of fractions is not zero. -/
theorem toFractionField_monomial_ne_zero (k : E → ℤ) :
    toFractionField ω (Surface.edgeForm side) (monomial ω side k) ≠ 0 :=
  toFractionField_ne_zero (monomial_ne_zero ω side k)

omit [DecidableEq F] [DecidableEq E] in
/-- In the skew field of fractions, `1 + c • M` is not zero when `M` is the image of a monomial
with non-zero exponent. -/
theorem one_add_smul_toFractionField_monomial_ne_zero (c : R) {k : E → ℤ} (hk : k ≠ 0) :
    1 + c • toFractionField ω (Surface.edgeForm side) (monomial ω side k) ≠ 0 := by
  have h := toFractionField_ne_zero (q := ω) (ω := Surface.edgeForm side)
    (one_add_smul_e_ne_zero c hk)
  rw [monomial_eq_e]
  rwa [map_add, map_one, map_smul] at h

/-- The exponent map of the diagonal exchange carries the edge form restricted to the balanced
weights of the new labelling to the one of the old labelling. -/
theorem balancedForm_flipExponentEquiv
    (x y : Surface.balancedExponents (Surface.flipSide side f₁ k₁ f₂ k₂)) :
    balancedForm side (Surface.flipExponentEquiv side f₁ k₁ f₂ k₂ hf h₁₂ hi x)
        (Surface.flipExponentEquiv side f₁ k₁ f₂ k₂ hf h₁₂ hi y) =
      balancedForm (Surface.flipSide side f₁ k₁ f₂ k₂) x y :=
  (Surface.edgeForm_flipSide side f₁ k₁ f₂ k₂ hf h₁₂ hi x y).symm

omit [DecidableEq F] [IsDomain R] in
/-- Twice the basis weight of the diagonal, with the half of the edge form against the basis
weight of the diagonal, is a direction of mutation of the quantum torus of the balanced weights
with parameter `ω`, for the dilogarithm parameter `ω ^ 4`. -/
theorem isDirection_flip :
    DilogTwist.IsDirection ω (ω ^ 4) (balancedForm side) (Surface.flipDirection side f₁ k₁)
      (Surface.flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi) := by
  refine ⟨Surface.flipShift_flipDirection side f₁ k₁ f₂ k₂ hf h₁₂ hi, fun k => ?_⟩
  have h1 : balancedForm side k (Surface.flipDirection side f₁ k₁) =
      2 * Surface.edgeForm side k (Pi.single (side f₁ k₁) 1) :=
    (restrict_apply (Surface.edgeForm side) (Surface.balancedExponents side) k
      (Surface.flipDirection side f₁ k₁)).symm.trans
      (Surface.edgeForm_flipDirection_right side f₁ k₁ k)
  have h2 : balancedForm side (Surface.flipDirection side f₁ k₁) k =
      -(2 * Surface.edgeForm side k (Pi.single (side f₁ k₁) 1)) :=
    (restrict_apply (Surface.edgeForm side) (Surface.balancedExponents side)
      (Surface.flipDirection side f₁ k₁) k).symm.trans
      (Surface.edgeForm_flipDirection_left side f₁ k₁ k)
  rw [h1, h2, ← Surface.two_mul_flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi k, ← zpow_natCast ω 4,
    ← zpow_mul]
  congr 1
  push_cast
  ring

/-- Hiatt's coordinate change on the skew fields of fractions of the quantum tori of the
balanced weights: the monomial isomorphism of the exponent map of the diagonal exchange,
followed by the mutation in the direction of twice the basis weight of the diagonal. -/
noncomputable def hiattTorusEquiv :
    QuantumTorus.FractionField R ω (balancedForm (Surface.flipSide side f₁ k₁ f₂ k₂)) ≃ₐ[R]
      QuantumTorus.FractionField R ω (balancedForm side) :=
  (FractionField.monomialEquiv (Surface.flipExponentEquiv side f₁ k₁ f₂ k₂ hf h₁₂ hi)
    (balancedForm_flipExponentEquiv side f₁ k₁ f₂ k₂ hf h₁₂ hi)).trans
    (mutationEquiv (ω ^ 4) (Surface.flipDirection side f₁ k₁)
      (Surface.flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi)
      (isDirection_flip ω side f₁ k₁ f₂ k₂ hf h₁₂ hi) (Surface.flipHeight side f₁ k₁)
      (Surface.flipHeight_flipDirection_pos side f₁ k₁))

/-- The value of Hiatt's coordinate change on the generator of a balanced weight `x` of the new
labelling: a dilogarithm ratio in the square of the generator of the diagonal, times the
generator of the image of `x` under the exponent map. -/
theorem hiattTorusEquiv_e
    (x : Surface.balancedExponents (Surface.flipSide side f₁ k₁ f₂ k₂)) :
    hiattTorusEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi
        (toFractionField ω (balancedForm (Surface.flipSide side f₁ k₁ f₂ k₂))
          (e ω (balancedForm (Surface.flipSide side f₁ k₁ f₂ k₂)) x)) =
      dilogRatio (ω ^ 4)
          (toFractionField ω (balancedForm side)
            (e ω (balancedForm side) (Surface.flipDirection side f₁ k₁)))
          (Surface.flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi
            (Surface.flipExponentEquiv side f₁ k₁ f₂ k₂ hf h₁₂ hi x)) *
        toFractionField ω (balancedForm side)
          (e ω (balancedForm side) (Surface.flipExponentEquiv side f₁ k₁ f₂ k₂ hf h₁₂ hi x)) := by
  unfold hiattTorusEquiv
  rw [AlgEquiv.trans_apply, FractionField.monomialEquiv_e, mutationEquiv_e]

variable [Finite E]

/-- Hiatt's coordinate change for the diagonal exchange in the square of the faces `f₁`, `f₂`:
the isomorphism from the square root fraction algebra of the labelling after the exchange onto
that of `side`, obtained from `hiattTorusEquiv` through the identification of the square root
fraction algebras with skew fields of fractions of quantum tori. -/
noncomputable def hiattFlipEquiv :
    balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R] balancedFraction ω side :=
  (balancedFractionEquiv ω (Surface.flipSide side f₁ k₁ f₂ k₂)).symm.trans
    ((hiattTorusEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi).trans (balancedFractionEquiv ω side))

/-- **The values of Hiatt's coordinate change.** When the edge `i = side f₁ k₁ = side f₂ k₂` is
shared by two different faces and is a side at these two places only, the isomorphism
`hiattFlipEquiv` sends the monomial of a balanced weight `k` of the new labelling to a
dilogarithm ratio in the square of the generator of the diagonal times the monomial of the old
labelling whose exponent is `k` away from the diagonal and `k b + k d - k i` at the diagonal,
where `a, b` and `c, d` are the sides of `f₁` and `f₂` that follow the diagonal. -/
theorem coe_hiattFlipEquiv_monomial (k : E → ℤ)
    (hk : k ∈ Surface.balancedExponents (Surface.flipSide side f₁ k₁ f₂ k₂))
    (x : balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂))
    (hx : (x : QuantumTorus.FractionField R ω
        (Surface.edgeForm (Surface.flipSide side f₁ k₁ f₂ k₂))) =
      toFractionField ω (Surface.edgeForm (Surface.flipSide side f₁ k₁ f₂ k₂))
        (monomial ω (Surface.flipSide side f₁ k₁ f₂ k₂) k)) :
    (hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi x :
        QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      dilogRatio (ω ^ 4)
          (toFractionField ω (Surface.edgeForm side)
            (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
          ((k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
            k (side f₂ (k₂ + 2))) / 2) *
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Function.update k (side f₁ k₁)
            (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))) := by
  obtain ⟨ha, hb, hc, hd, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  have hx' := balancedFractionEquiv_symm_apply ω (Surface.flipSide side f₁ k₁ f₂ k₂) x
    ⟨k, hk⟩ hx
  have h1 : (hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi x :
      QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      FractionField.lift (balancedTorusHom ω side) (balancedTorusHom_injective ω side)
        (hiattTorusEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi
          ((balancedFractionEquiv ω (Surface.flipSide side f₁ k₁ f₂ k₂)).symm x)) :=
    rfl
  rw [h1, hx', hiattTorusEquiv_e, map_mul,
    DilogTwist.map_ratio (D := QuantumTorus.FractionField R ω (balancedForm side))
      (E := QuantumTorus.FractionField R ω (Surface.edgeForm side)),
    FractionField.lift_toFractionField, FractionField.lift_toFractionField, balancedTorusHom_e,
    balancedTorusHom_e, Surface.flipShift_apply, Surface.coe_flipExponentEquiv,
    Surface.coe_flipDirection, Surface.flipExponent_apply_of_ne _ _ _ _ _ _ ha,
    Surface.flipExponent_apply_of_ne _ _ _ _ _ _ hb,
    Surface.flipExponent_apply_of_ne _ _ _ _ _ _ hc,
    Surface.flipExponent_apply_of_ne _ _ _ _ _ _ hd]
  rfl

omit [DecidableEq F] [DecidableEq E] in
/-- Two algebra homomorphisms out of the square root fraction algebra of finitely many edges
that agree on the images of the balanced monomials are equal. -/
theorem algHom_ext_balancedFraction {A : Type*} [Ring A] [Algebra R A]
    {φ ψ : balancedFraction ω side →ₐ[R] A}
    (h : ∀ k ∈ Surface.balancedExponents side, ∀ x : balancedFraction ω side,
      (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
        toFractionField ω (Surface.edgeForm side) (monomial ω side k) → φ x = ψ x) :
    φ = ψ := by
  have key : φ.comp (balancedFractionEquiv ω side).toAlgHom =
      ψ.comp (balancedFractionEquiv ω side).toAlgHom :=
    FractionField.algHom_ext_e (q := ω) (Λ := Surface.balancedExponents side)
      (ω := balancedForm side) fun k => h k k.2 _ (coe_balancedFractionEquiv_e ω side k)
  ext x
  have hx := DFunLike.congr_fun key ((balancedFractionEquiv ω side).symm x)
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at hx
  have hx' : (balancedFractionEquiv ω side).toAlgHom ((balancedFractionEquiv ω side).symm x) =
      x := (balancedFractionEquiv ω side).apply_symm_apply x
  rw [hx'] at hx
  exact hx

section MonomialChange

variable {F F' E E' : Type*} [Fintype F] [Fintype F'] [Finite E] [Finite E'] {R : Type*}
  [CommRing R] [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (side' : F' → Fin 3 → E')
  (N : Surface.balancedExponents side' ≃+ Surface.balancedExponents side)
  (hN : ∀ a b, balancedForm side (N a) (N b) = balancedForm side' a b)

/-- The isomorphism between the square root fraction algebras of two labellings induced by an
isometry `N` between their lattices of balanced weights: it sends the monomial of a balanced
weight `k` to the monomial of `N k`. -/
noncomputable def monomialChange :
    balancedFraction ω side' ≃ₐ[R] balancedFraction ω side :=
  (balancedFractionEquiv ω side').symm.trans
    ((FractionField.monomialEquiv N hN).trans (balancedFractionEquiv ω side))

/-- The isomorphism induced by an isometry `N` of the lattices of balanced weights sends the
monomial of a balanced weight `k` to the monomial of `N k`. -/
theorem coe_monomialChange (k : Surface.balancedExponents side')
    (x : balancedFraction ω side')
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') (monomial ω side' k)) :
    (monomialChange ω side side' N hN x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side (N k)) := by
  have hx' := balancedFractionEquiv_symm_apply ω side' x k hx
  have h1 : monomialChange ω side side' N hN x =
      balancedFractionEquiv ω side (FractionField.monomialEquiv N hN
        ((balancedFractionEquiv ω side').symm x)) := rfl
  rw [h1, hx', FractionField.monomialEquiv_e, coe_balancedFractionEquiv_e]

end MonomialChange

section Inversion

variable {F E : Type*} [Fintype F] [Finite E] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
  (side : F → Fin 3 → E)

/-- The automorphism of the square root fraction algebra that inverts every generator: it sends
the monomial of a balanced weight `k` to the monomial of `-k`. -/
noncomputable def inversionEquiv : balancedFraction ω side ≃ₐ[R] balancedFraction ω side :=
  monomialChange ω side side (AddEquiv.neg (Surface.balancedExponents side)) fun a b => by
    rw [AddEquiv.neg_apply, AddEquiv.neg_apply, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg]

/-- The inversion automorphism sends the monomial of a balanced weight `k` to that of `-k`. -/
theorem coe_inversionEquiv (k : E → ℤ) (hk : k ∈ Surface.balancedExponents side)
    (x : balancedFraction ω side)
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side k)) :
    (inversionEquiv ω side x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side (-k)) :=
  coe_monomialChange ω side side _ _ ⟨k, hk⟩ x hx

end Inversion

section Reindex

variable {F F' E E' : Type*} [Fintype F] [Fintype F'] (side : F → Fin 3 → E)
  (side' : F' → Fin 3 → E') (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
  (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k))

include h in
omit [Fintype F] [Fintype F'] in
/-- When the faces of `side'` are those of `side` re-indexed through `τ`, with their sides
renumbered cyclically and their edges re-indexed through `σ`, the sum of a weight over the three
sides of a face of `side'` is the sum of the re-indexed weight over the sides of the
corresponding face of `side`. -/
theorem sum_side_reindex (k : E' → ℤ) (f : F) :
    k (side' (τ f) 0) + k (side' (τ f) 1) + k (side' (τ f) 2) =
      k (σ (side f 0)) + k (σ (side f 1)) + k (σ (side f 2)) := by
  rw [← Fin.sum_univ_three fun j => k (side' (τ f) j),
    ← Fin.sum_univ_three fun j => k (σ (side f j)),
    ← Equiv.sum_comp (Equiv.addRight (r f)) fun j => k (side' (τ f) j)]
  exact Finset.sum_congr rfl fun j _ => by rw [Equiv.coe_addRight, h]

/-- When the faces of `side'` are those of `side` re-indexed through `τ`, with their sides
renumbered cyclically and their edges re-indexed through `σ`, the balanced weights of `side'`
are identified with those of `side`: the weight `k` goes to `k ∘ σ`. -/
def reindexExponentEquiv :
    Surface.balancedExponents side' ≃+ Surface.balancedExponents side where
  toFun k := ⟨fun e => (k : E' → ℤ) (σ e), fun f => by
    have h1 := k.2 (τ f)
    rw [sum_side_reindex side side' σ τ r h] at h1
    exact h1⟩
  invFun l := ⟨fun e' => (l : E → ℤ) (σ.symm e'), fun f' => by
    have h1 := l.2 (τ.symm f')
    have h2 := sum_side_reindex side side' σ τ r h (fun e' => (l : E → ℤ) (σ.symm e'))
      (τ.symm f')
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
    exact (iff_of_eq (congrArg Even h2)).mpr h1⟩
  left_inv k := Subtype.ext (funext fun e' => by simp)
  right_inv l := Subtype.ext (funext fun e => by simp)
  map_add' _ _ := rfl

/-- Re-indexing the faces and the edges and renumbering the sides of the faces cyclically
carries the edge form of the re-indexed labelling to the edge form of the given one. -/
theorem balancedForm_reindexExponentEquiv (a b : Surface.balancedExponents side') :
    balancedForm side (reindexExponentEquiv side side' σ τ r h a)
        (reindexExponentEquiv side side' σ τ r h b) = balancedForm side' a b := by
  change Surface.edgeForm side _ _ = Surface.edgeForm side' _ _
  rw [Surface.edgeForm_apply, Surface.edgeForm_apply]
  refine Eq.trans ?_ (Equiv.sum_comp τ _)
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (r f)) _)
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight]
  rw [add_right_comm k (r f) 1, h, h]
  rfl

variable [Finite E] [Finite E'] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)

/-- The isomorphism from the square root fraction algebra of the labelling `side'`, whose faces
are those of `side` re-indexed through `τ` with their sides renumbered cyclically and their
edges re-indexed through `σ`, onto that of `side`, which sends the monomial with a balanced
exponent `k` to the monomial with exponent `k ∘ σ`. -/
noncomputable def reindexEquiv :
    balancedFraction ω side' ≃ₐ[R] balancedFraction ω side :=
  monomialChange ω side side' (reindexExponentEquiv side side' σ τ r h)
    (balancedForm_reindexExponentEquiv side side' σ τ r h)

/-- The re-indexing isomorphism sends the monomial with a balanced exponent `k` to the monomial
with exponent `k ∘ σ`. -/
theorem coe_reindexEquiv (k : E' → ℤ) (hk : k ∈ Surface.balancedExponents side')
    (x : balancedFraction ω side')
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') (monomial ω side' k)) :
    (reindexEquiv side side' σ τ r h ω x :
        QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side (k ∘ σ)) :=
  coe_monomialChange ω side side' _ _ ⟨k, hk⟩ x hx

end Reindex

section MapDilogRatio

variable {K : Type*} [CommRing K] {D D' : Type*} [DivisionRing D] [Algebra K D]
  [DivisionRing D'] [Algebra K D']

/-- An algebra homomorphism between subalgebras of division rings carries a dilogarithm ratio
lying in the first subalgebra to the dilogarithm ratio of the image. -/
theorem coe_map_dilogRatio {B' : Subalgebra K D'} {B : Subalgebra K D} (θ : B' →ₐ[K] B)
    (q : Kˣ) (x' d' : B') (s : ℤ) (hne : ∀ a : ℤ, dilogFactor q (x' : D') a ≠ 0)
    (hd' : (d' : D') = dilogRatio q (x' : D') s) :
    (θ d' : D) = dilogRatio q (θ x' : D) s := by
  have hval' : ∀ (y : B') (n : ℕ), ((dilogPoly q y n : B') : D') = dilogPoly q (y : D') n :=
    fun y n => map_dilogPoly B'.val q y n
  have hval : ∀ (y : B) (n : ℕ), ((dilogPoly q y n : B) : D) = dilogPoly q (y : D) n :=
    fun y n => map_dilogPoly B.val q y n
  unfold dilogRatio at hd' ⊢
  split_ifs at hd' ⊢ with hs
  · have h1 : d' = dilogPoly q x' s.toNat := Subtype.ext (hd'.trans (hval' _ _).symm)
    rw [h1, map_dilogPoly θ, hval]
  · have hcx : ∀ y : B', (((((q ^ (2 * s) : Kˣ) : K) • y : B') : D')) =
        ((q ^ (2 * s) : Kˣ) : K) • (y : D') := fun _ => rfl
    have hp : dilogPoly q (((q ^ (2 * s) : Kˣ) : K) • (x' : D')) (-s).toNat ≠ 0 :=
      dilogPoly_ne_zero (dilogFactor_smul_ne_zero hne s) _
    have h1 : d' * dilogPoly q (((q ^ (2 * s) : Kˣ) : K) • x') (-s).toNat = 1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, hd', hval', hcx, inv_mul_cancel₀ hp]
      rfl
    have h2 := congrArg (fun y : B => (y : D)) (congrArg θ h1)
    simp only [map_mul, map_one, Subalgebra.coe_mul, Subalgebra.coe_one] at h2
    rw [map_dilogPoly θ, hval, map_smul] at h2
    exact eq_inv_of_mul_eq_one_left h2

end MapDilogRatio

section Reflexivity

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R]

/-- **Exchanging the same diagonal twice.** Let `side'` be the diagonal exchange of `side` in the
square of the faces `f₁`, `f₂`, whose diagonal is a side at these two places only, and `side''`
the diagonal exchange of `side'` in the same square. Let `θ` and `θ'` be isomorphisms of the
square root fraction algebras, from that of `side'` onto that of `side` and from that of `side''`
onto that of `side'`, which take on the balanced monomials the values of Hiatt's coordinate
changes for these two exchanges. Then `θ` after `θ'` sends the monomial of `side''` with a
balanced exponent `k` to the monomial of `side` with the same exponent. -/
theorem coe_flip_flip_monomial (ω : Rˣ) (side side' side'' : F → Fin 3 → E) (f₁ : F)
    (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (hside' : side' = Surface.flipSide side f₁ k₁ f₂ k₂)
    (hside'' : side'' = Surface.flipSide side' f₁ k₁ f₂ k₂)
    (θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side)
    (θ' : balancedFraction ω side'' ≃ₐ[R] balancedFraction ω side')
    (hval : ∀ k ∈ Surface.balancedExponents side', ∀ x : balancedFraction ω side',
      (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
          toFractionField ω (Surface.edgeForm side') (monomial ω side' k) →
        (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          dilogRatio (ω ^ 4)
              (toFractionField ω (Surface.edgeForm side)
                (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
              ((k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
                k (side f₂ (k₂ + 2))) / 2) *
            toFractionField ω (Surface.edgeForm side)
              (monomial ω side (Function.update k (side f₁ k₁)
                (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))))
    (hval' : ∀ k ∈ Surface.balancedExponents side'', ∀ x : balancedFraction ω side'',
      (x : QuantumTorus.FractionField R ω (Surface.edgeForm side'')) =
          toFractionField ω (Surface.edgeForm side'') (monomial ω side'' k) →
        (θ' x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
          dilogRatio (ω ^ 4)
              (toFractionField ω (Surface.edgeForm side')
                (monomial ω side' (2 • Pi.single (side' f₁ k₁) 1)))
              ((k (side' f₁ (k₁ + 1)) - k (side' f₁ (k₁ + 2)) + k (side' f₂ (k₂ + 1)) -
                k (side' f₂ (k₂ + 2))) / 2) *
            toFractionField ω (Surface.edgeForm side')
              (monomial ω side' (Function.update k (side' f₁ k₁)
                (k (side' f₁ (k₁ + 2)) + k (side' f₂ (k₂ + 2)) - k (side' f₁ k₁)))))
    (k : E → ℤ) (hk : k ∈ Surface.balancedExponents side'') (x : balancedFraction ω side'')
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side'')) =
      toFractionField ω (Surface.edgeForm side'') (monomial ω side'' k)) :
    (θ (θ' x) : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side k) := by
  have h₁₂' : side' f₁ k₁ = side' f₂ k₂ := by
    rw [hside', Surface.flipSide_fst side f₁ k₁ f₂ k₂ hf, Surface.flipSide_snd side f₁ k₁ f₂ k₂ hf]
    exact h₁₂
  obtain ⟨ha, hb, hc, hd, hrest⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  have s0 : side' f₁ k₁ = side f₁ k₁ := by
    rw [hside']; exact Surface.flipSide_fst side f₁ k₁ f₂ k₂ hf
  have s1 : side' f₁ (k₁ + 1) = side f₁ (k₁ + 2) := by
    rw [hside']; exact Surface.flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
  have s2 : side' f₁ (k₁ + 2) = side f₂ (k₂ + 1) := by
    rw [hside']; exact Surface.flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
  have t1 : side' f₂ (k₂ + 1) = side f₂ (k₂ + 2) := by
    rw [hside']; exact Surface.flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf
  have t2 : side' f₂ (k₂ + 2) = side f₁ (k₁ + 1) := by
    rw [hside']; exact Surface.flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have hi' : ∀ f j, side' f j = side' f₁ k₁ → (f = f₁ ∧ j = k₁) ∨ (f = f₂ ∧ j = k₂) := by
    intro f j hfj
    rw [s0] at hfj
    by_cases e1 : f = f₁
    · subst e1
      rcases Surface.fin_three_cases k₁ j with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [s1] at hfj; exact absurd hfj hb
      · rw [s2] at hfj; exact absurd hfj hc
    · by_cases e2 : f = f₂
      · subst e2
        rcases Surface.fin_three_cases k₂ j with rfl | rfl | rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · rw [t1] at hfj; exact absurd hfj hd
        · rw [t2] at hfj; exact absurd hfj ha
      · rw [hside', Surface.flipSide_of_ne side f₁ k₁ f₂ k₂ e1 e2] at hfj
        exact absurd hfj (hrest f e1 e2 j)
  -- the exponents
  have hkA : Surface.flipExponent side' f₁ k₁ f₂ k₂ k ∈ Surface.balancedExponents side' :=
    (Surface.flipExponent_mem_balancedExponents_iff side' f₁ k₁ f₂ k₂ hf h₁₂' hi' k).2
      (by rw [← hside'']; exact hk)
  have hkB : Surface.flipExponent side f₁ k₁ f₂ k₂ (Surface.flipExponent side' f₁ k₁ f₂ k₂ k) ∈
      Surface.balancedExponents side :=
    (Surface.flipExponent_mem_balancedExponents_iff side f₁ k₁ f₂ k₂ hf h₁₂ hi _).2
      (by rw [← hside']; exact hkA)
  set kA := Surface.flipExponent side' f₁ k₁ f₂ k₂ k with hkAdef
  set kB := Surface.flipExponent side f₁ k₁ f₂ k₂ kA with hkBdef
  have kAe : ∀ e, e ≠ side f₁ k₁ → kA e = k e := fun e he =>
    Surface.flipExponent_apply_of_ne side' f₁ k₁ f₂ k₂ k (by rw [s0]; exact he)
  have kBe : ∀ e, e ≠ side f₁ k₁ → kB e = k e := fun e he =>
    (Surface.flipExponent_apply_of_ne side f₁ k₁ f₂ k₂ kA he).trans (kAe e he)
  have kAi : kA (side f₁ k₁) =
      k (side f₂ (k₂ + 1)) + k (side f₁ (k₁ + 1)) - k (side f₁ k₁) := by
    have h1 := Surface.flipExponent_apply_diag side' f₁ k₁ f₂ k₂ k
    rw [s0, s2, t2] at h1
    exact h1
  have kBi : kB (side f₁ k₁) = k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) -
      (k (side f₂ (k₂ + 1)) + k (side f₁ (k₁ + 1)) - k (side f₁ k₁)) := by
    rw [hkBdef, Surface.flipExponent_apply_diag, kAe _ hb, kAe _ hd, kAi]
  -- the half of the edge form against the diagonal
  have hform : Surface.edgeForm side kB (Pi.single (side f₁ k₁) 1) =
      k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
        k (side f₂ (k₂ + 2)) := by
    rw [Surface.edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi, kBe _ ha, kBe _ hb, kBe _ hc,
      kBe _ hd]
  obtain ⟨s, hs⟩ : ∃ s : ℤ, k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) +
      k (side f₂ (k₂ + 1)) - k (side f₂ (k₂ + 2)) = 2 * s := by
    have h1 := Surface.even_edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi hkB
    rw [hform] at h1
    obtain ⟨s, hs⟩ := h1
    exact ⟨s, by omega⟩
  -- the value of the first coordinate change
  have hsA : (k (side' f₁ (k₁ + 1)) - k (side' f₁ (k₁ + 2)) + k (side' f₂ (k₂ + 1)) -
      k (side' f₂ (k₂ + 2))) / 2 = -s := by
    rw [s1, s2, t1, t2]
    omega
  have hv1 : (θ' x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      dilogRatio (ω ^ 4)
          (toFractionField ω (Surface.edgeForm side')
            (monomial ω side' (2 • Pi.single (side' f₁ k₁) 1))) (-s) *
        toFractionField ω (Surface.edgeForm side') (monomial ω side' kA) := by
    rw [← hsA]
    exact hval' k hk x hx
  have hXmem : toFractionField ω (Surface.edgeForm side')
      (monomial ω side' (2 • Pi.single (side' f₁ k₁) 1)) ∈ balancedFraction ω side' :=
    toFractionField_mem_balancedFraction ω side'
      (monomial_mem_balanced ω side' (Surface.two_nsmul_mem_balancedExponents side' _))
  have hMmem : toFractionField ω (Surface.edgeForm side') (monomial ω side' kA) ∈
      balancedFraction ω side' :=
    toFractionField_mem_balancedFraction ω side' (monomial_mem_balanced ω side' hkA)
  have hNmem : toFractionField ω (Surface.edgeForm side') (monomial ω side' (-kA)) ∈
      balancedFraction ω side' :=
    toFractionField_mem_balancedFraction ω side'
      (monomial_mem_balanced ω side' (neg_mem hkA))
  have hd' : ((θ' x * ⟨_, hNmem⟩ : balancedFraction ω side') :
      QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      dilogRatio (ω ^ 4)
        (toFractionField ω (Surface.edgeForm side')
          (monomial ω side' (2 • Pi.single (side' f₁ k₁) 1))) (-s) := by
    rw [Subalgebra.coe_mul, hv1, mul_assoc]
    change _ * (_ * toFractionField ω (Surface.edgeForm side') (monomial ω side' (-kA))) = _
    rw [← inv_toFractionField_monomial,
      mul_inv_cancel₀ (toFractionField_monomial_ne_zero ω side' kA), mul_one]
  have hprod : θ' x = θ' x * ⟨_, hNmem⟩ * ⟨_, hMmem⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hd']
    exact hv1
  -- the second coordinate change on the two factors
  have hv0 : (2 • Pi.single (side f₁ k₁) 1 : E → ℤ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (side f₁ k₁)
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply] at h1
    exact absurd h1 (by decide)
  have hne' : ∀ a : ℤ, dilogFactor (ω ^ 4)
      (toFractionField ω (Surface.edgeForm side')
        (monomial ω side' (2 • Pi.single (side' f₁ k₁) 1))) a ≠ 0 := fun a =>
    one_add_smul_toFractionField_monomial_ne_zero ω side' _ (by rw [s0]; exact hv0)
  have hne : ∀ a : ℤ, dilogFactor (ω ^ 4)
      (toFractionField ω (Surface.edgeForm side)
        (monomial ω side (2 • Pi.single (side f₁ k₁) 1))) a ≠ 0 := fun a =>
    one_add_smul_toFractionField_monomial_ne_zero ω side _ hv0
  have h3 := coe_map_dilogRatio (θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side)
    (ω ^ 4) ⟨_, hXmem⟩ (θ' x * ⟨_, hNmem⟩) (-s) hne' hd'
  have h4 : ((θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side) ⟨_, hXmem⟩ :
      QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      (toFractionField ω (Surface.edgeForm side)
        (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))⁻¹ := by
    have h5 := hval (2 • Pi.single (side' f₁ k₁) 1)
      (Surface.two_nsmul_mem_balancedExponents side' _) ⟨_, hXmem⟩ rfl
    have e1 : ((2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₁ (k₁ + 1)) -
        (2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₁ (k₁ + 2)) +
        (2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₂ (k₂ + 1)) -
        (2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₂ (k₂ + 2))) / 2 = 0 := by
      rw [s0, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hc,
        Pi.single_eq_of_ne hd]
      rfl
    have e2 : Function.update (2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₁ k₁)
        ((2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₁ (k₁ + 2)) +
          (2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₂ (k₂ + 2)) -
          (2 • Pi.single (side' f₁ k₁) 1 : E → ℤ) (side f₁ k₁)) =
        -(2 • Pi.single (side f₁ k₁) 1) := by
      rw [s0]
      funext e
      by_cases he : e = side f₁ k₁
      · subst he
        rw [Function.update_self, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
          Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hd, Pi.neg_apply, Pi.smul_apply,
          Pi.single_eq_same]
        rfl
      · rw [Function.update_of_ne he, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_of_ne he,
          smul_zero, neg_zero]
    rw [e1, e2, dilogRatio_zero, one_mul] at h5
    rw [inv_toFractionField_monomial]
    exact h5
  have h6 : ((θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side) ⟨_, hMmem⟩ :
      QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      dilogRatio (ω ^ 4)
          (toFractionField ω (Surface.edgeForm side)
            (monomial ω side (2 • Pi.single (side f₁ k₁) 1))) s *
        toFractionField ω (Surface.edgeForm side) (monomial ω side kB) := by
    have h5 := hval kA hkA ⟨_, hMmem⟩ rfl
    have e1 : (kA (side f₁ (k₁ + 1)) - kA (side f₁ (k₁ + 2)) + kA (side f₂ (k₂ + 1)) -
        kA (side f₂ (k₂ + 2))) / 2 = s := by
      rw [kAe _ ha, kAe _ hb, kAe _ hc, kAe _ hd]
      omega
    rw [e1] at h5
    exact h5
  -- the final computation
  have hX0 : toFractionField ω (Surface.edgeForm side)
      (monomial ω side (2 • Pi.single (side f₁ k₁) 1)) ≠ 0 :=
    toFractionField_monomial_ne_zero ω side _
  have hz : (toFractionField ω (Surface.edgeForm side)
      (monomial ω side (2 • Pi.single (side f₁ k₁) 1))) ^ s =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (s • (2 • Pi.single (side f₁ k₁) 1))) := by
    rw [monomial_eq_e, monomial_eq_e]
    exact (FractionField.isTwisted_toFractionField_e (R := R) ω (Surface.edgeForm side)).zpow
      (Surface.edgeForm_self side) _ s
  have hsum : s • (2 • Pi.single (side f₁ k₁) 1 : E → ℤ) + kB = k := by
    funext e
    by_cases he : e = side f₁ k₁
    · subst he
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, kBi]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
      omega
    · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne he, smul_zero,
        smul_zero, zero_add, kBe _ he]
  have hexp : Surface.edgeForm side (s • (2 • Pi.single (side f₁ k₁) 1 : E → ℤ)) kB =
      -(4 * (s * s)) := by
    rw [map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul]
    have h1 := Surface.edgeForm_flipDirection_left side f₁ k₁ kB
    rw [Surface.coe_flipDirection, hform, hs] at h1
    rw [h1]
    ring
  have hθ : θ (θ' x) =
      (θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side) (θ' x * ⟨_, hNmem⟩) *
        (θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side) ⟨_, hMmem⟩ :=
    (congrArg θ hprod).trans (map_mul θ _ _)
  rw [hθ, Subalgebra.coe_mul, h3, h4, h6, ← mul_assoc,
    DilogTwist.ratio_inv_neg_mul_ratio hX0 hne s, hz, smul_mul_assoc,
    toFractionField_monomial_mul, smul_smul, hsum, hexp, ← Units.val_mul, ← zpow_natCast ω 4,
    ← zpow_mul, ← zpow_add]
  have h0 : ((4 : ℕ) : ℤ) * (s * s) + -(4 * (s * s)) = 0 := by
    push_cast
    ring
  rw [h0, zpow_zero, Units.val_one, one_smul]

end Reflexivity

section BonahonWong

/-- The weights of the five factors and of the outer monomial in the normal form of Bonahon and
Wong of the balanced monomials around a square with diagonal `e₁` and sides `e₂`, `e₃`, `e₄`,
`e₅`: the additive map sending `n : Fin 6 → ℤ` to `n 0` times the weight of `e₁ e₂ e₄`, plus
`n 1` times that of `e₂ e₃`, plus `n 2` times that of `e₄ e₅`, plus `n 3` times twice that of
`e₂`, plus `n 4` times twice that of `e₄`, plus `n 5` times the outer weight `B`. -/
def bwWeight {E : Type*} [DecidableEq E] (e₁ e₂ e₃ e₄ e₅ : E) (B : E → ℤ) :
    (Fin 6 → ℤ) →+ (E → ℤ) where
  toFun n := n 0 • (Pi.single e₁ 1 + Pi.single e₂ 1 + Pi.single e₄ 1) +
    n 1 • (Pi.single e₂ 1 + Pi.single e₃ 1) + n 2 • (Pi.single e₄ 1 + Pi.single e₅ 1) +
    n 3 • (2 • Pi.single e₂ 1) + n 4 • (2 • Pi.single e₄ 1) + n 5 • B
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    abel

/-- The value of a weight of the normal form of Bonahon and Wong at an edge. -/
theorem bwWeight_apply {E : Type*} [DecidableEq E] (e₁ e₂ e₃ e₄ e₅ : E) (B : E → ℤ)
    (n : Fin 6 → ℤ) (e : E) :
    bwWeight e₁ e₂ e₃ e₄ e₅ B n e =
      n 0 * ((if e = e₁ then 1 else 0) + (if e = e₂ then 1 else 0) + (if e = e₄ then 1 else 0)) +
      n 1 * ((if e = e₂ then 1 else 0) + (if e = e₃ then 1 else 0)) +
      n 2 * ((if e = e₄ then 1 else 0) + (if e = e₅ then 1 else 0)) +
      n 3 * (2 * (if e = e₂ then 1 else 0)) + n 4 * (2 * (if e = e₄ then 1 else 0)) +
      n 5 * B e := by
  simp [bwWeight, Pi.single_apply, mul_add, mul_ite]

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R]

/-- **The formula of Bonahon and Wong for Hiatt's coordinate change.** Let `side'` be the
diagonal exchange of `side` in the square of the faces `f₁ = (e₁, e₂, e₅)` and
`f₂ = (e₁, e₄, e₃)`, whose diagonal `e₁` is a side at these two places only and whose four sides
are distinct edges, and let `θ` be a homomorphism of the square root fraction algebras that takes
on the balanced monomials the values of Hiatt's coordinate change. Write `Z' e` and `Z e` for
the generators of the edge `e` for `side'` and `side`. Then `θ` sends a balanced element
`(Z' e₁ Z' e₂ Z' e₄) ^ n₁ (Z' e₂ Z' e₃) ^ n₂ (Z' e₄ Z' e₅) ^ n₃ (Z' e₂ ^ 2) ^ n₄ (Z' e₄ ^ 2) ^ n₅`
times a monomial in the other edges to
`(ω ^ 4 Z e₁ Z e₂ Z e₄ + (Z e₁)⁻¹ Z e₂ Z e₄) ^ n₁ (ω Z e₁ Z e₂ Z e₃) ^ n₂ (ω Z e₁ Z e₄ Z e₅) ^ n₃
(Z e₂ ^ 2 + ω ^ 4 Z e₁ ^ 2 Z e₂ ^ 2) ^ n₄ (Z e₄ ^ 2 + ω ^ 4 Z e₁ ^ 2 Z e₄ ^ 2) ^ n₅` times the
same monomial in the other edges. -/
theorem coe_flip_bonahonWong (ω : Rˣ) (side side' : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3)
    (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (hside' : side' = Surface.flipSide side f₁ k₁ f₂ k₂)
    (e₁ e₂ e₃ e₄ e₅ : E) (h₁ : side f₁ k₁ = e₁) (h₂ : side f₁ (k₁ + 1) = e₂)
    (h₅ : side f₁ (k₁ + 2) = e₅) (h₄ : side f₂ (k₂ + 1) = e₄) (h₃ : side f₂ (k₂ + 2) = e₃)
    (hne : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₂ ≠ e₅ ∧ e₃ ≠ e₄ ∧ e₃ ≠ e₅ ∧ e₄ ≠ e₅)
    (θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side)
    (hval : ∀ k ∈ Surface.balancedExponents side', ∀ x : balancedFraction ω side',
      (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
          toFractionField ω (Surface.edgeForm side') (monomial ω side' k) →
        (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          dilogRatio (ω ^ 4)
              (toFractionField ω (Surface.edgeForm side)
                (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
              ((k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
                k (side f₂ (k₂ + 2))) / 2) *
            toFractionField ω (Surface.edgeForm side)
              (monomial ω side (Function.update k (side f₁ k₁)
                (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))))
    (Z' : E → QuantumTorus.FractionField R ω (Surface.edgeForm side'))
    (hZ' : ∀ e, Z' e = toFractionField ω (Surface.edgeForm side')
      (monomial ω side' (Pi.single e 1)))
    (Z : E → QuantumTorus.FractionField R ω (Surface.edgeForm side))
    (hZ : ∀ e, Z e = toFractionField ω (Surface.edgeForm side) (monomial ω side (Pi.single e 1)))
    (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ)
    (hB : B e₁ = 0 ∧ B e₂ = 0 ∧ B e₃ = 0 ∧ B e₄ = 0 ∧ B e₅ = 0)
    (x : balancedFraction ω side')
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      (Z' e₁ * Z' e₂ * Z' e₄) ^ n₁ * (Z' e₂ * Z' e₃) ^ n₂ * (Z' e₄ * Z' e₅) ^ n₃ *
        (Z' e₂ ^ 2) ^ n₄ * (Z' e₄ ^ 2) ^ n₅ *
        toFractionField ω (Surface.edgeForm side') (monomial ω side' B)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      (((ω ^ 4 : Rˣ) : R) • (Z e₁ * Z e₂ * Z e₄) + (Z e₁)⁻¹ * Z e₂ * Z e₄) ^ n₁ *
        ((ω : R) • (Z e₁ * Z e₂ * Z e₃)) ^ n₂ * ((ω : R) • (Z e₁ * Z e₄ * Z e₅)) ^ n₃ *
        (Z e₂ ^ 2 + ((ω ^ 4 : Rˣ) : R) • (Z e₁ ^ 2 * Z e₂ ^ 2)) ^ n₄ *
        (Z e₄ ^ 2 + ((ω ^ 4 : Rˣ) : R) • (Z e₁ ^ 2 * Z e₄ ^ 2)) ^ n₅ *
        toFractionField ω (Surface.edgeForm side) (monomial ω side B) := by
  obtain ⟨h23, h24, h25, h34, h35, h45⟩ := hne
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := hB
  obtain ⟨ha, hb, hc, hd, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  rw [h₂, h₁] at ha
  rw [h₅, h₁] at hb
  rw [h₄, h₁] at hc
  rw [h₃, h₁] at hd
  -- the two basic twisted families
  obtain ⟨Ep, hEp⟩ : ∃ Ep : (E → ℤ) → QuantumTorus.FractionField R ω (Surface.edgeForm side'),
      ∀ k, Ep k = toFractionField ω (Surface.edgeForm side') (e ω (Surface.edgeForm side') k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Eo, hEo⟩ : ∃ Eo : (E → ℤ) → QuantumTorus.FractionField R ω (Surface.edgeForm side),
      ∀ k, Eo k = toFractionField ω (Surface.edgeForm side) (e ω (Surface.edgeForm side) k) :=
    ⟨_, fun _ => rfl⟩
  have tEp : IsTwisted ω (Surface.edgeForm side') Ep := by
    have h := FractionField.isTwisted_toFractionField_e (R := R) ω (Surface.edgeForm side')
    have h' : Ep = fun k => toFractionField ω (Surface.edgeForm side')
        (e ω (Surface.edgeForm side') k) := funext hEp
    rw [h']
    exact h
  have tEo : IsTwisted ω (Surface.edgeForm side) Eo := by
    have h := FractionField.isTwisted_toFractionField_e (R := R) ω (Surface.edgeForm side)
    have h' : Eo = fun k => toFractionField ω (Surface.edgeForm side)
        (e ω (Surface.edgeForm side) k) := funext hEo
    rw [h']
    exact h
  have hself : ∀ a, Surface.edgeForm side a a = 0 := Surface.edgeForm_self side
  have hself' : ∀ a, Surface.edgeForm side' a a = 0 := Surface.edgeForm_self side'
  have hZ'E : ∀ a, Z' a = Ep (Pi.single a 1) := fun a => by rw [hZ', monomial_eq_e, hEp]
  have hZE : ∀ a, Z a = Eo (Pi.single a 1) := fun a => by rw [hZ, monomial_eq_e, hEo]
  obtain ⟨μ, hμ⟩ : ∃ μ : (E → ℤ) →+ (E → ℤ), μ = Surface.flipExponent side f₁ k₁ f₂ k₂ :=
    ⟨_, rfl⟩
  have hiso : ∀ a b, Surface.edgeForm side (μ a) (μ b) = Surface.edgeForm side' a b := by
    intro a b
    rw [hside', hμ]
    exact (Surface.edgeForm_flipSide side f₁ k₁ f₂ k₂ hf h₁₂ hi a b).symm
  have tEμ : IsTwisted ω (Surface.edgeForm side') (fun k => Eo (μ k)) := tEo.comp_hom μ hiso
  have hμv : ∀ y : E → ℤ, μ y = y + (y e₅ + y e₃ - 2 * y e₁) • Pi.single e₁ 1 := by
    intro y
    rw [hμ, Surface.flipExponent_eq_add_smul, h₅, h₃, h₁]
  have hdiag : ∀ y : E → ℤ,
      Surface.edgeForm side y (Pi.single e₁ 1) = y e₂ - y e₅ + y e₄ - y e₃ := by
    intro y
    rw [← h₁, Surface.edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi, h₂, h₅, h₄, h₃]
  have hdiag' : ∀ y : E → ℤ,
      Surface.edgeForm side (Pi.single e₁ 1) y = -(y e₂ - y e₅ + y e₄ - y e₃) := by
    intro y
    rw [Surface.edgeForm_antisymm, hdiag]
  -- the images of the basis weights under the exponent map
  have hμ1 : μ (Pi.single e₁ 1) = -Pi.single e₁ 1 := by
    rw [hμv, Pi.single_eq_same, Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hd]
    module
  have hμ2 : μ (Pi.single e₂ 1) = Pi.single e₂ 1 := by
    rw [hμv]
    simp [ha.symm, h23.symm, h25.symm]
  have hμ4 : μ (Pi.single e₄ 1) = Pi.single e₄ 1 := by
    rw [hμv]
    simp [hc.symm, h34, h45.symm]
  have hμ3 : μ (Pi.single e₃ 1) = Pi.single e₃ 1 + Pi.single e₁ 1 := by
    rw [hμv]
    simp [hd.symm, h35.symm]
  have hμ5 : μ (Pi.single e₅ 1) = Pi.single e₅ 1 + Pi.single e₁ 1 := by
    rw [hμv]
    simp [hb.symm, h35]
  have hμB : μ B = B := by
    rw [hμv]
    simp [hB1, hB3, hB5]
  -- the square of the generator of the diagonal
  obtain ⟨X, hX⟩ : ∃ X : QuantumTorus.FractionField R ω (Surface.edgeForm side),
      X = Eo (2 • Pi.single e₁ 1) := ⟨_, rfl⟩
  have hXZ : X = Z e₁ * Z e₁ := by
    rw [hX, hZE, tEo.mul, hself, zpow_zero, Units.val_one, one_smul, two_nsmul]
  have hXne : ∀ a : ℤ, dilogFactor (ω ^ 4) X a ≠ 0 := by
    intro a
    have h2 : (2 • Pi.single e₁ 1 : E → ℤ) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 e₁
      simp at h1
    have h := one_add_smul_toFractionField_monomial_ne_zero (R := R) ω side
      (((ω ^ 4) ^ (2 * a + 1) : Rˣ) : R) h2
    rw [monomial_eq_e, ← hEo, ← hX] at h
    exact h
  have hZ1ne : Z e₁ ≠ 0 := by
    rw [hZE]
    exact tEo.ne_zero _
  -- the lattice of the normal form
  obtain ⟨P, hP⟩ : ∃ P : (Fin 6 → ℤ) →+ (E → ℤ), P = bwWeight e₁ e₂ e₃ e₄ e₅ B := ⟨_, rfl⟩
  obtain ⟨ωL, hωL⟩ : ∃ ωL : (Fin 6 → ℤ) →+ (Fin 6 → ℤ) →+ ℤ,
      ∀ a b, Surface.edgeForm side' (P a) (P b) = ωL a b :=
    ⟨((Surface.edgeForm side').compl₂ P).comp P, fun _ _ => rfl⟩
  have hωLself : ∀ a, ωL a a = 0 := fun a => by rw [← hωL, hself']
  obtain ⟨s, hs⟩ : ∃ s : (Fin 6 → ℤ) →+ ℤ, ∀ n, s n = n 0 + n 3 + n 4 :=
    ⟨{ toFun := fun n => n 0 + n 3 + n 4
       map_zero' := by simp
       map_add' := fun x y => by simp only [Pi.add_apply]; ring }, fun _ => rfl⟩
  have hPs : ∀ n, P n e₂ - P n e₅ + P n e₄ - P n e₃ = 2 * s n := by
    intro n
    rw [hP, bwWeight_apply, bwWeight_apply, bwWeight_apply, bwWeight_apply, hs]
    simp [h23, h24, h25, h34, h35, h45, ha, hb, hc, hd, h23.symm, h24.symm, h25.symm, h34.symm,
      h35.symm, h45.symm, hB2, hB3, hB4, hB5]
    ring
  have tEpL : IsTwisted ω ωL (fun n => Ep (P n)) := tEp.comp_hom P hωL
  have tEoL : IsTwisted ω ωL (fun n => Eo (μ (P n))) := tEμ.comp_hom P hωL
  have hcomm : ∀ n, Eo (μ (P n)) * X =
      ((((ω ^ 4) ^ (2 * s n) : Rˣ) : R) • X) * Eo (μ (P n)) := by
    intro n
    have h1 : Surface.edgeForm side (μ (P n)) (Pi.single e₁ 1) = 2 * s n := by
      rw [hdiag, hμv]
      simp [ha, hb, hc, hd]
      exact hPs n
    rw [hX, tEo.mul_comm', smul_mul_assoc]
    congr 2
    rw [← zpow_natCast ω 4, ← zpow_mul]
    congr 1
    rw [two_nsmul, map_add, Surface.edgeForm_antisymm side (Pi.single e₁ 1 + Pi.single e₁ 1),
      map_add, h1]
    push_cast
    ring
  have tEtL : IsTwisted ω ωL (fun n => dilogRatio (ω ^ 4) X (s n) * Eo (μ (P n))) :=
    tEoL.dilogRatio_mul s hXne hcomm
  -- the basis of the lattice
  have hP0 : P (Pi.single 0 1) = Pi.single e₁ 1 + Pi.single e₂ 1 + Pi.single e₄ 1 := by
    rw [hP]; simp [bwWeight]
  have hP1 : P (Pi.single 1 1) = Pi.single e₂ 1 + Pi.single e₃ 1 := by
    rw [hP]; simp [bwWeight]
  have hP2 : P (Pi.single 2 1) = Pi.single e₄ 1 + Pi.single e₅ 1 := by
    rw [hP]; simp [bwWeight]
  have hP3 : P (Pi.single 3 1) = 2 • Pi.single e₂ 1 := by
    rw [hP]; simp [bwWeight]
  have hP4 : P (Pi.single 4 1) = 2 • Pi.single e₄ 1 := by
    rw [hP]; simp [bwWeight]
  have hP5 : P (Pi.single 5 1) = B := by
    rw [hP]; simp [bwWeight]
  have hs0 : s (Pi.single 0 1) = 1 := by rw [hs]; simp
  have hs1 : s (Pi.single 1 1) = 0 := by rw [hs]; simp
  have hs2 : s (Pi.single 2 1) = 0 := by rw [hs]; simp
  have hs3 : s (Pi.single 3 1) = 1 := by rw [hs]; simp
  have hs4 : s (Pi.single 4 1) = 1 := by rw [hs]; simp
  have hs5 : s (Pi.single 5 1) = 0 := by rw [hs]; simp
  -- the first factor
  have F0 : ∃ c : Rˣ, Z' e₁ * Z' e₂ * Z' e₄ = (c : R) • Ep (P (Pi.single 0 1)) ∧
      ((ω ^ 4 : Rˣ) : R) • (Z e₁ * Z e₂ * Z e₄) + (Z e₁)⁻¹ * Z e₂ * Z e₄ =
        (c : R) • (dilogRatio (ω ^ 4) X (s (Pi.single 0 1)) * Eo (μ (P (Pi.single 0 1)))) := by
    obtain ⟨c, hc, hc'⟩ := tEp.exists_list_prod_eq tEμ
      [Pi.single e₁ 1, Pi.single e₂ 1, Pi.single e₄ 1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero] at hc hc'
    refine ⟨c, ?_, ?_⟩
    · rw [hP0, hZ'E, hZ'E, hZ'E, mul_assoc, hc, add_assoc]
    · have h1 : (c : R) • (dilogRatio (ω ^ 4) X (s (Pi.single 0 1)) *
          Eo (μ (P (Pi.single 0 1)))) =
          (1 + ((ω ^ 4 : Rˣ) : R) • X) * ((Z e₁)⁻¹ * (Z e₂ * Z e₄)) := by
        rw [hP0, hs0, dilogRatio_one, add_assoc (Pi.single e₁ 1), ← mul_smul_comm, ← hc', hμ1,
          hμ2, hμ4, tEo.map_neg hself, ← hZE, ← hZE, ← hZE]
      rw [h1, hXZ, add_mul, one_mul, smul_mul_assoc, mul_assoc (Z e₁) (Z e₁),
        mul_inv_cancel_left₀ hZ1ne, add_comm, mul_assoc, mul_assoc]
  -- the factors of two generators
  have F1 : ∀ u v : E, Surface.edgeForm side (Pi.single u 1) (Pi.single e₁ 1) = 1 →
      Surface.edgeForm side (Pi.single v 1) (Pi.single e₁ 1) = -1 →
      μ (Pi.single u 1) = Pi.single u 1 → μ (Pi.single v 1) = Pi.single v 1 + Pi.single e₁ 1 →
      ∃ c : Rˣ, Z' u * Z' v = (c : R) • Ep (Pi.single u 1 + Pi.single v 1) ∧
        (ω : R) • (Z e₁ * Z u * Z v) = (c : R) • Eo (μ (Pi.single u 1 + Pi.single v 1)) := by
    intro u v hu hv hμu hμv'
    obtain ⟨c, hc, hc'⟩ := tEp.exists_list_prod_eq tEμ [Pi.single u 1, Pi.single v 1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero] at hc hc'
    refine ⟨c, ?_, ?_⟩
    · rw [hZ'E, hZ'E, hc]
    · have hu' : Surface.edgeForm side (Pi.single e₁ 1) (Pi.single u 1) = -1 := by
        rw [Surface.edgeForm_antisymm, hu]
      have hv'' : Surface.edgeForm side (Pi.single e₁ 1) (Pi.single v 1) = 1 := by
        rw [Surface.edgeForm_antisymm, hv, neg_neg]
      have hvec : (Pi.single u 1 + (Pi.single v 1 + Pi.single e₁ 1) : E → ℤ) =
          Pi.single e₁ 1 + Pi.single u 1 + Pi.single v 1 := by abel
      rw [← hc', hμu, hμv', hZE, hZE, hZE, tEo.mul, smul_mul_assoc, tEo.mul, tEo.mul, smul_smul,
        smul_smul, hvec]
      congr 1
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [← zpow_one_add, ← zpow_add]
      congr 1
      rw [map_add, map_add, AddMonoidHom.add_apply, hu', hv'', hu]
      ring
  -- the factors that are squares of generators
  have F3 : ∀ u : E, μ (Pi.single u 1) = Pi.single u 1 →
      Z' u ^ 2 = Ep (2 • Pi.single u 1) ∧
        Z u ^ 2 + ((ω ^ 4 : Rˣ) : R) • (Z e₁ ^ 2 * Z u ^ 2) =
          dilogRatio (ω ^ 4) X 1 * Eo (μ (2 • Pi.single u 1)) := by
    intro u hμu
    refine ⟨?_, ?_⟩
    · rw [hZ'E, pow_two, tEp.mul, hself', zpow_zero, Units.val_one, one_smul, two_nsmul]
    · have h2 : Eo (2 • Pi.single u 1) = Z u ^ 2 := by
        rw [hZE, pow_two, tEo.mul, hself, zpow_zero, Units.val_one, one_smul, two_nsmul]
      rw [dilogRatio_one, map_nsmul, hμu, h2, hXZ, add_mul, one_mul, smul_mul_assoc, pow_two,
        pow_two]
  have hd2 : Surface.edgeForm side (Pi.single e₂ 1) (Pi.single e₁ 1) = 1 := by
    rw [hdiag]
    simp [h25, h24, h23]
  have hd3 : Surface.edgeForm side (Pi.single e₃ 1) (Pi.single e₁ 1) = -1 := by
    rw [hdiag]
    simp [h23.symm, h35.symm, h34.symm]
  have hd4 : Surface.edgeForm side (Pi.single e₄ 1) (Pi.single e₁ 1) = 1 := by
    rw [hdiag]
    simp [h24.symm, h45, h34]
  have hd5 : Surface.edgeForm side (Pi.single e₅ 1) (Pi.single e₁ 1) = -1 := by
    rw [hdiag]
    simp [h25.symm, h45.symm, h35.symm]
  obtain ⟨c₀, hc₀, hc₀'⟩ := F0
  obtain ⟨c₁, hc₁, hc₁'⟩ := F1 e₂ e₃ hd2 hd3 hμ2 hμ3
  obtain ⟨c₂, hc₂, hc₂'⟩ := F1 e₄ e₅ hd4 hd5 hμ4 hμ5
  obtain ⟨hq₂, hq₂'⟩ := F3 e₂ hμ2
  obtain ⟨hq₄, hq₄'⟩ := F3 e₄ hμ4
  -- the word
  obtain ⟨C, hC, hC'⟩ := tEpL.exists_prod_zpow_eq tEtL hωLself
    [(c₀, Pi.single 0 1, n₁), (c₁, Pi.single 1 1, n₂), (c₂, Pi.single 2 1, n₃),
      (1, Pi.single 3 1, n₄), (1, Pi.single 4 1, n₅), (1, Pi.single 5 1, 1)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero, Units.val_one, one_smul, zpow_one] at hC hC'
  obtain ⟨N, hN⟩ : ∃ N : Fin 6 → ℤ, N = n₁ • Pi.single 0 1 + (n₂ • Pi.single 1 1 +
      (n₃ • Pi.single 2 1 + (n₄ • Pi.single 3 1 + (n₅ • Pi.single 4 1 + Pi.single 5 1)))) :=
    ⟨_, rfl⟩
  rw [← hN] at hC hC'
  -- the element `x` is a unit multiple of a monomial
  have hxN : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      (C : R) • Ep (P N) := by
    rw [hx, hc₀, hc₁, hc₂, hq₂, hq₄, ← hP1, ← hP2, ← hP3, ← hP4, monomial_eq_e, ← hEp,
      ← hC, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [hP5]
  -- the right-hand side is the same unit multiple of the twisted member
  rw [hs1, hs2, hs3, hs4, hs5, dilogRatio_zero, hP1, hP2, hP3, hP4, hP5, hμB, ← hc₀', ← hq₂',
    ← hq₄'] at hC'
  simp only [one_mul] at hC'
  rw [← hc₁', ← hc₂', hEo B, ← monomial_eq_e] at hC'
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, hC']
  -- the value of `θ` on the monomial
  have hx₀ : ((((C⁻¹ : Rˣ) : R) • x : balancedFraction ω side') :
      QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') (monomial ω side' (P N)) := by
    rw [Subalgebra.coe_smul, hxN, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul, hEp, monomial_eq_e]
  have hK : P N ∈ Surface.balancedExponents side' := by
    have hmem := (((C⁻¹ : Rˣ) : R) • x : balancedFraction ω side').2
    rw [hx₀] at hmem
    exact (monomial_mem_balanced_iff ω side').1
      ((toFractionField_mem_balancedFraction_iff ω side').1 hmem)
  have hv := hval (P N) hK _ hx₀
  rw [map_smul, Subalgebra.coe_smul, ← Surface.flipExponent_apply, ← hμ, h₁, h₂, h₅, h₄, h₃,
    monomial_eq_e, monomial_eq_e, ← hEo, ← hEo, ← hX, hPs N,
    Int.mul_ediv_cancel_left _ two_ne_zero] at hv
  rw [← hv, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end BonahonWong

section Locality

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R]

/-- An element that commutes with two elements of a division ring over `K` commutes with the
dilogarithm ratios in any of them. -/
theorem _root_.Commute.dilogRatio {K : Type*} [CommRing K] {D : Type*} [DivisionRing D]
    [Algebra K D] {y x : D} (h : Commute y x) (q : Kˣ) (s : ℤ) :
    Commute y (dilogRatio q x s) := by
  have hf : ∀ (z : D), Commute y z → ∀ a : ℤ, Commute y (dilogFactor q z a) := fun z hz a =>
    (Commute.one_right y).add_right (hz.smul_right _)
  have hp : ∀ (z : D), Commute y z → ∀ n : ℕ, Commute y (dilogPoly q z n) := by
    intro z hz n
    induction n with
    | zero => exact Commute.one_right y
    | succ n ih => exact ih.mul_right (hf z hz n)
  unfold Skein.dilogRatio
  split_ifs
  · exact hp x h _
  · exact (hp _ (h.smul_right _) _).inv_right₀

omit [DecidableEq F] [DecidableEq E] in
/-- The exponents of the monomials that commute with a given element of the skew field of
fractions are closed under adding integer multiples of one another. -/
theorem commute_toFractionField_monomial_add_zsmul (ω : Rˣ) (side : F → Fin 3 → E)
    {y : QuantumTorus.FractionField R ω (Surface.edgeForm side)} {k l : E → ℤ}
    (hk : Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side k)))
    (hl : Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side l))) (n : ℤ) :
    Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side (k + n • l))) := by
  have hadd : ∀ a b : E → ℤ,
      Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side a)) →
      Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side b)) →
      Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side (a + b))) := by
    intro a b ha hb
    have h := toFractionField_monomial_mul ω side a b
    have h2 : toFractionField ω (Surface.edgeForm side) (monomial ω side (a + b)) =
        (((ω ^ Surface.edgeForm side a b)⁻¹ : Rˣ) : R) •
          (toFractionField ω (Surface.edgeForm side) (monomial ω side a) *
            toFractionField ω (Surface.edgeForm side) (monomial ω side b)) := by
      rw [h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [h2]
    exact (ha.mul_right hb).smul_right _
  have hneg : ∀ a : E → ℤ,
      Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side a)) →
      Commute y (toFractionField ω (Surface.edgeForm side) (monomial ω side (-a))) := by
    intro a ha
    rw [← inv_toFractionField_monomial]
    exact ha.inv_right₀
  induction n using Int.induction_on with
  | zero => rwa [zero_smul, add_zero]
  | succ n ih =>
    have h := hadd _ _ ih hl
    rwa [add_assoc, ← add_one_zsmul] at h
  | pred n ih =>
    have h := hadd _ _ ih (hneg _ hl)
    rwa [add_assoc, ← sub_one_zsmul] at h

omit [DecidableEq F] in
/-- **Locality of Hiatt's coordinate change for a diagonal exchange.** Let `θ` take on the
balanced monomials the values of Hiatt's coordinate change for the exchange of the diagonal
`i = side f₁ k₁`, which is a side at two places only, and let `L` be a set of edges which either
contains the diagonal, or contains neither the diagonal nor a side of the square. If an element
`x` of the square root fraction algebra of the new labelling commutes with the squares of the
generators of all edges of `L`, then `θ x` commutes with the squares of the generators of all
edges of `L` for the old labelling. -/
theorem commute_flip_sq_gen (ω : Rˣ) (side side' : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3)
    (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side)
    (hval : ∀ k ∈ Surface.balancedExponents side', ∀ x : balancedFraction ω side',
      (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
          toFractionField ω (Surface.edgeForm side') (monomial ω side' k) →
        (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          dilogRatio (ω ^ 4)
              (toFractionField ω (Surface.edgeForm side)
                (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
              ((k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
                k (side f₂ (k₂ + 2))) / 2) *
            toFractionField ω (Surface.edgeForm side)
              (monomial ω side (Function.update k (side f₁ k₁)
                (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))))
    (L : Set E)
    (hL : side f₁ k₁ ∈ L ∨ ∀ e ∈ L, e ≠ side f₁ k₁ ∧ e ≠ side f₁ (k₁ + 1) ∧
      e ≠ side f₁ (k₁ + 2) ∧ e ≠ side f₂ (k₂ + 1) ∧ e ≠ side f₂ (k₂ + 2))
    (x : balancedFraction ω side')
    (hx : ∀ e ∈ L, Commute (x : QuantumTorus.FractionField R ω (Surface.edgeForm side'))
      (toFractionField ω (Surface.edgeForm side') (monomial ω side' (2 • Pi.single e 1))))
    (e : E) (he : e ∈ L) :
    Commute (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side))
      (toFractionField ω (Surface.edgeForm side) (monomial ω side (2 • Pi.single e 1))) := by
  obtain ⟨ha, hb, hc, hd, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  -- the image of the square of a generator commutes with the image of `x`
  have key : ∀ e ∈ L, Commute (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side))
      (dilogRatio (ω ^ 4)
          (toFractionField ω (Surface.edgeForm side)
            (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
          (((2 • Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 1)) -
            (2 • Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 2)) +
            (2 • Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 1)) -
            (2 • Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 2))) / 2) *
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Function.update (2 • Pi.single e 1 : E → ℤ) (side f₁ k₁)
            ((2 • Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 2)) +
              (2 • Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 2)) -
              (2 • Pi.single e 1 : E → ℤ) (side f₁ k₁))))) := by
    intro e he
    have hk : (2 • Pi.single e 1 : E → ℤ) ∈ Surface.balancedExponents side' :=
      Surface.two_nsmul_mem_balancedExponents _ _
    have hmem := toFractionField_mem_balancedFraction ω side'
      (monomial_mem_balanced (R := R) ω side' hk)
    have h1 : Commute x ⟨_, hmem⟩ := Subtype.ext (hx e he)
    have h2 : Commute (θ x) (θ ⟨_, hmem⟩) := h1.map θ
    have h3 : Commute (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side))
        (θ ⟨_, hmem⟩ : balancedFraction ω side) := congrArg Subtype.val h2
    rwa [hval _ hk ⟨_, hmem⟩ rfl] at h3
  have hs : ∀ (a b : E), a ≠ b → (2 • Pi.single a 1 : E → ℤ) b = 0 := by
    intro a b hab
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hab), smul_zero]
  rcases hL with hiL | hL
  · -- the diagonal belongs to `L`
    have hX : Commute (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side))
        (toFractionField ω (Surface.edgeForm side)
          (monomial ω side (2 • Pi.single (side f₁ k₁) 1))) := by
      have h := key _ hiL
      rw [hs _ _ (Ne.symm ha), hs _ _ (Ne.symm hb), hs _ _ (Ne.symm hc), hs _ _ (Ne.symm hd)]
        at h
      have h0 : ((0 : ℤ) - 0 + 0 - 0) / 2 = 0 := by norm_num
      have h1 : Function.update (2 • Pi.single (side f₁ k₁) 1 : E → ℤ) (side f₁ k₁)
          (0 + 0 - (2 • Pi.single (side f₁ k₁) 1 : E → ℤ) (side f₁ k₁)) =
          -(2 • Pi.single (side f₁ k₁) 1 : E → ℤ) := by
        funext j
        by_cases hj : j = side f₁ k₁
        · subst hj
          rw [Function.update_self, Pi.neg_apply]
          ring
        · rw [Function.update_of_ne hj, Pi.neg_apply, hs _ _ (Ne.symm hj), neg_zero]
      rw [h0, dilogRatio_zero, one_mul, h1, ← inv_toFractionField_monomial] at h
      have h' := h.inv_right₀
      rwa [inv_inv] at h'
    have hne : ∀ a : ℤ, dilogFactor (ω ^ 4) (toFractionField ω (Surface.edgeForm side)
        (monomial ω side (2 • Pi.single (side f₁ k₁) 1))) a ≠ 0 := by
      intro a
      refine one_add_smul_toFractionField_monomial_ne_zero ω side _ fun h0 => ?_
      have h1 := congrFun h0 (side f₁ k₁)
      rw [Pi.smul_apply, Pi.single_eq_same] at h1
      exact absurd h1 (by norm_num)
    have h := key e he
    have hD := hX.dilogRatio (ω ^ 4)
      (((2 • Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 1)) -
        (2 • Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 2)) +
        (2 • Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 1)) -
        (2 • Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 2))) / 2)
    have hM : Commute (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side))
        (toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Function.update (2 • Pi.single e 1 : E → ℤ) (side f₁ k₁)
            ((2 • Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 2)) +
              (2 • Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 2)) -
              (2 • Pi.single e 1 : E → ℤ) (side f₁ k₁))))) := by
      have h4 := h.eq
      rw [← mul_assoc, hD.eq, mul_assoc, mul_assoc] at h4
      exact mul_left_cancel₀ (dilogRatio_ne_zero hne _) h4
    have h5 := commute_toFractionField_monomial_add_zsmul ω side hM hX
      (-((Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 2)) + (Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 2)) -
        2 * (Pi.single e 1 : E → ℤ) (side f₁ k₁)))
    have h6 : Function.update (2 • Pi.single e 1 : E → ℤ) (side f₁ k₁)
          ((2 • Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 2)) +
            (2 • Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 2)) -
            (2 • Pi.single e 1 : E → ℤ) (side f₁ k₁)) +
        (-((Pi.single e 1 : E → ℤ) (side f₁ (k₁ + 2)) +
          (Pi.single e 1 : E → ℤ) (side f₂ (k₂ + 2)) -
          2 * (Pi.single e 1 : E → ℤ) (side f₁ k₁))) •
          (2 • Pi.single (side f₁ k₁) 1 : E → ℤ) = 2 • Pi.single e 1 := by
      funext j
      by_cases hj : j = side f₁ k₁
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Function.update_self]
        simp only [Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hj]
        rw [Pi.single_eq_of_ne hj, smul_zero, smul_zero, add_zero]
    rwa [h6] at h5
  · -- neither the diagonal nor a side of the square belongs to `L`
    obtain ⟨h0, h1, h2, h3, h4⟩ := hL e he
    have h := key e he
    rw [hs _ _ h1, hs _ _ h2, hs _ _ h3, hs _ _ h4, hs _ _ h0] at h
    have h5 : ((0 : ℤ) - 0 + 0 - 0) / 2 = 0 := by norm_num
    have h6 : Function.update (2 • Pi.single e 1 : E → ℤ) (side f₁ k₁) (0 + 0 - 0) =
        2 • Pi.single e 1 := by
      funext j
      by_cases hj : j = side f₁ k₁
      · subst hj
        rw [Function.update_self, hs _ _ h0]
        norm_num
      · rw [Function.update_of_ne hj]
    rwa [h5, dilogRatio_zero, one_mul, h6] at h

end Locality

section MonomialCommute

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] [IsDomain R]

/-- The images of two monomials in the skew field of fractions commute when the edge form of
their exponents vanishes. -/
theorem commute_toFractionField_monomial_of_edgeForm_eq_zero (ω : Rˣ) (side : F → Fin 3 → E)
    {k l : E → ℤ} (h : Surface.edgeForm side k l = 0) :
    Commute (toFractionField ω (Surface.edgeForm side) (monomial ω side k))
      (toFractionField ω (Surface.edgeForm side) (monomial ω side l)) := by
  have h' : Surface.edgeForm side l k = 0 := by
    rw [Surface.edgeForm_antisymm, h, neg_zero]
  change _ * _ = _ * _
  rw [toFractionField_monomial_mul, toFractionField_monomial_mul, h, h', add_comm]

/-- If the images of two monomials commute in the skew field of fractions, then `ω` to the power
twice the edge form of their exponents is `1`. -/
theorem zpow_two_mul_edgeForm_eq_one_of_commute (ω : Rˣ) (side : F → Fin 3 → E) {k l : E → ℤ}
    (h : Commute (toFractionField ω (Surface.edgeForm side) (monomial ω side k))
      (toFractionField ω (Surface.edgeForm side) (monomial ω side l))) :
    ω ^ (2 * Surface.edgeForm side k l) = 1 := by
  have h1 := h.eq
  rw [toFractionField_monomial_mul, toFractionField_monomial_mul, add_comm l k, ← map_smul,
    ← map_smul, monomial_eq_e] at h1
  have h2 := Units.ext (smul_e_injective (k + l) (toFractionField_injective h1))
  rw [Surface.edgeForm_antisymm side l k, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add] at h2
  rw [two_mul]
  exact h2

end MonomialCommute

end ChekhovFock

end Skein
