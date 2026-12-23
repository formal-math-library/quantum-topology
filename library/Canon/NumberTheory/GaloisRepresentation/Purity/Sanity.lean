import Canon.AlgebraicGeometry.EtaleCohomology.LAdic.Sanity
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Connected
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Frobenius
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.NotGenerated
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Point
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.PointsProjective
import Canon.Lemmas.ComplementaryLemmas.FrobeniusCharacter
import Canon.Lemmas.ComplementaryLemmas.GaloisRepresentation.ContinuousClosure
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.ContinuousRepresentation
import Canon.Lemmas.ComplementaryLemmas.WeilNumber
import Canon.Lemmas.FurtherNotions.EllipticCurve.Integral
import Canon.NumberTheory.GaloisRepresentation.Purity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

open Polynomial CategoryTheory AlgebraicGeometry Representation
open scoped TensorProduct

noncomputable section

namespace PuritySanity

open ComplementaryLemmas.FrobeniusCharacter

local notation "L" => AlgebraicClosure (ZMod 2)
local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) L

/-- The action of a character representation. -/
theorem ofRingCharacter_apply {R G : Type*} [CommRing R] [Monoid G] (χ : G →* Rˣ) (g : G) (x : R) :
    ofRingCharacter χ g x = (χ g : R) * x := by
  simp [ofRingCharacter]

/-- The cyclotomic character sends the arithmetic Frobenius of `𝔽₂` to `q = 2` in
any `ℤ₃`-algebra. Catches the geometric normalisation `χ⁻¹`.
Catalogue: nt-not-tate-twist. -/
@[simp] theorem cyclotomicCharacterGal_frobenius (R : Type*) [CommRing R] [Algebra ℤ_[3] R] :
    (cyclotomicCharacterGal 3 R (ZMod 2) L φ : R) = 2 := by
  simp [cyclotomicCharacterGal, cyclotomicCharacter_frobenius]
  exact map_ofNat (algebraMap ℤ_[3] R) 2

/-- the arithmetic Frobenius of `𝔽₂` acts on `ℚ₃(1)` by multiplication by `q = 2`.
Catches `ℚ_ℓ(-1)` in place of `ℚ_ℓ(1)` and a trivial action.
Catalogue: nt-not-tate-twist. -/
theorem tateModuleGm_frobenius_rat :
    tateModuleGm 3 ℚ_[3] (ZMod 2) L φ 1 = 2 := by
  simp [tateModuleGm, ofRingCharacter]

/-- Example: the arithmetic Frobenius of `𝔽₂` acts on `ℤ₃(1)` by `2`. Catches the same
errors integrally.
Catalogue: nt-not-tate-twist. -/
theorem tateModuleGm_frobenius_int :
    tateModuleGm 3 ℤ_[3] (ZMod 2) L φ 1 = 2 := by
  simp [tateModuleGm, ofRingCharacter]

/-- Sanity (characterisation): on `ℚ₃ ⊗ ℚ₃(-1)` the arithmetic Frobenius of `𝔽₂` acts by `q⁻¹`.
Catches the twist `V(-r)` in place of `V(r)`.
Catalogue: nt-not-tate-twist. -/
theorem tateTwist_neg_one_frobenius :
    tateTwist 3 (trivial ℚ_[3] (L ≃ₐ[ZMod 2] L) ℚ_[3]) (-1) φ (1 ⊗ₜ 1) = 1 ⊗ₜ (2 : ℚ_[3])⁻¹ := by
  simp [tateTwist, Representation.tprod_apply, ofRingCharacter]

/-- `V(0) = V ⊗ R` with the action of `V`. Catches an offset in the exponent.
Catalogue: nt-not-tate-twist. -/
theorem tateTwist_zero (ℓ : ℕ) [Fact ℓ.Prime] {R K Ks V : Type*} [CommRing R] [Algebra ℤ_[ℓ] R]
    [Field K] [Field Ks] [Algebra K Ks] [AddCommGroup V] [Module R V]
    (ρ : Representation R (Ks ≃ₐ[K] Ks) V) (g : Ks ≃ₐ[K] Ks) (v : V) :
    tateTwist ℓ ρ 0 g (v ⊗ₜ 1) = ρ g v ⊗ₜ 1 := by
  simp [tateTwist, Representation.tprod_apply, ofRingCharacter]

/-- The action on a twist, `w (v ⊗ c) = w v ⊗ q^{-r deg w} c`. -/
theorem weilTateTwist_tmul {W E V : Type*} [Group W] [Field E] [CharZero E] [AddCommGroup V]
    [Module E V] (deg : W →* Multiplicative ℤ) (q : ℕ) [NeZero q] (ρ : Representation E W V)
    (r : ℤ) (w : W) (v : V) (c : E) :
    weilTateTwist deg q ρ r w (v ⊗ₜ c) =
      ρ w v ⊗ₜ ((q : E) ^ (-r * Multiplicative.toAdd (deg w)) * c) := by
  simp [weilTateTwist, ofRingCharacter, zpow_mul]

/-- The action on a twist, `g (v ⊗ c) = g v ⊗ χ(g)^r c`. -/
theorem tateTwist_tmul (ℓ : ℕ) [Fact ℓ.Prime] {R K Ks V : Type*} [CommRing R] [Algebra ℤ_[ℓ] R]
    [Field K] [Field Ks] [Algebra K Ks] [AddCommGroup V] [Module R V]
    (ρ : Representation R (Ks ≃ₐ[K] Ks) V) (r : ℤ) (g : Ks ≃ₐ[K] Ks) (v : V) (c : R) :
    tateTwist ℓ ρ r g (v ⊗ₜ c) =
      ρ g v ⊗ₜ ((cyclotomicCharacterGal ℓ R K Ks g ^ r : Rˣ) * c) := by
  simp [tateTwist, ofRingCharacter]

/-- On `ℚ(-1)` for `W = ℤ`, `deg = id`, `q = 2`, the geometric Frobenius acts by
`q`, as on `ℚ_ℓ(-1)`. Catches the twist in the wrong direction.
Catalogue: nt-def-tate-twist-3. -/
theorem weilTateTwist_neg_one :
    weilTateTwist (MonoidHom.id (Multiplicative ℤ)) 2 (trivial ℚ (Multiplicative ℤ) ℚ) (-1)
      (Multiplicative.ofAdd 1) (1 ⊗ₜ 1) = 1 ⊗ₜ (2 : ℚ) := by
  simp [weilTateTwist_tmul]

/-- Sanity (agreement): on the Weil group of `𝔽₂`, the powers of the geometric Frobenius, the twist
`V(r)` is the Tate twist of the representation `V` of the Galois group by the cyclotomic character.
Catches the twist in the wrong direction.
Catalogue: nt-def-tate-twist-3. -/
theorem weilTateTwist_comp_zpowersHom {V : Type*} [AddCommGroup V] [Module ℚ_[3] V]
    (ρ : Representation ℚ_[3] (L ≃ₐ[ZMod 2] L) V) (r : ℤ) :
    weilTateTwist (MonoidHom.id (Multiplicative ℤ)) 2
        (ρ.comp (zpowersHom (L ≃ₐ[ZMod 2] L) φ⁻¹)) r =
      (tateTwist 3 ρ r).comp (zpowersHom (L ≃ₐ[ZMod 2] L) φ⁻¹) := by
  refine MonoidHom.ext fun n ↦ TensorProduct.ext' fun v c ↦ ?_
  simp only [weilTateTwist_tmul, MonoidHom.comp_apply, tateTwist_tmul, zpowersHom_apply, map_zpow,
    map_inv, MonoidHom.id_apply]
  congr 2
  simp [← zpow_mul, mul_comm]

/-- Sanity (characterisation): an operator `N` with `N ρ(w) = q^{deg w} ρ(w) N`, such as the
monodromy operator of a representation of the Weil–Deligne group, is a map `D → D(-1)` of
representations of the Weil group. Catches the twist in the wrong direction.
Catalogue: nt-def-tate-twist-3. -/
theorem monodromy_weilTateTwist {W E V : Type*} [Group W] [Field E] [CharZero E] [AddCommGroup V]
    [Module E V] (deg : W →* Multiplicative ℤ) (q : ℕ) [NeZero q] (ρ : Representation E W V)
    (N : Module.End E V)
    (hN : ∀ w, N ∘ₗ ρ w = ((q : E) ^ Multiplicative.toAdd (deg w)) • (ρ w ∘ₗ N)) (w : W) (v : V) :
    N (ρ w v) ⊗ₜ[E] (1 : E) = weilTateTwist deg q ρ (-1) w (N v ⊗ₜ 1) := by
  have h := LinearMap.congr_fun (hN w) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [weilTateTwist_tmul, h, neg_neg, one_mul, mul_one, TensorProduct.smul_tmul, smul_eq_mul,
    mul_one]

/-- Sanity (characterisation): inertia (`deg w = 0`) acts on `D(r)` as on `D`. Catches a twist that
ignores `deg`.
Catalogue: nt-def-tate-twist-3. -/
theorem weilTateTwist_inertia {W E V : Type*} [Group W] [Field E] [CharZero E] [AddCommGroup V]
    [Module E V] (deg : W →* Multiplicative ℤ) (q : ℕ) [NeZero q] (ρ : Representation E W V)
    (r : ℤ) (w : W) (hw : deg w = 1) (v : V) (c : E) :
    weilTateTwist deg q ρ r w (v ⊗ₜ c) = ρ w v ⊗ₜ c := by
  simp [weilTateTwist, Representation.tprod_apply, ofRingCharacter, hw]

/-- Sanity (agreement): the geometric Frobenius of `𝔽₂` acts on `ℚ₃(1)` by `q⁻¹`. Catches the
arithmetic Frobenius in place of `τ_K = φ_K⁻¹`.
Catalogue: nt-con-adic-representations-of-a-finite-field-via-the-frobenius. -/
theorem geometricFrobenius_tateModuleGm :
    geometricFrobenius (tateModuleGm 3 ℚ_[3] (ZMod 2) L) 1 = 2⁻¹ := by
  simp [geometricFrobenius, tateModuleGm, ofRingCharacter]

/-- The geometric Frobenius of `𝔽₂` acts on `ℚ₃(-1)` by `q`. Catches the
arithmetic Frobenius.
Catalogue: nt-con-adic-representations-of-a-finite-field-via-the-frobenius. -/
theorem geometricFrobenius_tateTwist_neg_one :
    geometricFrobenius (tateTwist 3 (trivial ℚ_[3] (L ≃ₐ[ZMod 2] L) ℚ_[3]) (-1)) (1 ⊗ₜ 1) =
      1 ⊗ₜ (2 : ℚ_[3]) := by
  simp [geometricFrobenius, tateTwist, Representation.tprod_apply, ofRingCharacter]

/-- The characteristic polynomial of a character representation. -/
theorem charpoly_ofRingCharacter {R G : Type*} [Field R] [Monoid G] (χ : G →* Rˣ) (g : G) :
    (ofRingCharacter χ g).charpoly = X - C (χ g : R) := by
  rw [← LinearMap.charpoly_toMatrix (ofRingCharacter χ g) (Module.Basis.singleton Unit R)]
  simp [Matrix.charpoly, Matrix.det_unique, LinearMap.toMatrix_apply, ofRingCharacter_apply]

/-- `det(1 - t u)` on a character representation is `1 - χ(g) t`. -/
theorem charpoly_reverse_ofRingCharacter {R G : Type*} [Field R] [Monoid G] (χ : G →* Rˣ) (g : G) :
    (ofRingCharacter χ g).charpoly.reverse = 1 - X * C (χ g : R) := by
  rw [← LinearMap.charpoly_toMatrix (ofRingCharacter χ g) (Module.Basis.singleton Unit R),
    Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.det_unique]
  simp [LinearMap.toMatrix_apply, ofRingCharacter_apply]

/-- `P_{ℚ₃(1)}(t) = 1 - t/2` over `𝔽₂`. Catches `det(t - τ)` in place of `det(1 -
tτ)`, and the arithmetic Frobenius.
Catalogue: nt-def-characteristic-polynomial-of-frobenius. -/
theorem geometricFrobeniusCharpoly_tateModuleGm :
    geometricFrobeniusCharpoly (tateModuleGm 3 ℚ_[3] (ZMod 2) L) = 1 - X * C 2⁻¹ := by
  rw [geometricFrobeniusCharpoly, geometricFrobenius, tateModuleGm,
    charpoly_reverse_ofRingCharacter]
  simp

/-- Degenerate example: `P_V(t) = 1 - t` for the trivial character on `ℚ₃`. Catches `det(t - τ)`
(which gives `t - 1`).
Catalogue: nt-def-characteristic-polynomial-of-frobenius. -/
theorem geometricFrobeniusCharpoly_trivial :
    geometricFrobeniusCharpoly (ofRingCharacter (1 : (L ≃ₐ[ZMod 2] L) →* ℚ_[3]ˣ)) = 1 - X := by
  rw [geometricFrobeniusCharpoly, geometricFrobenius, charpoly_reverse_ofRingCharacter]
  simp

/-- The eigenvalues of `τ` on a character representation. -/
theorem mem_aroots_ofRingCharacter {R G : Type*} [Field R] [Monoid G] (χ : G →* Rˣ) (g : G)
    (α : AlgebraicClosure R) :
    α ∈ (ofRingCharacter χ g).charpoly.aroots (AlgebraicClosure R) ↔
      α = algebraMap R _ (χ g) := by
  rw [charpoly_ofRingCharacter, aroots_X_sub_C, Multiset.mem_singleton]

/-- A character is pure of weight `w` if and only if its value at the geometric Frobenius is
a Weil number of weight `w`. -/
theorem isPureOfWeight_ofRingCharacter_iff {R : Type*} [Field R] [CharZero R]
    (χ : (L ≃ₐ[ZMod 2] L) →* Rˣ) (w : ℤ) :
    IsPureOfWeight (ofRingCharacter χ) w ↔
      ComplementaryLemmas.FontaineOuyang.IsWeilNumber 2 w (χ φ⁻¹ : R) := by
  simp only [IsPureOfWeight, geometricFrobenius, mem_aroots_ofRingCharacter, forall_eq, ZMod.card,
    ComplementaryLemmas.FontaineOuyang.isWeilNumber_algebraMap_iff]

/-- `ℚ₃(1)` over `𝔽₂` is pure of weight `-2`. Catches the weight sign
`q^{-w/2}` and the arithmetic Frobenius.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
theorem isPureOfWeight_tateModuleGm :
    IsPureOfWeight (tateModuleGm 3 ℚ_[3] (ZMod 2) L) (-2) := by
  rw [tateModuleGm, isPureOfWeight_ofRingCharacter_iff]
  simpa using ComplementaryLemmas.FontaineOuyang.isWeilNumber_zpow (K := ℚ_[3]) two_pos (-1)

/-- Sanity (non-instance): a character with the value `(3 + 4 i) / 5` at the geometric Frobenius of
`𝔽₂` is not pure of weight `0`, although all conjugates of this number have absolute value `1`: no
multiple by a power of `2` is an algebraic integer. Catches the condition on absolute values alone.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
theorem exists_not_isPureOfWeight :
    ∃ χ : (L ≃ₐ[ZMod 2] L) →* ℂˣ, (χ φ⁻¹ : ℂ) = (3 + 4 * Complex.I) / 5 ∧
      ¬ IsPureOfWeight (ofRingCharacter χ) 0 := by
  obtain ⟨χ, hχ⟩ := exists_apply_frobenius_eq
    (Units.mk0 _ ComplementaryLemmas.FontaineOuyang.threeFourFifths_ne_zero)⁻¹
  have h : (χ φ⁻¹ : ℂ) = ComplementaryLemmas.FontaineOuyang.threeFourFifths := by
    rw [map_inv, hχ, inv_inv, Units.val_mk0]
  refine ⟨χ, h, fun h0 ↦ ?_⟩
  rw [isPureOfWeight_ofRingCharacter_iff, h] at h0
  exact ComplementaryLemmas.FontaineOuyang.not_isWeilNumber_threeFourFifths 0 h0

/-- Sanity (characterisation): the trivial character on `ℚ₃` is effective of weight `0`.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
theorem isEffectiveOfWeight_trivial :
    IsEffectiveOfWeight (ofRingCharacter (1 : (L ≃ₐ[ZMod 2] L) →* ℚ_[3]ˣ)) 0 := by
  have h1 : ∀ α ∈
      (geometricFrobenius (ofRingCharacter (1 : (L ≃ₐ[ZMod 2] L) →* ℚ_[3]ˣ))).charpoly.aroots
      (AlgebraicClosure ℚ_[3]), α = algebraMap ℚ _ 1 := by
    intro α hα
    rw [geometricFrobenius, mem_aroots_ofRingCharacter] at hα
    simp [hα]
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · rw [h1 α hα, map_one]
    exact ComplementaryLemmas.FontaineOuyang.isWeilNumber_one _
  · rw [h1 α hα, map_one]
    exact isIntegral_one

/-- Sanity (non-instance): `ℚ₃(1)` is not effective of weight `-2` (its eigenvalue `1/2` is not
integral). Catches a dropped integrality clause.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
theorem not_isEffectiveOfWeight_tateModuleGm :
    ¬ IsEffectiveOfWeight (tateModuleGm 3 ℚ_[3] (ZMod 2) L) (-2) := by
  rintro ⟨-, h⟩
  have hmem : algebraMap ℚ (AlgebraicClosure ℚ_[3]) 2⁻¹ ∈
      (geometricFrobenius (tateModuleGm 3 ℚ_[3] (ZMod 2) L)).charpoly.aroots
        (AlgebraicClosure ℚ_[3]) := by
    rw [geometricFrobenius, tateModuleGm, mem_aroots_ofRingCharacter]
    simp
    exact (map_ofNat _ 2).symm
  have hint := h _ hmem
  rw [← IsScalarTower.coe_toAlgHom' ℤ ℚ (AlgebraicClosure ℚ_[3]),
    isIntegral_algHom_iff _ (algebraMap ℚ (AlgebraicClosure ℚ_[3])).injective,
    IsIntegrallyClosed.isIntegral_iff (K := ℚ)] at hint
  obtain ⟨y, hy⟩ := hint
  have h2 : ((2 * y : ℤ) : ℚ) = 1 := by
    rw [Int.cast_mul, algebraMap_int_eq, eq_intCast] at *
    rw [hy]; norm_num
  have : 2 * y = 1 := by exact_mod_cast h2
  omega

/-- The eigenvalues of an operator in an algebraic closure. -/
theorem mem_aroots_charpoly_iff {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    [FiniteDimensional R V] (u : Module.End R V) (α : AlgebraicClosure R) :
    α ∈ u.charpoly.aroots (AlgebraicClosure R) ↔
      Module.End.HasEigenvalue (LinearMap.baseChange (AlgebraicClosure R) u) α := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, mem_aroots',
    IsRoot.def, eval_map_algebraMap]
  exact and_iff_right (by
    rw [← LinearMap.charpoly_baseChange]
    exact (LinearMap.charpoly_monic _).ne_zero)

/-- The eigenvalues of a multiple `c u` of an operator are those of `u`, times `c`. -/
theorem mem_aroots_charpoly_smul {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    [FiniteDimensional R V] (u : Module.End R V) {c : R} (hc : c ≠ 0) (α : AlgebraicClosure R)
    (hα : α ∈ (c • u).charpoly.aroots (AlgebraicClosure R)) :
    ∃ β ∈ u.charpoly.aroots (AlgebraicClosure R), α = algebraMap R _ c * β := by
  have hc' : algebraMap R (AlgebraicClosure R) c ≠ 0 := by simpa using hc
  refine ⟨(algebraMap R _ c)⁻¹ * α, ?_, (mul_inv_cancel_left₀ hc' α).symm⟩
  rw [mem_aroots_charpoly_iff] at hα ⊢
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hv.2⟩
  have h := Module.End.mem_eigenspace_iff.1 hv.1
  rw [LinearMap.baseChange_smul, LinearMap.smul_apply,
    ← algebraMap_smul (AlgebraicClosure R) c] at h
  rw [mul_smul, ← h, inv_smul_smul₀ hc']

section Purity

variable {V : Type*} [AddCommGroup V] [Module ℚ_[3] V]
  {ρ : Representation ℚ_[3] (L ≃ₐ[ZMod 2] L) V}

/-- The geometric Frobenius of `𝔽₂` on `V(r)` is that on `V`, times `2⁻ʳ`. -/
theorem conj_geometricFrobenius_tateTwist (r : ℤ) :
    (TensorProduct.rid ℚ_[3] V).conj (geometricFrobenius (tateTwist 3 ρ r)) =
      ((2 : ℚ_[3]) ^ (-r)) • geometricFrobenius ρ := by
  ext v
  simp [geometricFrobenius, LinearEquiv.conj_apply, tateTwist_tmul]

variable [FiniteDimensional ℚ_[3] V] {w : ℤ}

/-- The eigenvalues of the geometric Frobenius of `𝔽₂` on `V(r)`. -/
theorem exists_eq_of_mem_aroots_tateTwist {r : ℤ} {α : AlgebraicClosure ℚ_[3]}
    (hα : α ∈ (geometricFrobenius (tateTwist 3 ρ r)).charpoly.aroots (AlgebraicClosure ℚ_[3])) :
    ∃ β ∈ (geometricFrobenius ρ).charpoly.aroots (AlgebraicClosure ℚ_[3]),
      α = ((2 : ℕ) : AlgebraicClosure ℚ_[3]) ^ (-r) * β := by
  rw [← LinearEquiv.charpoly_conj (TensorProduct.rid ℚ_[3] V),
    conj_geometricFrobenius_tateTwist] at hα
  obtain ⟨β, hβ, h⟩ := mem_aroots_charpoly_smul _ (zpow_ne_zero _ two_ne_zero) α hα
  refine ⟨β, hβ, ?_⟩
  rw [h, map_zpow₀]
  exact congrArg (fun c ↦ c ^ (-r) * β) (map_natCast (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])) 2)

/-- Sanity (property, Remark 1.18 of the source): if `V` is pure of weight `w`, then `V(r)` is pure
of weight `w - 2 r`.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
theorem isPureOfWeight_tateTwist (h : IsPureOfWeight ρ w) (r : ℤ) :
    IsPureOfWeight (tateTwist 3 ρ r) (w - 2 * r) := by
  intro α hα
  obtain ⟨β, hβ, rfl⟩ := exists_eq_of_mem_aroots_tateTwist hα
  have h1 := (h β hβ).zpow_mul Fintype.card_pos (-r)
  rw [ZMod.card] at h1 ⊢
  rwa [show w - 2 * r = w + 2 * -r by ring]

/-- Sanity (property, Remark 1.18 of the source): if `V` is pure of weight `w`, then `V(-i)` is
effective for all large `i`. This fails if the roots need not become algebraic integers after
multiplication by a power of `q`.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
theorem exists_isEffectiveOfWeight_tateTwist (h : IsPureOfWeight ρ w) :
    ∃ n : ℕ, ∀ i : ℕ, n ≤ i → IsEffectiveOfWeight (tateTwist 3 ρ (-i)) (w + 2 * i) := by
  classical
  have h1 : ∀ β ∈ (geometricFrobenius ρ).charpoly.aroots (AlgebraicClosure ℚ_[3]),
      ∃ n : ℕ, IsIntegral ℤ (((2 : ℕ) : AlgebraicClosure ℚ_[3]) ^ n * β) := fun β hβ ↦ by
    have := (h β hβ).exists_isIntegral
    rwa [ZMod.card] at this
  choose! n hn using h1
  refine ⟨((geometricFrobenius ρ).charpoly.aroots (AlgebraicClosure ℚ_[3])).toFinset.sup n,
    fun i hi ↦ ⟨?_, fun α hα ↦ ?_⟩⟩
  · simpa using isPureOfWeight_tateTwist h (-i)
  · obtain ⟨β, hβ, rfl⟩ := exists_eq_of_mem_aroots_tateTwist hα
    have hni : n β ≤ i := (Finset.le_sup (Multiset.mem_toFinset.2 hβ)).trans hi
    rw [neg_neg, zpow_natCast, ← Nat.sub_add_cancel hni, pow_add, mul_assoc]
    exact ((isIntegral_natCast (R := ℤ) (B := AlgebraicClosure ℚ_[3]) 2).pow _).mul (hn β hβ)

end Purity

/-- A one-dimensional representation has only the trivial subrepresentations: semisimple. -/
theorem isSemisimple_ofRingCharacter {R G : Type*} [Field R] [Monoid G] (χ : G →* Rˣ) :
    IsSemisimpleRepresentation (ofRingCharacter χ) := by
  refine ⟨fun S => ?_⟩
  rcases Ideal.eq_bot_or_top S.toSubmodule with h | h
  · exact ⟨⊤, by
      rw [show S = ⊥ from Subrepresentation.toSubmodule_injective h]; exact isCompl_bot_top⟩
  · exact ⟨⊥, by
      rw [show S = ⊤ from Subrepresentation.toSubmodule_injective h]; exact isCompl_top_bot⟩

/-- The carrier of `⊤`. -/
@[simp] theorem toSubmodule_top {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W]
    [Module A W] {ρ : Representation A G W} : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl

/-- The carrier of `⊥`. -/
@[simp] theorem toSubmodule_bot {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W]
    [Module A W] {ρ : Representation A G W} : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl

section Geometric

variable {R K Ks V : Type*} [Field R] [CharZero R] [Field K] [Fintype K] [Field Ks] [Algebra K Ks]
  [Algebra.IsAlgebraic K Ks] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
  {ρ : Representation R (Ks ≃ₐ[K] Ks) V}

/-- The whole subrepresentation is pure of the weight of `ρ`. -/
theorem isPureOfWeight_top {w : ℤ} (h : IsPureOfWeight ρ w) :
    ∀ S : Subrepresentation ρ, S = ⊤ → IsPureOfWeight S.toRepresentation w := by
  rintro S rfl α hα
  have e : geometricFrobenius (⊤ : Subrepresentation ρ).toRepresentation =
      (LinearEquiv.ofTop (⊤ : Submodule R V) rfl).symm.conj (geometricFrobenius ρ) := by
    ext x; rfl
  rw [e, LinearEquiv.charpoly_conj] at hα
  exact h α hα

/-- The zero subrepresentation is pure of every weight. -/
theorem isPureOfWeight_bot (w : ℤ) :
    ∀ S : Subrepresentation ρ, S = ⊥ → IsPureOfWeight S.toRepresentation w := by
  rintro S rfl α hα
  have h0 : (geometricFrobenius (⊥ : Subrepresentation ρ).toRepresentation).charpoly = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree]; exact finrank_bot R V)
  rw [h0] at hα
  simp at hα

/-- A semisimple representation pure of weight `w` is geometric
(`V = V_w`, the other summands zero). Catches `V_w` required effective instead of pure, and
summands indexed so that `V_w` need not have weight `w`.
Catalogue: nt-def-geometric-adic-representation-of-a-finite-field-s-galois-gro. -/
theorem isGeometric_of_isPureOfWeight (hs : IsSemisimpleRepresentation ρ) {w : ℤ}
    (h : IsPureOfWeight ρ w) : IsGeometric ρ := by
  refine ⟨hs, fun v => if v = w then ⊤ else ⊥, ?_, fun v => ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le w (by simp))⟩
    by_cases hi : i = w
    · subst hi
      refine disjoint_bot_right.mono_right ?_
      refine iSup₂_le fun j hj => ?_
      simp [hj]
    · simp [hi]
  · by_cases hv : v = w
    · subst hv; exact isPureOfWeight_top h _ (if_pos rfl)
    · exact isPureOfWeight_bot v _ (if_neg hv)

end Geometric

/-- Sanity (characterisation): `ℚ₃(1)` over `𝔽₂` is geometric, though not effective. Catches `V_w`
required effective instead of pure.
Catalogue: nt-def-geometric-adic-representation-of-a-finite-field-s-galois-gro. -/
theorem isGeometric_tateModuleGm : IsGeometric (tateModuleGm 3 ℚ_[3] (ZMod 2) L) :=
  isGeometric_of_isPureOfWeight (isSemisimple_ofRingCharacter _) isPureOfWeight_tateModuleGm

/-- The trivial character on `ℚ₃` is geometric of weight `0`.
Catalogue: nt-def-geometric-adic-representation-of-a-finite-field-s-galois-gro. -/
theorem isGeometric_trivial : IsGeometric (ofRingCharacter (1 : (L ≃ₐ[ZMod 2] L) →* ℚ_[3]ˣ)) :=
  isGeometric_of_isPureOfWeight (isSemisimple_ofRingCharacter _) isEffectiveOfWeight_trivial.1

/-- Sanity (characterisation): an object of `Rep_{ℚ_ℓ,geo}(G_K)` has a geometric underlying
representation. Catches the full category `Rep_{ℚ_ℓ}(G_K)` in place of the subcategory.
Catalogue: nt-def-geometric-adic-representation-of-a-finite-field-s-galois-gro. -/
theorem geometricLAdicRep_isGeometric (V : GeometricLAdicRep 3 (ZMod 2) L) :
    IsGeometric V.obj.obj.ρ :=
  V.property

section Etale

open ComplementaryLemmas.EtaleAction Limits

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}} {f : X ⟶ Spec (.of K)} [IsProper f] [Smooth f]
  {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ}

/-- `Hᵐ(X_{K̄}, ℚ_ℓ) = 0` if the groups with finite coefficients vanish. -/
theorem finrank_eq_zero (c : EllAdicEtaleCohomology f ℓ m)
    (h : ∀ F, IsZero (((Scheme.geometricBaseChange f).etaleCohomology m).obj F)) :
    Module.finrank ℚ_[ℓ] c.rep.obj = 0 := by
  have : Subsingleton ((Scheme.geometricBaseChange f).etaleCohomologyEllAdic ℓ m) :=
    Scheme.subsingleton_limit_of_subsingleton _ fun _ ↦ AddCommGrpCat.subsingleton_of_isZero (h _)
  have : Subsingleton ((Scheme.geometricBaseChange f).etaleCohomologyEllAdicRat ℓ m) :=
    Scheme.subsingleton_tensor _
  have : Subsingleton c.rep.obj := c.equiv.toLinearEquiv.injective.subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- `Hᵐ(X_{K̄}, ℚ_ℓ) = 0` for `X = ∅`. Catches a representation that does not
come from `X`.
Catalogue: nt-con-adic-tale-cohomology. -/
theorem finrank_ellAdicEtaleCohomology_of_isEmpty [IsEmpty X] (c : EllAdicEtaleCohomology f ℓ m) :
    Module.finrank ℚ_[ℓ] c.rep.obj = 0 := by
  have : IsEmpty (Scheme.geometricBaseChange f) :=
    Scheme.isEmpty_pullback f _ (by rw [Set.range_eq_empty]; exact Set.empty_disjoint _)
  exact finrank_eq_zero c fun F ↦ Functor.map_isZero _ (Scheme.isZero_sheaf_of_isEmpty F)

/-- `Hᵐ(X_{K̄}, ℚ_ℓ) = 0` for a point `X = Spec K` and `m > 0`. Catches another
degree.
Catalogue: nt-con-adic-tale-cohomology. -/
theorem finrank_ellAdicEtaleCohomology_point
    (c : EllAdicEtaleCohomology (𝟙 (Spec (.of K))) ℓ (m + 1)) :
    Module.finrank ℚ_[ℓ] c.rep.obj = 0 :=
  finrank_eq_zero c (isZero_etaleCohomology (asIso (pullback.snd (𝟙 (Spec (.of K))) _)).symm m)

/-- isomorphic varieties over `K` have isomorphic representations on their
cohomology. In particular `X` determines `Hᵐ(X_{K̄}, ℚ_ℓ)`.
Catalogue: nt-con-adic-tale-cohomology. -/
theorem ellAdicEtaleCohomology_of_iso {g : Y ⟶ Spec (.of K)} [IsProper g] [Smooth g] (e : X ≅ Y)
    (h : e.hom ≫ g = f) (c : EllAdicEtaleCohomology f ℓ m) (c' : EllAdicEtaleCohomology g ℓ m) :
    Nonempty (Representation.Equiv c.rep.obj.ρ c'.rep.obj.ρ) :=
  ⟨c.equiv.trans ((galoisRepCongr ℓ m e.hom h).symm.trans c'.equiv.symm)⟩

/-- Sanity (characterisation): every `Hᵐ(X_{K̄}, ℚ_ℓ)` of a smooth projective variety `X` lies in
`Rep_{ℚ_ℓ,GEO}(G_K)`. Catches a closure that omits the generators.
Catalogue: nt-con-smallest-tannakian-subcategory-generated-by-tale-cohomology. -/
theorem isEtaleGenerated_cohomology [f.IsProjectiveVariety] (c : EllAdicEtaleCohomology f ℓ m) :
    IsEtaleGenerated K ℓ c.rep :=
  fun _ _ h ↦ h f m c

variable (K ℓ) in
/-- Sanity (characterisation): `Rep_{ℚ_ℓ,GEO}(G_K)` is a Tannakian subcategory of the category of
all finite-dimensional representations. So the smallest one that contains the cohomology of all
smooth projective varieties consists of continuous representations.
Catalogue: nt-con-smallest-tannakian-subcategory-generated-by-tale-cohomology. -/
theorem isTannakianSubcategory_isEtaleGenerated : ObjectProperty.IsTannakianSubcategory
    fun A : FDRep ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ↦
      ∃ V, IsEtaleGenerated K ℓ V ∧ V.obj = A := by
  have h := ComplementaryLemmas.TannakianSubcategory.isTannakianSubcategory_forall
    (S := fun P : ObjectProperty (FDRep ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) ↦
      P.IsTannakianSubcategory ∧
        ∀ {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [f.IsProjectiveVariety] [Smooth f] (m : ℕ),
          haveI := ComplementaryLemmas.CountableVarieties.isProper_of_isProjectiveVariety f
          ∀ H : EllAdicEtaleCohomology f ℓ m, P H.rep.obj) fun _ hP ↦ hP.1
  convert h using 1
  funext A
  refine propext ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨V, hV, rfl⟩ P hP
    exact hV P hP.1 hP.2
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ComplementaryLemmas.ContinuousClosure.closure_isContinuousLinear
      ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    have hc := hA _ ⟨ComplementaryLemmas.TannakianSubcategory.isTannakianSubcategory_of_closed h1 h2 h3 h4
      h5 h6, fun f _ _ m H ↦
        have := ComplementaryLemmas.CountableVarieties.isProper_of_isProjectiveVariety f
        H.rep.property⟩
    exact ⟨⟨A, hc⟩, fun P hP h ↦ hA P ⟨hP, h⟩, rfl⟩

end Etale

section FiniteEtale

open ComplementaryLemmas.EtaleAction

variable (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] (ℓ : ℕ) [Fact ℓ.Prime]

/-- `H⁰(X_{K̄}, ℚ_ℓ)` for a finite separable extension `E` of `K` and `X = Spec E`: the points of
`X_{K̄}` are the embeddings `E → K̄` over `K`, and `Gal(K̄/K)` acts on the functions on them.
Catalogue: nt-con-adic-tale-cohomology. -/
def ellAdicEtaleCohomologySpecField : EllAdicEtaleCohomology (specStructureMap K E) ℓ 0 where
  rep := embeddingLAdicRep K E ℓ
  equiv := (galoisRepEquiv K E ℓ).symm

/-- Example: for a finite separable extension `E` of `K`, the functions on the embeddings
`E → K̄` are in `Rep_{ℚ_ℓ,GEO}(G_K)`.
Catalogue: nt-con-smallest-tannakian-subcategory-generated-by-tale-cohomology. -/
theorem isEtaleGenerated_embeddingLAdicRep : IsEtaleGenerated K ℓ (embeddingLAdicRep K E ℓ) :=
  haveI := ComplementaryLemmas.PointsProjective.isProjectiveVariety K E
  isEtaleGenerated_cohomology (ellAdicEtaleCohomologySpecField K E ℓ)

/-- Over a finite field, some continuous `ℓ`-adic representation is not in
`Rep_{ℚ_ℓ,GEO}(G_K)`. There are uncountably many characters `Gal(K̄/K) → ℤ_ℓˣ`, and only countably
many of them come from varieties.
Catalogue: nt-con-smallest-tannakian-subcategory-generated-by-tale-cohomology. -/
theorem exists_not_isEtaleGenerated [Fintype K] : ∃ V, ¬ IsEtaleGenerated K ℓ V := by
  obtain ⟨V, P, hP, h, hV⟩ := exists_isTannakianSubcategory_notMem K ℓ
  refine ⟨V, fun hV' ↦ hV (hV' P hP fun f hf _ m H ↦ ?_)⟩
  have := ComplementaryLemmas.CountableVarieties.isProper_of_isProjectiveVariety f
  exact h f hf m _ ⟨H.equiv⟩

end FiniteEtale

section Connected

open ComplementaryLemmas.EtaleAction

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsProper f] [Smooth f]
  [GeometricallyConnected f] (ℓ : ℕ) [Fact ℓ.Prime]

/-- `H⁰(X_{K̄}, ℚ_ℓ) = ℚ_ℓ` for a geometrically connected variety `X`.
Catalogue: nt-con-adic-tale-cohomology. -/
def ellAdicEtaleCohomologyConnected : EllAdicEtaleCohomology f ℓ 0 where
  rep := ⟨FDRep.of (trivial ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ℚ_[ℓ]),
    ComplementaryLemmas.LocalTrait.isContinuousLinear_trivial _ _ _⟩
  equiv := (connectedEquiv f ℓ).symm

/-- `H⁰(E_{K̄}, ℚ_ℓ) = ℚ_ℓ` for an elliptic curve `E`.
Catalogue: nt-con-adic-tale-cohomology. -/
def ellAdicEtaleCohomologyEllipticCurve (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    EllAdicEtaleCohomology (FurtherNotions.WeierstrassScheme.structureMap W) ℓ 0 :=
  ellAdicEtaleCohomologyConnected _ ℓ

variable {f ℓ} in
/-- Sanity: `H⁰(X_{K̄}, ℚ_ℓ)` has dimension `1` and `Gal(K̄/K)` acts trivially, if `X` is
geometrically connected. Catches another degree and a twist.
Catalogue: nt-con-adic-tale-cohomology. -/
theorem ellAdicEtaleCohomology_connected (c : EllAdicEtaleCohomology f ℓ 0) :
    Module.finrank ℚ_[ℓ] c.rep.obj = 1 ∧ ∀ σ, c.rep.obj.ρ σ = 1 := by
  let e := c.equiv.trans (connectedEquiv f ℓ)
  refine ⟨e.toLinearEquiv.finrank_eq.trans (Module.finrank_self _), fun σ ↦ ?_⟩
  refine LinearMap.ext fun v ↦ e.toLinearEquiv.injective ?_
  exact LinearMap.congr_fun (e.isIntertwining' σ) v

end Connected

/-- Sanity: for `X = Spec 𝔽₄` over `𝔽₂` the scheme `X_{K̄}` has two points, which the
Frobenius interchanges. So `H⁰(X_{K̄}, ℚ₃)` has dimension `2` and the Frobenius acts non-trivially.
Catches the trivial action.
Catalogue: nt-con-adic-tale-cohomology. -/
theorem ellAdicEtaleCohomology_fieldFour (c : EllAdicEtaleCohomology
    (ComplementaryLemmas.EtaleAction.specStructureMap (ZMod 2) (GaloisField 2 2)) 3 0) :
    Module.finrank ℚ_[3] c.rep.obj = 2 ∧ c.rep.obj.ρ φ ≠ 1 := by
  let e := c.equiv.trans (ComplementaryLemmas.EtaleAction.galoisRepEquiv (ZMod 2) (GaloisField 2 2) 3)
  have h2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  refine ⟨?_, fun h ↦ ComplementaryLemmas.EtaleAction.embeddingRep_frobenius_ne_one (K := ZMod 2)
    (E := GaloisField 2 2) (by rw [h2]; norm_num) 3 ?_⟩
  · rw [e.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, AlgHom.card, h2]
  · rw [← Representation.Equiv.conj_apply_self _ e, h, ← map_one c.rep.obj.ρ,
      Representation.Equiv.conj_apply_self, map_one]

end PuritySanity
