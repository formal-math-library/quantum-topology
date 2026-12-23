import Canon.Lemmas.Lyubashenko.GradedOperators
import Canon.Lemmas.TensorCat.CoendRightDual
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.VecG.CoendTranspose
import Canon.Lemmas.TensorCat.VecG.CyclicThree
import Canon.Lemmas.TensorCat.VecG.ModularIntegral
import Canon.TensorCat.CoendComul
import Canon.TensorCat.CoendHopfPairing

/-!
# The coend of the modular category of `ℤ/3` over the field with thirteen elements

For graded vector spaces of `ℤ/3` over `ℤ/13` with braiding `3 ^ (x y)` the pairing `3 ^ (g h)` of
the coend is non-degenerate and `c ∑ e_g` is an integral, whose two twisted counits are `7 c` and
`6 c`. Their product is `1` for `c = 3` and `c = 10`; over `ℤ/7` there is no such `c`, as the
product `3 c ^ 2` is never `1` there.

## Main definitions

* `Lyubashenko.Graded.cyclicThirteen`: the abelian 3-cocycle.
* `Lyubashenko.Graded.fourier c`: `c` times the Fourier matrix as an automorphism of the coend.
* `Lyubashenko.Graded.fourierUneven`: the Fourier matrix followed by the scalars `1, 2, 1`.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace Lyubashenko.Graded

open TensorCat TensorCat.VecG

/-- Thirteen is a prime number. -/
theorem fact_prime_thirteen : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

attribute [local instance] fact_prime_thirteen

/-- The unit `3` of `ℤ/13`, a primitive cube root of unity. -/
def cubeRootThirteen : (ZMod 13)ˣ :=
  ⟨3, 9, by decide, by decide⟩

/-- The cyclic abelian 3-cocycle of `3` on `ℤ/3`, with braiding scalars `3 ^ (x y)`. -/
def cyclicThirteen : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) (ZMod 13)ˣ :=
  mulAbelianCocycles₃.cyclic cubeRootThirteen (by decide) (by decide)

/-- The coend of the category of `ℤ/3` over `ℤ/13`. -/
abbrev thirteenCoend : VecG (ZMod 13) (toCocycle cyclicThirteen) :=
  coendObj (ZMod 13) (toCocycle cyclicThirteen)

/-- The associator is trivial. -/
theorem cyclicThirteen_assoc :
    ∀ a b c : Multiplicative (ZMod 3), (toCocycle cyclicThirteen).1 a b c = 1 := by
  decide

/-- The pairing `3 ^ (g h)` is the pairing of the coend. -/
theorem isLeftCoendPairing_thirteen :
    IsLeftCoendPairing thirteenCoend coendι (coendPairing cyclicThirteen) := by
  refine ⟨isDualCoend_coendObj, fun X Y => ?_⟩
  rw [tensorHom_coendι_comp_coendPairing]
  simp only [coendPairingTangle, linkedEvaluation]

/-- The pairing is non-degenerate: its matrix has the inverse `9 · 9 ^ (g h)`. -/
theorem isNondegeneratePairing_thirteen :
    IsNondegeneratePairing (coendPairing cyclicThirteen) := by
  let t := coendTransposeOf cyclicThirteen
    (Matrix.of fun g h => (pairingScalar cyclicThirteen g h : ZMod 13))
  have ht : IsIso t := by
    refine ⟨ofMat (X := dual thirteenCoend) (Y := thirteenCoend)
      (Matrix.of fun g h : Multiplicative (ZMod 3) =>
        (9 * 9 ^ (g.toAdd * h.toAdd).val : ZMod 13)) (fun _ _ h => absurd inv_one h), ?_, ?_⟩
    all_goals
      apply hom_ext
      intro g g'
      rw [mat_comp_apply, mat_id_apply]
      revert g g'
    · change ∀ g g' : Multiplicative (ZMod 3), ∑ h : Multiplicative (ZMod 3),
        (pairingScalar cyclicThirteen g h : ZMod 13) * (9 * 9 ^ (h.toAdd * g'.toAdd).val) =
          if g = g' then 1 else 0
      decide
    · change ∀ g g' : Multiplicative (ZMod 3), ∑ h : Multiplicative (ZMod 3),
        (9 * 9 ^ (g.toAdd * h.toAdd).val) * (pairingScalar cyclicThirteen h g' : ZMod 13) =
          if g = g' then 1 else 0
      decide
  have he : t ▷ thirteenCoend ≫
      ε_ thirteenCoend (thirteenCoendᘁ : VecG (ZMod 13) (toCocycle cyclicThirteen)) =
      coendPairing cyclicThirteen := by
    apply hom_ext
    rintro ⟨g, h⟩ u
    rw [mat_whiskerRight_comp_evaluation _ (fun a b c => cyclicThirteen_assoc a b c),
      mat_coendTransposeOf, mat_coendPairing]
    rfl
  have : t = pairingTranspose (coendPairing cyclicThirteen) := by
    refine eq_of_whiskerRight_comp_evaluation (he.trans ?_)
    apply (tensorRightHomEquiv thirteenCoend thirteenCoend
      (thirteenCoendᘁ : VecG (ZMod 13) (toCocycle cyclicThirteen)) (𝟙_ _)).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
    simp [pairingTranspose, tensorRightHomEquiv]
  rwa [IsNondegeneratePairing, ← this]

/-- The diagonal is the coproduct of the coend. -/
theorem isCoendComul_thirteen :
    IsCoendComul (𝟭 (VecG (ZMod 13) (toCocycle cyclicThirteen))) thirteenCoend coendι
      (diagComul cyclicThirteen) :=
  ⟨isDualCoend_coendObj, fun X => coendι_comp_diagComul cyclicThirteen cyclicThirteen_assoc X⟩

/-- A multiple of the sum of the coefficients. -/
theorem weighted_comp_coendCounit (r : Multiplicative (ZMod 3) → ZMod 13) :
    weighted cyclicThirteen r ≫ coendCounit (ZMod 13) cyclicThirteen = (∑ g, r g) • 𝟙 _ := by
  apply hom_ext
  intro (u : PUnit) (v : PUnit)
  rw [mat_comp_apply, mat_smul_apply]
  change ∑ g : Multiplicative (ZMod 3), r g * 1 = (∑ g, r g) * (if u = v then 1 else 0)
  rw [if_pos (Subsingleton.elim u v), mul_one]
  exact Finset.sum_congr rfl fun g _ => mul_one _

/-- The counit of `c ∑ e_g` after the twist is `7 c`. -/
theorem weighted_comp_coendTwist_counit (c : ZMod 13) :
    weighted cyclicThirteen (fun _ => c) ≫ (coendTwistIso cyclicThirteen).hom ≫
      coendCounit (ZMod 13) cyclicThirteen = (7 * c) • 𝟙 _ := by
  rw [coendTwistIso_hom, ← Category.assoc,
    show weighted cyclicThirteen (fun _ => c) ≫ coendTwist cyclicThirteen
      = weighted cyclicThirteen fun g => c * (cyclicThirteen.1.2 g g : ZMod 13) from
        hom_ext fun u (g : Multiplicative (ZMod 3)) => mat_comp_coendTwist _ _ u g,
    weighted_comp_coendCounit, ← Finset.mul_sum, mul_comm]
  congr 1

/-- The counit of `c ∑ e_g` after the inverse twist is `6 c`. -/
theorem weighted_comp_coendTwist_inv_counit (c : ZMod 13) :
    weighted cyclicThirteen (fun _ => c) ≫ (coendTwistIso cyclicThirteen).inv ≫
      coendCounit (ZMod 13) cyclicThirteen = (6 * c) • 𝟙 _ := by
  rw [← Category.assoc,
    show weighted cyclicThirteen (fun _ => c) ≫ (coendTwistIso cyclicThirteen).inv
      = weighted cyclicThirteen fun g => c * ((cyclicThirteen.1.2 g g)⁻¹ : (ZMod 13)ˣ) from
        hom_ext fun u (g : Multiplicative (ZMod 3)) => mat_comp_coendTwistIso_inv _ _ u g,
    weighted_comp_coendCounit, ← Finset.mul_sum, mul_comm]
  congr 1

/-- `c ∑ e_g` is a two-sided integral of the coend. -/
theorem exists_isTwoSidedIntegral_thirteen (c : ZMod 13)
    (hF : IsDualCoend (𝟭 (VecG (ZMod 13) (toCocycle cyclicThirteen))) thirteenCoend coendι) :
    ∃ (m : thirteenCoend ⊗ thirteenCoend ⟶ thirteenCoend) (ε : thirteenCoend ⟶ 𝟙_ _),
      IsDualCoendMul (𝟭 _) hF m ∧ IsCoendCounit (𝟭 _) thirteenCoend coendι ε ∧
        IsTwoSidedIntegral m ε (weighted cyclicThirteen fun _ => c) :=
  ⟨coendMul (ZMod 13) cyclicThirteen, coendCounit (ZMod 13) cyclicThirteen,
    isDualCoendMul_coendMul cyclicThirteen cyclicThirteen_assoc hF,
    ⟨hF, fun L => by simpa using coendι_comp_coendCounit cyclicThirteen cyclicThirteen_assoc L⟩,
    isTwoSidedIntegral_coendUniform cyclicThirteen cyclicThirteen_assoc c⟩

/-- For `c = 3` and `c = 10` the two twisted counits of `c ∑ e_g` have the product one. -/
theorem exists_normalised_thirteen {c : ZMod 13} (hc : c * c = 9)
    (hF : IsDualCoend (𝟭 (VecG (ZMod 13) (toCocycle cyclicThirteen))) thirteenCoend coendι) :
    ∃ (m : thirteenCoend ⊗ thirteenCoend ⟶ thirteenCoend) (ε : thirteenCoend ⟶ 𝟙_ _),
      IsDualCoendMul (𝟭 _) hF m ∧ IsCoendCounit (𝟭 _) thirteenCoend coendι ε ∧
        IsTwoSidedIntegral m ε (weighted cyclicThirteen fun _ => c) ∧
        (weighted cyclicThirteen (fun _ => c) ≫ (coendTwistIso cyclicThirteen).hom ≫ ε) ≫
          (weighted cyclicThirteen (fun _ => c) ≫ (coendTwistIso cyclicThirteen).inv ≫ ε) =
            𝟙 _ := by
  obtain ⟨m, ε, hm, hε, h⟩ := exists_isTwoSidedIntegral_thirteen c hF
  refine ⟨m, ε, hm, hε, h, ?_⟩
  obtain rfl : ε = coendCounit (ZMod 13) cyclicThirteen := hF.hom_ext fun L => by
    simpa [coendι_comp_coendCounit cyclicThirteen cyclicThirteen_assoc L] using hε.2 L
  rw [weighted_comp_coendTwist_counit, weighted_comp_coendTwist_inv_counit, Linear.smul_comp,
    Category.id_comp, smul_smul, show 7 * c * (6 * c) = 42 * (c * c) by ring, hc,
    show (42 : ZMod 13) * 9 = 1 by decide, one_smul]

/-- `c` times the Fourier matrix `3 ^ (g h)` as an automorphism of the coend. -/
def fourier (c : (ZMod 13)ˣ) : thirteenCoend ≅ thirteenCoend where
  hom := ofMat (Matrix.of fun h g : Multiplicative (ZMod 3) =>
    ((c : ZMod 13) * 3 ^ (g.toAdd * h.toAdd).val : ZMod 13)) (fun _ _ h => absurd rfl h)
  inv := ofMat (Matrix.of fun h g : Multiplicative (ZMod 3) =>
    ((c⁻¹ : (ZMod 13)ˣ) * (9 * 9 ^ (g.toAdd * h.toAdd).val) : ZMod 13))
    (fun _ _ h => absurd rfl h)
  hom_inv_id := by
    apply hom_ext
    intro (i : Multiplicative (ZMod 3)) (j : Multiplicative (ZMod 3))
    change ∑ l : Multiplicative (ZMod 3), (c : ZMod 13) * 3 ^ (l.toAdd * i.toAdd).val *
      ((c⁻¹ : (ZMod 13)ˣ) * (9 * 9 ^ (j.toAdd * l.toAdd).val)) =
        (1 : Matrix (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3)) (ZMod 13)) i j
    rw [Finset.sum_congr rfl fun l _ => (mul_mul_mul_comm _ _ _ _).trans
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]), Matrix.one_apply]
    revert i j
    decide
  inv_hom_id := by
    apply hom_ext
    intro (i : Multiplicative (ZMod 3)) (j : Multiplicative (ZMod 3))
    change ∑ l : Multiplicative (ZMod 3), ((c⁻¹ : (ZMod 13)ˣ) : ZMod 13) *
      (9 * 9 ^ (l.toAdd * i.toAdd).val) * ((c : ZMod 13) * 3 ^ (j.toAdd * l.toAdd).val) =
        (1 : Matrix (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3)) (ZMod 13)) i j
    rw [Finset.sum_congr rfl fun l _ => (mul_mul_mul_comm _ _ _ _).trans
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]), Matrix.one_apply]
    revert i j
    decide

/-- `(F ⊗ w) ∘ (Δ Λ ⊗ F)` for `Λ = c ∑ e_g` is `c` times the Fourier matrix. -/
theorem fourier_hom (c : (ZMod 13)ˣ) :
    (fourier c).hom = (λ_ thirteenCoend).inv ≫
      ((weighted cyclicThirteen (fun _ => (c : ZMod 13)) ≫ diagComul cyclicThirteen) ▷
        thirteenCoend) ≫
        (α_ _ _ _).hom ≫ (thirteenCoend ◁ coendPairing cyclicThirteen) ≫
          (ρ_ thirteenCoend).hom := by
  apply hom_ext
  intro h g
  rw [mat_handleS cyclicThirteen cyclicThirteen_assoc, mat_coendPairing]
  have e : ∀ h g : Multiplicative (ZMod 3), (3 : ZMod 13) ^ (g.toAdd * h.toAdd).val =
      (pairingScalar cyclicThirteen g h : ZMod 13) := by decide
  exact congrArg ((c : ZMod 13) * ·) (e h g)

/-- The scalars `1, 2, 1` on `ℤ/3`. -/
def unevenScalar (g : Multiplicative (ZMod 3)) : (ZMod 13)ˣ :=
  if g = Multiplicative.ofAdd 1 then ⟨2, 7, by decide, by decide⟩ else 1

/-- The Fourier matrix followed by the scalars `1, 2, 1`. -/
def fourierUneven : thirteenCoend ≅ thirteenCoend :=
  fourier 1 ≪≫ monoIso (Equiv.refl _) (Obj.DegPreserving.refl _) unevenScalar

/-- `fourierUneven` is the formula for `S` with `e_0 + 2 e_1 + e_2` in place of the integral. -/
theorem fourierUneven_hom :
    fourierUneven.hom = (λ_ thirteenCoend).inv ≫
      ((weighted cyclicThirteen (fun g => (unevenScalar g : ZMod 13)) ≫
          diagComul cyclicThirteen) ▷ thirteenCoend) ≫
        (α_ _ _ _).hom ≫ (thirteenCoend ◁ coendPairing cyclicThirteen) ≫
          (ρ_ thirteenCoend).hom := by
  apply hom_ext
  intro h g
  rw [fourierUneven, Iso.trans_hom, monoIso_hom, mat_comp_mono,
    mat_handleS cyclicThirteen cyclicThirteen_assoc, mat_coendPairing]
  revert h g
  change ∀ h g : Multiplicative (ZMod 3), ((1 : (ZMod 13)ˣ) : ZMod 13) *
    3 ^ (g.toAdd * h.toAdd).val * (unevenScalar g : ZMod 13) =
      (unevenScalar g : ZMod 13) * (pairingScalar cyclicThirteen g h : ZMod 13)
  decide

end Lyubashenko.Graded

end
