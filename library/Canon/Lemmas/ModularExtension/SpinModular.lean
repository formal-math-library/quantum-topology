import Canon.ModularExtension.SuperModularFermion
import Canon.Lemmas.ModularExtension.FermionTwist
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.ModularExtension.Sixteen.Structure
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Fermions of unitary modular categories

Lemmas on a fermion `f` of a braided fusion category over `ℂ` with a ribbon structure `θ` of
positive dimensions, an invertible object with `f ⊗ f ≅ 𝟙` and twist `-1`: it is simple, of
dimension `1`, not the unit object, its braiding with itself is `-𝟙`, the twist acts on it by
`-𝟙`, and when the Müger centre is trivial some simple object braids with it by `-1`.  The
image of the odd line under a braided functor from super vector spaces is such a fermion.

Models: the lines of the toric code and of the three fermion category, the toric code with a
ribbon structure that is not positive, super vector spaces, and the category of the
bicharacter `i^(a b')` on `ℤ/4 × ℤ/4`, in which the line of degree `(1, 2)` is invertible of
twist `-1` and of order `4`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section General

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] {θ : 𝟭 B ≅ 𝟭 B} {f : B}

omit [BraidedCategory B] [RightRigidCategory B] in
/-- An object of a fusion category whose tensor square is the unit object is simple. -/
theorem simple_of_tensor_self_iso_unit (e : f ⊗ f ≅ 𝟙_ B) : Simple f :=
  IsInvertible.simple ℂ ((exists_exactPairing_isIso_iff f).2 ⟨f, ⟨e⟩, ⟨e⟩⟩)

/-- For a ribbon structure of positive dimensions, an object whose tensor square is the unit
object has dimension `1`. -/
theorem ribbonScalarDim_eq_one_of_tensor_self_iso_unit (hpre : IsPremodular ℂ θ)
    (hpos : ∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ))
    (e : f ⊗ f ≅ 𝟙_ B) : ribbonScalarDim ℂ θ f = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have hunit : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  have hb1 : Function.Bijective (algebraMap ℂ (End (𝟙_ B))) := IsFusion.unit_end
  have hd2 : ribbonScalarDim ℂ θ f * ribbonScalarDim ℂ θ f = 1 := by
    rw [← hpre.2.1.ribbonScalarDim_tensor ℂ hb1 f f, ribbonScalarDim_eq_of_iso ℂ θ e,
      hpre.2.1.ribbonScalarDim_unit ℂ (id_nonzero _)]
  obtain ⟨r, hr, hdr⟩ := hpos f (simple_of_tensor_self_iso_unit e)
  have h2 : ((r * r : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← hdr, hd2, Complex.ofReal_one]
  have h3 : r * r = 1 := Complex.ofReal_injective h2
  have hr1 : r = 1 := by nlinarith
  rw [hdr, hr1, Complex.ofReal_one]

omit [BraidedCategory B] [RightRigidCategory B] in
/-- The twist acts by `-𝟙` on a fermion. -/
theorem IsFermion.twist_app (hf : IsFermion θ f) : θ.hom.app f = -𝟙 f := by
  have := IsInvertible.simple ℂ hf.1
  rw [← twistScalar_smul_id ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ f), hf.2,
    neg_one_smul]

omit [BraidedCategory B] [RightRigidCategory B] in
/-- An object on which the twist acts by `-𝟙` and whose tensor square is the unit object is a
fermion. -/
theorem isFermion_of_twist_app (e : f ⊗ f ≅ 𝟙_ B) (h : θ.hom.app f = -𝟙 f) : IsFermion θ f := by
  have := simple_of_tensor_self_iso_unit e
  refine ⟨(exists_exactPairing_isIso_iff f).2 ⟨f, ⟨e⟩, ⟨e⟩⟩, ?_⟩
  have h1 : θ.hom.app f = (-1 : ℂ) • 𝟙 f := by rw [h, neg_one_smul]
  rw [twistScalar, h1]
  exact endScalar_smul_id ℂ (id_nonzero f) _

omit [RightRigidCategory B] in
/-- A fermion for a twist is not isomorphic to the unit object, whose twist is `1`. -/
theorem IsFermion.not_nonempty_iso_unit (hf : IsFermion θ f) (hθ : IsTwist θ) :
    ¬ Nonempty (f ≅ 𝟙_ B) := by
  rintro ⟨i⟩
  have hunit : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  have h1 := hθ.twistScalar_unit ℂ (id_nonzero (𝟙_ B))
  rw [← twistScalar_eq_of_iso ℂ θ i, hf.2] at h1
  norm_num at h1

/-- For a ribbon structure of positive dimensions, the braiding of a fermion with itself is
`-𝟙` when its tensor square is the unit object. -/
theorem IsFermion.braiding_self (hf : IsFermion θ f) (hpre : IsPremodular ℂ θ)
    (hpos : ∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ))
    (e : f ⊗ f ≅ 𝟙_ B) : (β_ f f).hom = -𝟙 (f ⊗ f) := by
  have := IsInvertible.simple ℂ hf.1
  rw [hpre.2.1.braiding_self_eq_twistScalar_smul hf.1
    (ribbonScalarDim_eq_one_of_tensor_self_iso_unit hpre hpos e), hf.2, neg_one_smul]

omit [RightRigidCategory B] in
/-- In a braided fusion category with trivial Müger centre, a fermion whose tensor square is the
unit object is not transparent: some simple object braids with it by `-1`. -/
theorem IsFermion.exists_simple_doubleBraiding (hf : IsFermion θ f)
    (hθ : IsTwist θ) (e : f ⊗ f ≅ 𝟙_ B) (hM : HasTrivialMugerCenter B) :
    ∃ X : B, Simple X ∧ (β_ f X).hom ≫ (β_ X f).hom = -𝟙 (f ⊗ X) := by
  have := IsInvertible.simple ℂ hf.1
  obtain ⟨X, hX, hfX⟩ := Sixteen.exists_simple_anticentralize e
    ⟨fun i => hf.not_nonempty_iso_unit hθ ⟨i⟩⟩ hM
  exact ⟨X, hX, by rw [hfX, neg_one_smul]⟩

/-- A braided fusion category over `ℂ` with trivial Müger centre and a ribbon structure of
positive dimensions is modular: its S-matrix is non-degenerate. -/
theorem isModular_of_hasTrivialMugerCenter_of_pos (hpre : IsPremodular ℂ θ)
    (hpos : ∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ))
    (hM : HasTrivialMugerCenter B) : IsModular ℂ θ := by
  have hfin : Finite (SimpleClass B) := SimpleClass.finite_of_isFiniteAbelian ℂ B
  have hne : Nonempty (SimpleClass B) := ⟨SimpleClass.unit ℂ B⟩
  have hp : IsPositiveTwist (RingHom.id ℂ) θ :=
    (isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).2 ⟨hpre, hpos⟩
  obtain ⟨r, hr, hd⟩ := hp.exists_premodularDim_eq
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hpre
    fun X hX => IsLocallyFinite.bijective_algebraMap_end ℂ X).2 ⟨?_, hM⟩
  rw [hd, Ne, Complex.ofReal_eq_zero]
  exact hr.ne'

end General

section SuperVector

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] {θ : 𝟭 B ≅ 𝟭 B}

/-- The image of the odd line of super vector spaces under an additive braided functor into a
braided fusion category with a ribbon structure of positive dimensions is a fermion. -/
theorem isFermion_map_fermion (ι : SVec.1 ⥤ B) [ι.Braided] [ι.Additive]
    (hpre : IsPremodular ℂ θ)
    (hpos : ∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ)) :
    IsFermion θ (ι.obj SVec.fermion) := by
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  obtain ⟨-, ht⟩ := hpre.2.twistScalar_eq_neg_ribbonScalarDim ℂ e (braiding_map_fermion ι)
  rw [ribbonScalarDim_eq_one_of_tensor_self_iso_unit hpre hpos e] at ht
  exact ⟨(exists_exactPairing_isIso_iff _).2 ⟨_, ⟨e⟩, ⟨e⟩⟩, ht⟩

end SuperVector

namespace VecG

open groupCohomology

section Lines

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

omit [Finite G] in
/-- The one-dimensional object of degree `g` is invertible. -/
theorem isInvertible_single (g : G) : IsInvertible (single k ω g) := by
  obtain ⟨e₁⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g⁻¹
  obtain ⟨e₂⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g⁻¹ g
  rw [mul_inv_cancel] at e₁
  rw [inv_mul_cancel] at e₂
  exact (exists_exactPairing_isIso_iff _).2 ⟨single k ω g⁻¹, ⟨e₁⟩, ⟨e₂⟩⟩

omit [Finite G] in
/-- The tensor square of the one-dimensional object of degree `g` is the unit object exactly
when `g * g = 1`. -/
theorem nonempty_single_tensor_self_iso_unit_iff (g : G) :
    Nonempty (single k ω g ⊗ single k ω g ≅ 𝟙_ (VecG k ω)) ↔ g * g = 1 := by
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g
  obtain ⟨e₁⟩ := nonempty_unit_iso_single (k := k) (ω := ω)
  rw [← single_iso_iff (k := k) (ω := ω)]
  exact ⟨fun ⟨i⟩ => ⟨e.symm ≪≫ i ≪≫ e₁⟩, fun ⟨i⟩ => ⟨e ≪≫ i ≪≫ e₁.symm⟩⟩

end Lines

section Twist

variable {G : Type v} [CommGroup G] [Finite G] (ζ : mulAbelianCocycles₃ G ℂˣ)

omit [Finite G] in
/-- For the twist of an abelian 3-cocycle `(ω, c)`, the one-dimensional object of degree `g`
is a fermion exactly when `c g g = -1`. -/
theorem isFermion_twist_single_iff (g : G) :
    IsFermion (twist ζ) (single ℂ (mulAbelianCocycles₃.toCocycle ζ) g) ↔
      ((ζ.1.2 g g : ℂˣ) : ℂ) = -1 := by
  unfold IsFermion
  rw [twistScalar_twist_single]
  exact and_iff_right (isInvertible_single _ g)

end Twist

section Toric

/-- In the toric code, with the twist of positive dimensions, the line of degree `(1, 1)` is a
fermion. -/
theorem isFermion_toric_single :
    IsFermion (twist (toricCocycle ℂ))
      (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
        (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))) := by
  rw [isFermion_twist_single_iff, toricCocycle_braid_self, toAdd_ofAdd, if_pos rfl]
  rfl

/-- In the toric code, with the twist of positive dimensions, the lines of degrees other than
`(1, 1)` are not fermions: their twist is `1`. -/
theorem not_isFermion_toric_single {p : Multiplicative (ZMod 2 × ZMod 2)}
    (hp : p.toAdd ≠ (1, 1)) :
    ¬ IsFermion (twist (toricCocycle ℂ))
      (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) p) := by
  rw [isFermion_twist_single_iff, toricCocycle_braid_self, if_neg hp]
  norm_num

/-- In the three fermion category, with the twist of positive dimensions, every line other
than the unit object is a fermion. -/
theorem isFermion_threeFermion_single {p : Multiplicative (ZMod 2 × ZMod 2)} (hp : p ≠ 1) :
    IsFermion (twist (threeFermionCocycle ℂ))
      (single ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)) p) := by
  rw [isFermion_twist_single_iff, threeFermionCocycle_braid_self, if_neg hp]
  rfl

/-- Every element of the group `ℤ/2 × ℤ/2` has square `1`. -/
theorem mul_self_zmod_two_prod (p : Multiplicative (ZMod 2 × ZMod 2)) : p * p = 1 := by
  revert p
  decide

/-- The character `(a, b) ↦ (-1)^a` of the group `ℤ/2 × ℤ/2`. -/
def toricSign : Multiplicative (ZMod 2 × ZMod 2) →* ℂˣ where
  toFun p := zsign ℂ p.toAdd.1
  map_one' := zsign_zero ℂ
  map_mul' p q := zsign_add ℂ p.toAdd.1 q.toAdd.1

/-- The twist of the toric code multiplied by the character `(a, b) ↦ (-1)^a` is a ribbon
structure: with it the toric code is pre-modular. -/
theorem isPremodular_toric_charAut :
    IsPremodular ℂ (twist (toricCocycle ℂ) ≪≫ charAut _ toricSign) := by
  refine ⟨inferInstance, isRibbon_twist_trans_charAut _ _ fun g => ?_⟩
  change zsign ℂ g.toAdd.1 ^ 2 = 1
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h g.toAdd.1 with h0 | h1
  · rw [h0, zsign_zero, one_pow]
  · rw [h1, zsign_one, neg_one_sq]

/-- For the twist of the toric code multiplied by the character `(a, b) ↦ (-1)^a`, the line of
degree `(1, 0)` is a fermion. -/
theorem isFermion_toric_charAut_single :
    IsFermion (twist (toricCocycle ℂ) ≪≫ charAut _ toricSign)
      (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
        (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) := by
  refine ⟨isInvertible_single _ _, ?_⟩
  rw [twistScalar, endScalar_twist_trans_charAut_single, toricCocycle_braid_self, toAdd_ofAdd,
    if_neg (by decide)]
  change ((1 : ℂˣ) : ℂ) * ((zsign ℂ 1 : ℂˣ) : ℂ) = -1
  rw [zsign_one]
  simp

/-- For the twist of the toric code multiplied by the character `(a, b) ↦ (-1)^a`, the line of
degree `(1, 0)` has dimension `-1`. -/
theorem ribbonScalarDim_toric_charAut_single :
    ribbonScalarDim ℂ (twist (toricCocycle ℂ) ≪≫ charAut _ toricSign)
      (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
        (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) = -1 := by
  rw [ribbonScalarDim, endScalar_ribbonDim_twist_trans_charAut_single]
  change ((zsign ℂ 1 : ℂˣ) : ℂ) = -1
  rw [zsign_one]
  rfl

end Toric

section SuperVector

/-- In the pointed model of super vector spaces, with the twist of positive dimensions, the odd
line is a fermion. -/
theorem isFermion_sVec_single :
    IsFermion (twist (sVecCocycle ℂ))
      (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
        (Multiplicative.ofAdd (1 : ZMod 2))) := by
  rw [isFermion_twist_single_iff, sVecCocycle_braid]
  change ((zsign ℂ (1 * 1) : ℂˣ) : ℂ) = -1
  rw [mul_one, zsign_one]
  rfl

end SuperVector

section Quarter

/-- The imaginary unit, as a unit of the complex numbers. -/
noncomputable def unitI : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

/-- The square of the imaginary unit is `-1`. -/
theorem unitI_sq : unitI ^ 2 = -1 :=
  Units.ext (by simp [unitI])

/-- The fourth power of the imaginary unit is `1`. -/
theorem unitI_pow_four : unitI ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, unitI_sq, neg_one_sq]

/-- The imaginary unit has order `4`. -/
theorem orderOf_unitI : orderOf unitI = 4 := by
  have h1 : ¬ unitI ^ 2 ^ 1 = 1 := by
    rw [pow_one, unitI_sq]
    intro h
    have h2 : (-1 : ℂ) = 1 := congrArg Units.val h
    norm_num at h2
  have h2 : unitI ^ 2 ^ (1 + 1) = 1 := unitI_pow_four
  exact orderOf_eq_prime_pow h1 h2

/-- The character `x ↦ i^x` of the group `ℤ/4`. -/
noncomputable def quarterChar : Multiplicative (ZMod 4) →* ℂˣ where
  toFun x := unitI ^ x.toAdd.val
  map_one' := by
    change unitI ^ (0 : ZMod 4).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    change unitI ^ (x.toAdd + y.toAdd).val = unitI ^ x.toAdd.val * unitI ^ y.toAdd.val
    rw [ZMod.val_add, ← pow_eq_pow_mod _ unitI_pow_four, pow_add]

/-- The character `x ↦ i^x` is injective: `i^x = 1` only for `x = 0`. -/
theorem quarterChar_eq_one_iff (x : Multiplicative (ZMod 4)) : quarterChar x = 1 ↔ x = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_one]⟩
  have h1 : orderOf unitI ∣ x.toAdd.val := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_unitI] at h1
  have h2 : x.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
  exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).1 h2)

/-- The abelian 3-cocycle of the bicharacter `i^(a b')` on the group `ℤ/4 × ℤ/4`: trivial
associator and braiding `i^(a b')` on the pair `(a, b)`, `(a', b')`. -/
noncomputable def quarterCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 4 × ZMod 4)) ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter
    (fun p q => quarterChar (Multiplicative.ofAdd (p.toAdd.1 * q.toAdd.2)))
    (fun a b d => by
      rw [← map_mul, ← ofAdd_add, toAdd_mul, Prod.fst_add, add_mul])
    (fun a b d => by
      rw [← map_mul, ← ofAdd_add, toAdd_mul, Prod.snd_add, mul_add])

/-- The braiding scalars of the bicharacter `i^(a b')`. -/
theorem quarterCocycle_braid (p q : Multiplicative (ZMod 4 × ZMod 4)) :
    quarterCocycle.1.2 p q = quarterChar (Multiplicative.ofAdd (p.toAdd.1 * q.toAdd.2)) := rfl

/-- The abelian 3-cocycle of the bicharacter `i^(a b')` has values of absolute value one. -/
instance isUnitaryAbelianCocycle_quarterCocycle : IsUnitaryAbelianCocycle quarterCocycle where
  norm_assoc_eq_one _ _ _ := by
    change ‖((1 : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_one, norm_one]
  norm_braid_eq_one p q := by
    change ‖((unitI ^ (p.toAdd.1 * q.toAdd.2).val : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_pow_eq_pow_val, norm_pow]
    change ‖Complex.I‖ ^ _ = 1
    rw [Complex.norm_I, one_pow]

/-- The double braiding of the bicharacter `i^(a b')` is non-degenerate. -/
theorem quarterCocycle_nondegenerate (g : Multiplicative (ZMod 4 × ZMod 4))
    (hg : ∀ h, quarterCocycle.1.2 g h * quarterCocycle.1.2 h g = 1) : g = 1 := by
  have h1 := hg (Multiplicative.ofAdd (0, 1))
  have h3 := hg (Multiplicative.ofAdd (1, 0))
  rw [quarterCocycle_braid, quarterCocycle_braid, ← map_mul, ← ofAdd_add,
    quarterChar_eq_one_iff] at h1 h3
  simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at h1 h3
  exact Multiplicative.toAdd.injective (Prod.ext (Multiplicative.ofAdd.injective h1)
    (Multiplicative.ofAdd.injective h3))

/-- The category of the bicharacter `i^(a b')` on `ℤ/4 × ℤ/4` is a unitary modular
category. -/
instance isUnitaryModular_quarter :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle quarterCocycle)) :=
  isUnitaryModular quarterCocycle_nondegenerate

/-- In the category of the bicharacter `i^(a b')` on `ℤ/4 × ℤ/4`, with the twist of positive
dimensions, the line of degree `(1, 2)` is invertible of twist `-1`. -/
theorem isFermion_quarter_single :
    IsFermion (twist quarterCocycle)
      (single ℂ (mulAbelianCocycles₃.toCocycle quarterCocycle)
        (Multiplicative.ofAdd ((1, 2) : ZMod 4 × ZMod 4))) := by
  rw [isFermion_twist_single_iff, quarterCocycle_braid]
  change ((unitI ^ ((1 : ZMod 4) * 2).val : ℂˣ) : ℂ) = -1
  rw [show ((1 : ZMod 4) * 2).val = 2 from rfl, unitI_sq]
  rfl

/-- In the category of the bicharacter `i^(a b')` on `ℤ/4 × ℤ/4`, the tensor square of the
line of degree `(1, 2)` is the line of degree `(2, 0)`, not the unit object. -/
theorem not_nonempty_quarter_single_tensor_self_iso_unit :
    ¬ Nonempty (single ℂ (mulAbelianCocycles₃.toCocycle quarterCocycle)
        (Multiplicative.ofAdd ((1, 2) : ZMod 4 × ZMod 4)) ⊗
      single ℂ (mulAbelianCocycles₃.toCocycle quarterCocycle)
        (Multiplicative.ofAdd ((1, 2) : ZMod 4 × ZMod 4)) ≅ 𝟙_ _) := by
  rw [nonempty_single_tensor_self_iso_unit_iff]
  decide

end Quarter

end VecG

end TensorCat
