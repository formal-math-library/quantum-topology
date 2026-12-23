import Canon.AlgebraicGeometry.FarguesFontaine.GIsocrystal
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.NormNum.IsSquare

noncomputable section

open CategoryTheory

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.GIsocrystal

/-- The group functor `μ₂ : A ↦ μ₂(A)` of square roots of unity on `E`-algebras. -/
def muTwoFunctor (E : Type) [CommRing E] : CommAlgCat.{0} E ⥤ GrpCat.{0} where
  obj A := GrpCat.of (rootsOfUnity 2 A)
  map f := GrpCat.ofHom (restrictRootsOfUnity (f.hom : _ →+* _) 2)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

variable {F : Type} [Field F]

/-- The absolute Galois group `Gal(Fˢ/F)`. -/
abbrev GalAbs (F : Type) [Field F] : Type := SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- `Fˢ` as a commutative `F`-algebra. -/
abbrev sepClosurePt (F : Type) [Field F] : CommAlgCat.{0} F := CommAlgCat.of F (SeparableClosure F)

/-- `Fˢ` is a separable closure of `F` (for the `F`-algebra structure the module uses). -/
instance sepClosure_isSepClosure (F : Type) [Field F] : IsSepClosure F (SeparableClosure F) :=
  separableClosure.isSepClosure (F := F) (E := AlgebraicClosure F)

/-- A function on `Gal(Fˢ/F)` that only depends on `σ(x)` is locally constant (stabilisers are
open in the Krull topology). -/
theorem isLocallyConstant_of_apply {Y : Type} (x : SeparableClosure F) (f : GalAbs F → Y)
    (hf : ∀ σ τ : GalAbs F, σ x = τ x → f σ = f τ) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  refine ⟨(σ⁻¹ * ·) ⁻¹' (MulAction.stabilizer (GalAbs F) x : Set (GalAbs F)),
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const_mul σ⁻¹),
    by simp, fun τ hτ => hf _ _ ?_⟩
  have hτ' : (σ⁻¹ * τ) x = x := hτ
  have := congrArg σ hτ'
  rwa [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this

/-- An element of `Fˢ` fixed by all of `Gal(Fˢ/F)` comes from `F`. -/
theorem exists_algebraMap_of_fixed (x : SeparableClosure F) (h : ∀ σ : GalAbs F, σ x = x) :
    ∃ q : F, algebraMap F (SeparableClosure F) q = x :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h

/-- The underlying element of `Fˢ` of a point of `μ₂(Fˢ)`. -/
def muTwoVal (x : (muTwoFunctor F).obj (sepClosurePt F)) : SeparableClosure F :=
  (((show rootsOfUnity 2 (SeparableClosure F) from x) : (SeparableClosure F)ˣ) :
    SeparableClosure F)

theorem muTwoVal_galoisAct (σ : GalAbs F) (x : (muTwoFunctor F).obj (sepClosurePt F)) :
    muTwoVal (AlgebraicGroup.galoisAct (muTwoFunctor F) σ x) = σ (muTwoVal x) := rfl

theorem muTwoVal_mul (x y : (muTwoFunctor F).obj (sepClosurePt F)) :
    muTwoVal (x * y) = muTwoVal x * muTwoVal y := rfl

theorem muTwoVal_injective : Function.Injective (muTwoVal (F := F)) := fun _ _ h =>
  Subtype.ext (Units.ext h)

variable (d : F) (hd : d ≠ 0) (h2 : (2 : F) ≠ 0)

theorem two_ne_zero_sepClosure (h2 : (2 : F) ≠ 0) : ((2 : ℕ) : SeparableClosure F) ≠ 0 := by
  rw [Nat.cast_ofNat, ← map_ofNat (algebraMap F (SeparableClosure F)) 2]
  exact (map_ne_zero _).mpr h2

/-- A square root `√d` of `d` in `Fˢ`. -/
def sqrtSep : SeparableClosure F :=
  haveI : NeZero ((2 : ℕ) : SeparableClosure F) := ⟨two_ne_zero_sepClosure h2⟩
  Classical.choose (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) d) 2)

theorem sqrtSep_sq : sqrtSep d h2 ^ 2 = algebraMap F (SeparableClosure F) d :=
  haveI : NeZero ((2 : ℕ) : SeparableClosure F) := ⟨two_ne_zero_sepClosure h2⟩
  Classical.choose_spec (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) d) 2)

theorem galois_sqrtSep_sq (σ : GalAbs F) :
    (σ (sqrtSep d h2)) ^ 2 = algebraMap F (SeparableClosure F) d := by
  rw [← map_pow, sqrtSep_sq, AlgEquiv.commutes]

include hd in
theorem sqrtSep_ne_zero : sqrtSep d h2 ≠ 0 := by
  intro h
  have := sqrtSep_sq d h2
  rw [h, zero_pow two_ne_zero, eq_comm, map_eq_zero] at this
  exact hd this

include hd in
theorem galois_sqrtSep_ne_zero (σ : GalAbs F) : σ (sqrtSep d h2) ≠ 0 :=
  (map_ne_zero σ).mpr (sqrtSep_ne_zero d hd h2)

/-- The Kummer value `√d / σ(√d)` as a unit of `Fˢ`. -/
def kummerUnit (σ : GalAbs F) : (SeparableClosure F)ˣ :=
  Units.mk0 (sqrtSep d h2 * (σ (sqrtSep d h2))⁻¹)
    (mul_ne_zero (sqrtSep_ne_zero d hd h2) (inv_ne_zero (galois_sqrtSep_ne_zero d hd h2 σ)))

/-- `√d / σ(√d)` is a square root of unity. -/
theorem kummerUnit_mem (σ : GalAbs F) :
    kummerUnit d hd h2 σ ∈ rootsOfUnity 2 (SeparableClosure F) := by
  rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  change (sqrtSep d h2 * (σ (sqrtSep d h2))⁻¹) ^ 2 = 1
  rw [mul_pow, inv_pow, galois_sqrtSep_sq, sqrtSep_sq,
    mul_inv_cancel₀ ((map_ne_zero _).mpr hd)]

/-- The Kummer cocycle `σ ↦ √d / σ(√d)` as a function `Gal(Fˢ/F) → μ₂(Fˢ)`. -/
def kummerFun (σ : GalAbs F) : (muTwoFunctor F).obj (sepClosurePt F) :=
  (⟨kummerUnit d hd h2 σ, kummerUnit_mem d hd h2 σ⟩ : rootsOfUnity 2 (SeparableClosure F))

theorem muTwoVal_kummerFun (σ : GalAbs F) :
    muTwoVal (kummerFun d hd h2 σ) = sqrtSep d h2 * (σ (sqrtSep d h2))⁻¹ := rfl

/-- The Kummer cocycle `σ ↦ √d / σ(√d) ∈ μ₂(Fˢ)` of the `μ₂`-torsor `Spec F(√d)`. -/
def kummerCocycle : AlgebraicGroup.GaloisCocycle (muTwoFunctor F) where
  toFun := kummerFun d hd h2
  isLocallyConstant := isLocallyConstant_of_apply (sqrtSep d h2) _ fun σ τ h =>
    muTwoVal_injective (by rw [muTwoVal_kummerFun, muTwoVal_kummerFun, h])
  cocycle σ τ := by
    apply muTwoVal_injective
    rw [muTwoVal_mul, muTwoVal_galoisAct, muTwoVal_kummerFun, muTwoVal_kummerFun,
      muTwoVal_kummerFun, map_mul, map_inv₀, AlgEquiv.mul_apply]
    have hσ := galois_sqrtSep_ne_zero d hd h2 σ
    have hστ := galois_sqrtSep_ne_zero d hd h2 (σ * τ)
    rw [AlgEquiv.mul_apply] at hστ
    field_simp

/-- If `d` is not a square in `F`, the Kummer cocycle takes the value `-1`: it is not the trivial
cocycle. -/
theorem kummerCocycle_exists_eq_neg_one (hsq : ¬ IsSquare d) :
    ∃ σ : GalAbs F, muTwoVal ((kummerCocycle d hd h2).toFun σ) = -1 := by
  have hmove : ∃ σ : GalAbs F, σ (sqrtSep d h2) ≠ sqrtSep d h2 := by
    by_contra h
    push Not at h
    obtain ⟨q, hq⟩ := exists_algebraMap_of_fixed (sqrtSep d h2) h
    apply hsq
    refine ⟨q, (algebraMap F (SeparableClosure F)).injective ?_⟩
    rw [map_mul, hq, ← sq, sqrtSep_sq]
  obtain ⟨σ, hσ⟩ := hmove
  refine ⟨σ, ?_⟩
  have hsq' : (σ (sqrtSep d h2) - sqrtSep d h2) * (σ (sqrtSep d h2) + sqrtSep d h2) = 0 := by
    have := galois_sqrtSep_sq d h2 σ
    linear_combination this - sqrtSep_sq d h2
  have hneg : σ (sqrtSep d h2) = -sqrtSep d h2 := by
    rcases mul_eq_zero.mp hsq' with h | h
    · exact absurd (sub_eq_zero.mp h) hσ
    · exact eq_neg_of_add_eq_zero_left h
  change muTwoVal (kummerFun d hd h2 σ) = -1
  rw [muTwoVal_kummerFun, hneg, inv_neg, mul_neg, mul_inv_cancel₀ (sqrtSep_ne_zero d hd h2)]

/-- The Kummer cocycle `σ ↦ √2 / σ(√2) ∈ μ₂(ℚˢ)` of the quadratic `μ₂`-torsor `Spec ℚ(√2)` over
`ℚ` (its class in `H¹(ℚ, μ₂) = ℚˣ/ℚˣ²` is that of `2`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §I.2,
unnumbered, p. 8 (`G`-torsors on `Spec E` as continuous Galois `1`-cocycles in `G(Eˢ)`).
Catalogue: nt-con-groupoid-of-g-torsors-on-spec-e. -/
def kummerCocycleSqrtTwo : AlgebraicGroup.GaloisCocycle (muTwoFunctor ℚ) :=
  kummerCocycle (2 : ℚ) two_ne_zero two_ne_zero

/-- The Kummer cocycle of `ℚ(√2)` is not the trivial cocycle: it takes the value `-1`. -/
theorem kummerCocycleSqrtTwo_exists_eq_neg_one :
    ∃ σ : GalAbs ℚ, muTwoVal (kummerCocycleSqrtTwo.toFun σ) = -1 :=
  kummerCocycle_exists_eq_neg_one (2 : ℚ) two_ne_zero two_ne_zero (by norm_num)

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.GIsocrystal
