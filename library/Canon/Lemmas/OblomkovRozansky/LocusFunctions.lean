import Canon.Lemmas.OblomkovRozansky.HyperDifferential
import Canon.Lemmas.OblomkovRozansky.QuotientSheaves
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The functions on an intersection of charts act on the sections

The regular functions on an intersection of charts of the free flag Hilbert scheme are the
localisation of the polynomial functions on all triples, so they act on the localised modules, and
the action of `B × T_sc` is semilinear over them.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {J : Finset (ChartIndex n)}

/-- The restriction of the polynomial functions to an intersection of charts. -/
instance : Algebra (functions n) (locusFunctions J) :=
  RingHom.toAlgebra
    { toFun := fun f => ⟨fun p => evalAt p.1 f, f, 0, fun p => by rw [pow_zero, mul_one]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

instance : IsScalarTower ℂ (functions n) (locusFunctions J) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem isUnit_algebraMap_coverFunction :
    IsUnit (algebraMap (functions n) (locusFunctions J) (coverFunction J)) :=
  IsUnit.of_mul_eq_one ⟨fun p => (evalAt p.1 (coverFunction J))⁻¹, 1, 1, fun p => by
    rw [pow_one, inv_mul_cancel₀ p.2, map_one]⟩
    (Subtype.ext (funext fun p => mul_inv_cancel₀ p.2))

/-- The functions on an intersection of charts are the localisation of the polynomial functions. -/
instance : IsLocalization (Submonoid.powers (coverFunction J)) (locusFunctions J) where
  map_units := fun ⟨s, hs⟩ => by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hs
    rw [map_pow]
    exact isUnit_algebraMap_coverFunction.pow k
  surj a := by
    obtain ⟨f, k, hf⟩ := a.2
    refine ⟨(f, ⟨_, pow_mem (Submonoid.mem_powers _) k⟩), Subtype.ext (funext fun p => ?_)⟩
    show a.1 p * evalAt p.1 (coverFunction J ^ k) = evalAt p.1 f
    rw [map_pow, hf]
  exists_of_eq {f g} h := ⟨⟨_, Submonoid.mem_powers _⟩, Subtype.ext (funext fun p => by
    show evalAt p (coverFunction J * f) = evalAt p (coverFunction J * g)
    rw [map_mul, map_mul]
    by_cases hp : evalAt p (coverFunction J) = 0
    · rw [hp, zero_mul, zero_mul]
    · exact congrArg _ (congrFun (congrArg Subtype.val h) (⟨p, hp⟩ : LocusPoint J)))⟩

variable (J) in
/-- The translates of the regular functions on an intersection of charts:
`(h a) p = a (h⁻¹ p)`. -/
def locusTranslate (h : EquivGroup Unit n 1) : locusFunctions J →ₐ[ℂ] locusFunctions J where
  toFun a := ⟨fun p => a.1 (h⁻¹ • p), comp_smul_mem_locusFunctions a.2 _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem locusTranslate_algebraMap (h : EquivGroup Unit n 1) (f : functions n) :
    locusTranslate J h (algebraMap (functions n) (locusFunctions J) f) =
      algebraMap (functions n) (locusFunctions J) (functionRep n h f) :=
  rfl

/-! ### The functions on the quotient among them -/

instance : Algebra (quotientFunctions J) (locusFunctions J) :=
  (Subalgebra.inclusion (S := quotientFunctions J) (T := locusFunctions J)
    fun _ ha => ha.1).toRingHom.toAlgebra

instance : IsScalarTower ℂ (quotientFunctions J) (locusFunctions J) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The part of an element of `B × T_sc` in `T_sc`. -/
abbrev toScaling : EquivGroup Unit n 1 →* EquivGroup Unit n 0 :=
  restrictHom Unit n (Fin.succAboveOrderEmb 0)

theorem scaling_toScaling_mul (h : EquivGroup Unit n 1) :
    scaling (toScaling h) * borelElement (h.2.1 0) = h := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [borelElement, extendHom]
  · simp [borelElement, extendHom, restrictHom]

/-- On the functions on the quotient only `T_sc` acts. -/
theorem locusTranslate_quotient (h : EquivGroup Unit n 1) (a : quotientFunctions J) :
    locusTranslate J h (algebraMap (quotientFunctions J) (locusFunctions J) a) =
      algebraMap (quotientFunctions J) (locusFunctions J) (quotientTranslate J (toScaling h) a) :=
  Subtype.ext <| funext fun p => by
    show a.1 (h⁻¹ • p) = a.1 (scaling (toScaling h)⁻¹ • p)
    conv_lhs => rw [← scaling_toScaling_mul h, mul_inv_rev, ← map_inv, ← map_inv,
      SemigroupAction.mul_smul, a.2.2]

namespace PeriodicComplex

variable (P : PeriodicComplex n)

instance : Module (locusFunctions J) (P.Local J) :=
  LocalizedModule.moduleOfIsLocalization

/-! Shortcuts, as the search for the actions is long without them. -/

instance : DistribMulAction (locusFunctions J) (P.Local J) :=
  Module.toDistribMulAction

instance : MulAction (locusFunctions J) (P.Local J) :=
  DistribMulAction.toMulAction

instance : SemigroupAction (locusFunctions J) (P.Local J) :=
  MulAction.toSemigroupAction

instance : SMul (locusFunctions J) (P.Local J) :=
  SemigroupAction.toSMul

instance : IsScalarTower (functions n) (locusFunctions J) (P.Local J) :=
  inferInstance

instance : IsScalarTower ℂ (locusFunctions J) (P.Local J) :=
  ⟨fun c a x => by
    rw [← algebraMap_smul (functions n) c a, smul_assoc, algebraMap_smul]⟩

variable {P}

/-- The action of `B × T_sc` is semilinear over the functions on the intersection of charts. -/
theorem localRep_locus_smul (h : EquivGroup Unit n 1) (a : locusFunctions J) (x : P.Local J) :
    P.localRep J h (a • x) = locusTranslate J h a • P.localRep J h x := by
  obtain ⟨⟨f, s⟩, hf⟩ := IsLocalization.surj (Submonoid.powers (coverFunction J)) a
  apply P.smul_translate_cancel J h s
  rw [← localRep_smul, ← algebraMap_smul (locusFunctions J) (s : functions n) (a • x), smul_smul,
    mul_comm, hf, algebraMap_smul, localRep_smul,
    ← algebraMap_smul (locusFunctions J) (functionRep n h (s : functions n)), smul_smul,
    ← locusTranslate_algebraMap, mul_comm, ← map_mul, hf, locusTranslate_algebraMap,
    algebraMap_smul]

end PeriodicComplex

end OblomkovRozansky
