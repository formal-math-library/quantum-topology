/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.PushInvariants
import Canon.Lemmas.OblomkovRozansky.SliceExactness
import Canon.OblomkovRozansky.Closure

/-!
# Cochains twisted by a character of the Borel subgroup

On a space with an action of `B` the cochains on which the torus acts by the restriction of a
character of `B` are preserved by the Chevalley–Eilenberg differential and by restriction along
equivariant maps, and a twisted boundary is the boundary of a twisted cochain.

## Main definitions

* `OblomkovRozansky.borelCharacter`: the character of `B` with given exponents.
* `OblomkovRozansky.IsTwisted`: the twisted cochains.

## Main results

* `OblomkovRozansky.exists_isTwisted_ce_eq`.
* `OblomkovRozansky.ce_comp`: restriction commutes with the differential.
* `OblomkovRozansky.ce_single_empty`: the constant part of a cocycle is one.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The character `b ↦ ∏ b_ii ^ c_i`. -/
def borelCharacter (c : Fin n → ℤ) : borelSubgroup n →* ℂˣ :=
  ∏ i, (zpowGroupHom (c i)).comp (borelEntry i)

theorem borelCharacter_apply (c : Fin n → ℤ) (b : borelSubgroup n) :
    (borelCharacter c b : ℂ) = ∏ i, (b : GL (Fin n) ℂ).val i i ^ c i := by
  simp [borelCharacter, borelEntry, MonoidHom.finsetProd_apply]

theorem borelCharacter_borelTransvection (c : Fin n → ℤ) (i k : Fin n) (h : i < k) (t : ℂ) :
    borelCharacter c (borelTransvection i k h t) = 1 := by
  refine Units.ext ?_
  rw [borelCharacter_apply, Units.val_one]
  refine Finset.prod_eq_one fun l _ => ?_
  rw [coe_borelTransvection, transvection, Matrix.add_apply, one_apply_eq,
    Matrix.single_apply_of_ne, add_zero, _root_.one_zpow]
  exact fun e => h.ne (e.1.trans e.2.symm)

/-- The diagonal torus of a single copy. -/
def singleTorus (n : ℕ) : (Fin n → ℂˣ) →* ScaledTorus n 1 where
  toFun t := (fun _ => t, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (one_mul _).symm

variable (c : Fin n → ℤ) {S S' : BorelSpace Unit unitFunctions n 1}

/-- The torus acts on the cochain as the character twists it. -/
def IsTwisted (x : Finset (Root n 1) → S.Point → ℂ) : Prop :=
  ∀ T (t : Fin n → ℂˣ) (z : S.Point),
    (monomialWeight Unit T ((1 : Unit), singleTorus n t) : ℂ) *
        x T ((((), fun _ => borelDiag t, 1) : EquivGroup Unit n 1)⁻¹ • z) =
      ((borelCharacter c (borelDiag t))⁻¹ : ℂˣ) * x T z

variable {c}

theorem isTwisted_iff_mem_weightVectors {x : S.cochains ℂ} :
    IsTwisted c x.1 ↔
      x ∈ weightVectors ((cochainAction S (1 : Representation ℂ (EquivGroup Unit n 1) ℂ)).comp
        (singleTorus n)) (toCharacter ((borelCharacter c).comp borelDiag)⁻¹) := by
  refine ⟨fun h t => Subtype.ext (funext fun T => funext fun z => h T t z), fun h T t z => ?_⟩
  exact congrFun (congrFun (congrArg Subtype.val (h t)) T) z

theorem IsTwisted.sub {x y : Finset (Root n 1) → S.Point → ℂ} (hx : IsTwisted c x)
    (hy : IsTwisted c y) : IsTwisted c (x - y) := fun T t z => by
  simp only [Pi.sub_apply, mul_sub, hx T t z, hy T t z]

/-- In degree zero a twisted function is semi-invariant for the torus. -/
theorem IsTwisted.apply_empty {x : Finset (Root n 1) → S.Point → ℂ} (hx : IsTwisted c x)
    (t : Fin n → ℂˣ) (z : S.Point) :
    x ∅ ((((), fun _ => borelDiag t, 1) : EquivGroup Unit n 1) • z) =
      (borelCharacter c (borelDiag t) : ℂ) * x ∅ z := by
  have h := hx ∅ t ((((), fun _ => borelDiag t, 1) : EquivGroup Unit n 1) • z)
  rw [inv_smul_smul] at h
  simp only [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_mul,
    Units.val_inv_eq_inv_val] at h
  rw [h, mul_inv_cancel_left₀ (Units.ne_zero _)]

/-- The torus commutes with the differential. -/
theorem ce_formsAction (t : Fin n → ℂˣ) {x : Finset (Root n 1) → S.Point → ℂ}
    (hx : x ∈ S.cochains ℂ) :
    S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ)
        (formsAction S (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) (singleTorus n t) x) =
      formsAction S (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) (singleTorus n t)
        (S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) x) := by
  rw [BorelSpace.formsAction_eq_formRep, BorelSpace.formsAction_eq_formRep, BorelSpace.ce,
    BorelSpace.ce, BorelSpace.ceOn_formRep _ isRationalRep_trivial _ hx]
  simp [singleTorus]

/-- A twisted boundary is the boundary of a twisted cochain. -/
theorem exists_isTwisted_ce_eq {x y : Finset (Root n 1) → S.Point → ℂ} (hx : IsTwisted c x)
    (hymem : ∀ T, y T ∈ S.ring)
    (hy : S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) y = x) :
    ∃ y' : Finset (Root n 1) → S.Point → ℂ, (∀ T, y' T ∈ S.ring) ∧ IsTwisted c y' ∧
      S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) y' = x := by
  let ρ := (cochainAction S (1 : Representation ℂ (EquivGroup Unit n 1) ℂ)).comp (singleTorus n)
  have hρ : ⨆ χ, weightVectors ρ χ = ⊤ :=
    iSup_weightVectors_comp (iSup_weightVectors_cochainAction isRationalRep_trivial) (singleTorus n)
  let d : S.cochains ℂ →ₗ[ℂ] S.cochains ℂ :=
    { toFun := fun m => ⟨S.ce 1 m.1, BorelSpace.ceOn_mem_cochains isRationalRep_trivial m.2⟩
      map_add' := fun m m' => Subtype.ext (BorelSpace.ceOn_add isRationalRep_trivial m.2 m'.2)
      map_smul' := fun r m => Subtype.ext (BorelSpace.ceOn_smul isRationalRep_trivial r m.2) }
  have hd : IntertwinesUpTo ρ ρ 1 d := fun t m => Subtype.ext <| by
    show formsAction S _ (singleTorus n t) (S.ce 1 m.1) = (1 : ℂ) • S.ce 1 _
    rw [one_smul]
    exact (ce_formsAction t m.2).symm
  set χ := toCharacter ((borelCharacter c).comp borelDiag)⁻¹
  let y₀ : S.cochains ℂ := ⟨y, fun T => regularMaps_complex.2 (hymem T)⟩
  let y' := weightProjection hρ χ y₀
  refine ⟨y'.1, fun T => regularMaps_complex.1 (y'.2 T),
    isTwisted_iff_mem_weightVectors.2 (weightProjection_mem hρ χ y₀), ?_⟩
  have h := hd.map_weightProjection (hρ := hρ) (hρ' := hρ) χ y₀
  have h1 : toCharacter (1 : (Fin n → ℂˣ) →* ℂˣ) * χ = χ := MonoidHom.ext fun t => by simp [χ]
  have hval : (d y₀).1 = x := hy
  have htw : IsTwisted c (d y₀).1 := by rw [hval]; exact hx
  have hmem : d y₀ ∈ weightVectors ρ χ := isTwisted_iff_mem_weightVectors.1 htw
  rw [h1, weightProjection_of_mem hρ hmem] at h
  exact (congrArg Subtype.val h).trans hval

/-! ### Restriction -/

variable (φ : S'.Point → S.Point) (hφ : ∀ (h : EquivGroup Unit n 1) z, φ (h • z) = h • φ z)
include hφ

theorem IsTwisted.comp {x : Finset (Root n 1) → S.Point → ℂ} (hx : IsTwisted c x) :
    IsTwisted c (S := S') (fun T z => x T (φ z)) := fun T t z => by
  simpa [hφ] using hx T t (φ z)

/-- Restriction along an equivariant map commutes with the infinitesimal action. -/
theorem lie_comp {f : S.Point → ℂ} (hf : f ∈ S.ring) (a : Root n 1) :
    S'.lie (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) a (fun z => f (φ z)) =
      fun z => S.lie (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) a f (φ z) := by
  refine Eq.trans ?_ (curveDeriv_linearMap (LinearMap.funLeft ℂ ℂ φ)
    (BorelSpace.curve_mem isRationalRep_trivial a (regularMaps_complex.2 hf)))
  rw [BorelSpace.lie]
  refine congrArg curveDeriv (funext fun t => funext fun z => ?_)
  simp [LinearMap.funLeft, hφ]

/-- Restriction along an equivariant map commutes with the differential. -/
theorem ce_comp {x : Finset (Root n 1) → S.Point → ℂ} (hx : ∀ T, x T ∈ S.ring) :
    S'.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) (fun T z => x T (φ z)) =
      fun T z => S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) x T (φ z) := by
  funext T z
  simp only [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, BorelSpace.lieForm,
    Finset.sum_apply, Pi.sub_apply, formsExt_apply, formsInt_apply, lie_comp φ hφ (hx _)]

omit hφ

/-- The part of degree zero of a cocycle is a cocycle. -/
theorem ce_single_empty {x : Finset (Root n 1) → S.Point → ℂ} (hx : ∀ T, x T ∈ S.ring)
    (hce : S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) x = 0) :
    S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) (Forms.single ∅ (x ∅)) = 0 := by
  classical
  let x' : Finset (Root n 1) → Subalgebra.toSubmodule S.ring := fun T => ⟨x T, hx T⟩
  let x₀ : Finset (Root n 1) → Subalgebra.toSubmodule S.ring := fun T =>
    if T = ∅ then x' ∅ else 0
  have hx₀ : (fun T => (x₀ T).1) = Forms.single ∅ (x ∅) := funext fun T => by
    by_cases hT : T = ∅
    · subst hT
      simp [x₀, x', Forms.single_apply_self]
    · simp [x₀, hT, Forms.single_apply_ne hT]
  have hdeg : ∀ T, T.card = 1 → ceMap (isRationalRep_translationRep S) (x' - x₀) T = 0 :=
    fun T hT => ceMap_eq_zero_of_card _ fun U hU => by
      have : U = ∅ := Finset.card_eq_zero.1 (by omega)
      subst this
      simp [x₀]
  funext T z
  rw [← hx₀, ← coe_ceMap_translationRep, Pi.zero_apply, Pi.zero_apply]
  by_cases hT : T.card = 1
  · have h := hdeg T hT
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
    rw [← h, coe_ceMap_translationRep]
    exact congrFun (congrFun hce T) z
  · rw [ceMap_eq_zero_of_card _ fun U hU => if_neg fun h => hT (by rw [← hU, h]; simp)]
    rfl

/-- A function of degree zero is a cocycle exactly when the infinitesimal action kills it. -/
theorem lie_eq_zero_of_ce_single_empty {f : S.Point → ℂ}
    (hce : S.ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) (Forms.single ∅ f) = 0)
    (a : Root n 1) : S.lie (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) a f = 0 := by
  classical
  funext z
  have h := congrFun (congrFun hce {a}) z
  simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.mem_univ, Finset.filter_true, Finset.sum_apply,
    Pi.sub_apply, BorelSpace.bracketForm, Forms.int_single, Finset.notMem_empty, if_false] at h
  rw [Finset.sum_eq_single a] at h
  · simpa [Forms.ext_apply, BorelSpace.lieForm, Forms.single_apply_self, Forms.shuffle] using h
  · intro b _ hb
    simp [Forms.ext_apply, hb]
  · simp

end OblomkovRozansky
