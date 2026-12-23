/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.RootModule
import Canon.Lemmas.OblomkovRozansky.TowerBottom.Coordinate
import Canon.Lemmas.OblomkovRozansky.TowerBottom.FormsSlice
import Canon.Lemmas.OblomkovRozansky.TowerBottom.TripleCover
import Canon.Lemmas.OblomkovRozansky.WeightedCechCover

/-!
# The pieces of the forms over the triples with further copies

Beside each monomial in the roots of the copies after the first, a Čech cochain of forms with a line
of coefficients over the triples with further copies is one of the functions of the triples with
forms in the roots of `B`.

## Main definitions

* `OblomkovRozansky.bottomModule`: the forms on a line with further copies.
* `OblomkovRozansky.pieceMap`: the piece of a cochain beside a monomial.

## Main results

* `OblomkovRozansky.pieceLocal_injective`, `OblomkovRozansky.exists_pieceLocal_eq`: the pieces
  determine a section, and any family of pieces is one of a section.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech MvPolynomial

namespace OblomkovRozansky

open FreeTriple

set_option synthInstance.maxHeartbeats 200000

variable {n l : ℕ}

/-- The cover of the triples with further copies. -/
abbrev bottomCover (n l : ℕ) : (frameTower n l []).CoverFamily (ChartIndex n) :=
  CoverFamily.pull (towerTriple []) (tripleCover n)

/-- The forms on a line over the triples with further copies. -/
abbrev bottomModule (C : RootCoefficients n (l + 1)) :
    WeightedModule (bottomCover n l).formsCharacter (formsDegree n (l + 1)) :=
  (C.baseChange (frameTower n l [])).formsModule (bottomCover n l)

/-- The values of a polynomial in the charts. -/
def bottomEval (n l : ℕ) : MvPolynomial (ChartIndex n) ℂ →ₐ[ℂ] functions n :=
  (bottomCover n l).evalRing

theorem bottomEval_indexProd (J : Finset (ChartIndex n)) :
    bottomEval n l (WeightedModule.indexProd J) = coverFunction J := by
  rw [WeightedModule.indexProd, map_prod]
  refine Finset.prod_congr rfl fun w _ => Subtype.ext (funext fun p => ?_)
  show ((bottomCover n l).eval (X w) : (frameTower n l []).Point → ℂ) p = _
  rw [CoverFamily.eval, aeval_X]
  rfl

theorem coverFunction_pow_bijective {P : PeriodicComplex n} (J : Finset (ChartIndex n)) (k : ℕ) :
    Function.Bijective fun y : Finset (Root n 1) → P.Local J => coverFunction J ^ k • y := by
  have hb : Function.Bijective fun x : P.Local J => coverFunction J ^ k • x :=
    (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (P.toLocal J)
      (⟨_, k, rfl⟩ : Submonoid.powers (coverFunction J)))
  exact Function.Bijective.piMap fun _ => hb

theorem isUnit_evaluated (J : Finset (ChartIndex n))
    (s : Submonoid.powers (WeightedModule.indexProd J)) :
    letI : Module (MvPolynomial (ChartIndex n) ℂ)
        (Finset (Root n 1) → (functionsComplex n).Local J) :=
      Module.compHom _ (bottomEval n l).toRingHom
    IsUnit (algebraMap (MvPolynomial (ChartIndex n) ℂ)
      (Module.End (MvPolynomial (ChartIndex n) ℂ)
        (Finset (Root n 1) → (functionsComplex n).Local J)) s) := by
  obtain ⟨_, k, rfl⟩ := s
  let := Module.compHom (Finset (Root n 1) → (functionsComplex n).Local J)
    (bottomEval n l).toRingHom
  refine (Module.End.isUnit_iff _).2 ?_
  show Function.Bijective fun y : Finset (Root n 1) → (functionsComplex n).Local J =>
    bottomEval n l (WeightedModule.indexProd J ^ k) • y
  rw [map_pow, bottomEval_indexProd]
  exact coverFunction_pow_bijective J k

variable {C : RootCoefficients n (l + 1)} (ι : C.carrier ≃ₗ[ℂ] ℂ)

/-- The piece of a form beside a monomial, in the sections over an intersection. -/
def pieceForm (z : Finset (Root n l)) (J : Finset (ChartIndex n)) :
    (bottomModule C).carrier →ₗ[ℂ] Finset (Root n 1) → (functionsComplex n).Local J where
  toFun m V := (functionsComplex n).toLocal J (lineCoordinate ι (m (Root.join 0 z V)))
  map_add' m m' := funext fun V => by
    show (functionsComplex n).toLocal J (lineCoordinate ι (m _ + m' _)) = _
    rw [map_add]
    exact map_add _ _ _
  map_smul' a m := funext fun V => by
    show (functionsComplex n).toLocal J (lineCoordinate ι (a • m _)) = _
    rw [map_smul]
    exact ((functionsComplex n).toLocal J).map_smul_of_tower a _

theorem pieceForm_smul (z : Finset (Root n l)) (J : Finset (ChartIndex n))
    (p : MvPolynomial (ChartIndex n) ℂ) (m : (bottomModule C).carrier) :
    pieceForm ι z J (p • m) = bottomEval n l p • pieceForm ι z J m := funext fun V => by
  show (functionsComplex n).toLocal J
    (lineCoordinate ι ((bottomCover n l).evalRing p • m (Root.join 0 z V))) = _
  rw [lineCoordinate_smul]
  exact ((functionsComplex n).toLocal J).map_smul (bottomEval n l p) _

/-- The forms on the sections as a module over the polynomials in the charts. -/
@[reducible] def evaluatedModule (n l : ℕ) (J : Finset (ChartIndex n)) :
    Module (MvPolynomial (ChartIndex n) ℂ) (Finset (Root n 1) → (functionsComplex n).Local J) :=
  Module.compHom _ (bottomEval n l).toRingHom

/-- The piece of a section beside a monomial. -/
def pieceLocal (z : Finset (Root n l)) (J : Finset (ChartIndex n)) :
    (bottomModule C).Local J →ₗ[ℂ] Finset (Root n 1) → (functionsComplex n).Local J :=
  letI := evaluatedModule n l J
  haveI : IsScalarTower ℂ (MvPolynomial (ChartIndex n) ℂ)
      (Finset (Root n 1) → (functionsComplex n).Local J) :=
    IsScalarTower.of_algebraMap_smul fun a y => by
      show bottomEval n l (algebraMap ℂ _ a) • y = a • y
      rw [AlgHom.commutes, algebraMap_smul]
  (IsLocalizedModule.lift (Submonoid.powers (WeightedModule.indexProd J))
    ((bottomModule C).toLocal J)
    { toFun := pieceForm ι z J
      map_add' := map_add _
      map_smul' := pieceForm_smul ι z J }
    (isUnit_evaluated J)).restrictScalars ℂ

theorem pieceLocal_toLocal (z : Finset (Root n l)) (J : Finset (ChartIndex n))
    (m : (bottomModule C).carrier) :
    pieceLocal ι z J ((bottomModule C).toLocal J m) = pieceForm ι z J m :=
  letI := evaluatedModule n l J
  IsLocalizedModule.lift_apply (Submonoid.powers (WeightedModule.indexProd J))
    ((bottomModule C).toLocal J)
    ({ toFun := pieceForm ι z J
       map_add' := map_add _
       map_smul' := pieceForm_smul ι z J } :
      (bottomModule C).carrier →ₗ[MvPolynomial (ChartIndex n) ℂ]
        Finset (Root n 1) → (functionsComplex n).Local J)
    (isUnit_evaluated J) m

theorem pieceLocal_smul (z : Finset (Root n l)) (J : Finset (ChartIndex n))
    (p : MvPolynomial (ChartIndex n) ℂ) (x : (bottomModule C).Local J) :
    pieceLocal ι z J (p • x) = bottomEval n l p • pieceLocal ι z J x :=
  letI := evaluatedModule n l J
  map_smul (IsLocalizedModule.lift (Submonoid.powers (WeightedModule.indexProd J))
    ((bottomModule C).toLocal J)
    ({ toFun := pieceForm ι z J
       map_add' := map_add _
       map_smul' := pieceForm_smul ι z J } :
      (bottomModule C).carrier →ₗ[MvPolynomial (ChartIndex n) ℂ]
        Finset (Root n 1) → (functionsComplex n).Local J)
    (isUnit_evaluated J)) p x

/-- The piece of a quotient by a power of the product of the charts. -/
theorem pow_smul_pieceLocal {J : Finset (ChartIndex n)} {k : ℕ} {x : (bottomModule C).Local J}
    {m : (bottomModule C).carrier}
    (hx : WeightedModule.indexProd J ^ k • x = (bottomModule C).toLocal J m)
    (z : Finset (Root n l)) :
    coverFunction J ^ k • pieceLocal ι z J x = pieceForm ι z J m := by
  rw [← pieceLocal_toLocal, ← hx, pieceLocal_smul, map_pow, bottomEval_indexProd]

/-- **The pieces determine a section.** -/
theorem pieceLocal_injective {J : Finset (ChartIndex n)} {x : (bottomModule C).Local J}
    (hx : ∀ z, pieceLocal ι z J x = 0) : x = 0 := by
  obtain ⟨k, m, hk⟩ := WeightedModule.exists_smul_pow_eq_toLocal (bottomModule C) x
  refine (bottomModule C).smul_pow_injective J k ?_
  show WeightedModule.indexProd J ^ k • x = WeightedModule.indexProd J ^ k • 0
  rw [smul_zero, hk]
  have h0 : ∀ U, ∃ j : ℕ, coverFunction J ^ j * lineCoordinate ι (m U) = (0 : functions n) :=
      fun U => by
    have h : (functionsComplex n).toLocal J (lineCoordinate ι (m U)) = 0 := by
      have h' := pow_smul_pieceLocal ι hk (Root.outerPart 0 U)
      rw [hx, smul_zero] at h'
      have h'' := congrFun h'.symm (Root.innerPart 0 U)
      rwa [show pieceForm ι (Root.outerPart 0 U) J m (Root.innerPart 0 U) =
        (functionsComplex n).toLocal J (lineCoordinate ι (m (Root.join 0 (Root.outerPart 0 U)
          (Root.innerPart 0 U)))) from rfl, Root.join_parts] at h''
    obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (coverFunction J)) _).1 h
    exact ⟨j, hj⟩
  choose j hj using h0
  refine (IsLocalizedModule.eq_zero_iff (Submonoid.powers (WeightedModule.indexProd J))
    ((bottomModule C).toLocal J)).2 ⟨⟨_, Finset.univ.sup j, rfl⟩, funext fun U => ?_⟩
  refine (lineCoordinate ι).injective ?_
  show lineCoordinate ι ((bottomCover n l).evalRing
    (WeightedModule.indexProd J ^ Finset.univ.sup j) • m U) = lineCoordinate ι 0
  rw [lineCoordinate_smul, map_zero]
  show bottomEval n l (WeightedModule.indexProd J ^ Finset.univ.sup j) *
    lineCoordinate ι (m U) = 0
  rw [map_pow, bottomEval_indexProd,
    ← Nat.add_sub_cancel' (Finset.le_sup (f := j) (Finset.mem_univ U)), pow_add, mul_comm
      (coverFunction J ^ j U), mul_assoc, hj, mul_zero]

/-- **Any family of pieces is one of a section.** -/
theorem exists_pieceLocal_eq {J : Finset (ChartIndex n)}
    (w : Finset (Root n l) → Finset (Root n 1) → (functionsComplex n).Local J) :
    ∃ x : (bottomModule C).Local J, ∀ z, pieceLocal ι z J x = w z := by
  choose g hg using fun U : Finset (Root n (l + 1)) =>
    IsLocalizedModule.surj (Submonoid.powers (coverFunction J)) ((functionsComplex n).toLocal J)
      (w (Root.outerPart 0 U) (Root.innerPart 0 U))
  have hp : ∀ U, ∃ k, coverFunction J ^ k = (g U).2 := fun U =>
    (Submonoid.mem_powers_iff _ _).1 (g U).2.2
  choose k hk using hp
  let K := Finset.univ.sup k
  let m : (bottomModule C).carrier := fun U =>
    (lineCoordinate ι).symm (coverFunction J ^ (K - k U) • (g U).1 : (functionsComplex n).carrier)
  obtain ⟨x, hx⟩ := (bottomModule C).exists_smul_pow_eq J K m
  refine ⟨x, fun z => (coverFunction_pow_bijective J K).1 ?_⟩
  show coverFunction J ^ K • pieceLocal ι z J x = coverFunction J ^ K • w z
  rw [pow_smul_pieceLocal ι hx]
  funext V
  show (functionsComplex n).toLocal J (lineCoordinate ι ((lineCoordinate ι).symm _)) = _
  refine (congrArg ((functionsComplex n).toLocal J) ((lineCoordinate ι).apply_symm_apply _)).trans
    ((((functionsComplex n).toLocal J).map_smul
    (coverFunction J ^ (K - k (Root.join 0 z V))) (g (Root.join 0 z V)).1).trans ?_)
  rw [← hg, Submonoid.smul_def, ← hk, smul_smul, ← pow_add,
    Nat.sub_add_cancel (Finset.le_sup (f := k) (Finset.mem_univ _)), Root.outerPart_join,
    Root.innerPart_join]
  rfl

/-- The piece of a cochain beside a monomial. -/
def pieceMap (z : Finset (Root n l)) :
    (bottomModule C).Cochain →ₗ[ℂ] (functionsComplex n).Cochain :=
  LinearMap.pi fun J => pieceLocal ι z J ∘ₗ LinearMap.proj J

theorem pieceMap_apply (z : Finset (Root n l)) (x : (bottomModule C).Cochain)
    (J : Finset (ChartIndex n)) : pieceMap ι z x J = pieceLocal ι z J (x J) :=
  rfl

end OblomkovRozansky
