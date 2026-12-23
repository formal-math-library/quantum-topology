import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.TwistMul

/-!
# Functionals on the line of a twist

## Main definitions

* `Supermanifold.OddFamily.pairingOperator`: the pairing of sections of the twist with a fixed even
  one.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.OddFamily

variable {S T : Supermanifold.{u}} {Y : OddFamily S} {U V : Opens S.space} {n : ℤ} {k : ℕ}
  (hY : IsProperMap Y.proj.toContinuousMap)

/-- The pairing of the sections of the twist with a fixed even section. -/
def pairingOperator {v : Y.TwistSection n} (hv : v.parity = v) :
    ModuleSheaf.Operator (Y.twistSheaf n hY) (functionsSheaf S) :=
  let p (U : Opens S.space) (x : (Y.twistSheaf n hY).sections U) : S.functions U :=
    (Y.twistEquiv n hY U x).pairing hY (v.restrict le_top)
  have hp {U x} {a : S.functions U} (h : ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k)
      (hφ : φ.IsOver U), φ.base.pullTo hφ a = (Y.twistEquiv n hY U x).coeff φ hφ * v.coeff φ) :
      p U x = a :=
    eq_of_pullTo_eq hY fun φ hφ => (TwistSection.pullTo_pairing hY _ _ φ hφ).trans (h φ hφ).symm
  let l (U : Opens S.space) : (Y.twistSheaf n hY).sections U →ₗ[S.functions U] S.functions U :=
    { toFun := p U
      map_add' := fun x y => hp fun φ hφ => by
        refine (map_add (φ.base.pullTo hφ).toAlgHom _ _).trans ?_
        refine (congrArg₂ (· + ·) (TwistSection.pullTo_pairing hY _ _ φ hφ)
          (TwistSection.pullTo_pairing hY _ _ φ hφ)).trans ?_
        rw [map_add]
        exact (add_mul _ _ _).symm
      map_smul' := fun a x => hp fun φ hφ => by
        refine (map_mul (φ.base.pullTo hφ).toAlgHom _ _).trans ?_
        refine (congrArg (_ * ·) (TwistSection.pullTo_pairing hY _ _ φ hφ)).trans ?_
        rw [map_smul]
        exact (mul_assoc _ _ _).symm }
  have hn {U V : Opens S.space} (h : U ≤ V) (x) :
      l U ((Y.twistSheaf n hY).restrict h x) = S.restrict h (l V x) := hp fun φ hφ => by
    rw [twistEquiv_restrict]
    exact (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r (p V x))
      (φ.base.pullTo_comp_restrict hφ h)).trans (TwistSection.pullTo_pairing hY _ _ φ _)
  { app := fun U => (l U).restrictScalars ℝ
    continuous := (hasBases_twistSheaf hY n).continuous_semilinear (f := .id S)
      (W := functionsSheaf S) (fun U => (l U).toAddMonoidHom) hn fun U => (l U).map_smul
    natural := hn
    map_smul := fun U => (l U).map_smul
    map_parity := fun U x => hp fun {T k} φ hφ => by
      refine ((φ.base.pullTo hφ).map_parity _).trans ((congrArg (T.functions ⊤).parity
        (TwistSection.pullTo_pairing hY _ _ φ hφ)).trans ?_)
      have h : (-1) ^ (n.natAbs * k) * (T.functions ⊤).parity (v.coeff φ) = v.coeff φ :=
        congrArg (fun v : Y.TwistSection n => v.coeff φ) hv
      rw [twistEquiv_parity, map_mul]
      refine Eq.symm ((congrArg (_ * ·) h.symm).trans
        ((((Commute.neg_one_right _).pow_right _).mul_mul_mul_comm _ _).trans ?_))
      rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
      rfl }

theorem pullTo_pairingOperator {v : Y.TwistSection n} (hv : v.parity = v)
    (x : (Y.twistSheaf n hY).sections U) (φ : Y.Frame T k) (h : φ.IsOver U) :
    φ.base.pullTo h (show S.functions U from (pairingOperator hY hv).app U x) =
      (Y.twistEquiv n hY U x).coeff φ h * v.coeff φ :=
  TwistSection.pullTo_pairing hY _ _ φ h

/-- The pairing is natural in the family. -/
theorem pairingOperator_twistMap {S' : Supermanifold.{u}} {Y' : OddFamily S'} {f : Hom S' S}
    (hY' : IsProperMap Y'.proj.toContinuousMap) {h : Isometry f Y' Y} (hh : h.IsFibrewise)
    {v : Y.TwistSection n} {v' : Y'.TwistSection n} (h₀ : v.parity = v) (h₀' : v'.parity = v')
    (hv : ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y'.Frame T k), v'.coeff φ = v.coeff (hh.frame φ))
    (x : (Y.twistSheaf n hY).sections U) :
    (pairingOperator hY' h₀').app _ ((h.twistMap hY' hY n hh).app U x) =
      f.pullback U (show S.functions U from (pairingOperator hY h₀).app U x) :=
  eq_of_pullTo_eq hY' fun φ hφ => (pullTo_pairingOperator hY' h₀' _ φ hφ).trans <|
    (congrArg₂ (· * ·) (twistEquiv_twistMap hY' hY n h hh U x φ (hh.frame φ) ⟨rfl, fun _ => rfl⟩
      hφ hφ) (hv φ)).trans (pullTo_pairingOperator hY h₀ x (hh.frame φ) hφ).symm

theorem iterate_parity_mul {A : SuperCommAlgebra.{u}} {m : ℕ} {a : A}
    (ha : (-1) ^ m * A.parity a = a) (b : A) : A.parity^[m] b * a = a * b := by
  have hp : Function.Involutive A.parity := A.parity_parity
  rcases m.even_or_odd with hm | hm
  · rw [hm.neg_one_pow, one_mul] at ha
    rw [hp.iterate_even hm]
    exact (A.even_comm a b ha).symm
  · rw [hm.neg_one_pow, neg_one_mul, neg_eq_iff_eq_neg] at ha
    rw [hp.iterate_odd hm]
    exact (A.odd_comm a b ha).symm

variable {Y₁ Y₂ : OddFamily S} (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
  (hY₂ : IsProperMap Y₂.proj.toContinuousMap) {i₁ : Isometry (.id S) Y₁ Y}
  {i₂ : Isometry (.id S) Y₂ Y}

/-- The pairing on a disjoint union is the product of those on the parts. -/
theorem pairingOperator_twistMul
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    {v₁ : Y₁.TwistSection n} {v₂ : Y₂.TwistSection n} {v : Y.TwistSection n} (h₁ : v₁.parity = v₁)
    (h₂ : v₂.parity = v₂) (h₀ : v.parity = v)
    (hv : ∀ {T : Supermanifold.{u}} {k₁ k₂ : ℕ} (φ₁ : Y₁.Frame T k₁) (φ₂ : Y₂.Frame T k₂)
      (φ : Y.Frame T (k₁ + k₂)), φ₁.IsImage i₁ (Fin.castAdd k₂) φ →
        φ₂.IsImage i₂ (Fin.natAdd k₁) φ → v.coeff φ = v₁.coeff φ₁ * v₂.coeff φ₂)
    (x : (Y₁.twistSheaf n hY₁).sections U) (y : (Y₂.twistSheaf n hY₂).sections U) :
    (pairingOperator hY h₀).app U ((twistMul hY hY₁ hY₂ n i₁ i₂ h).app U x y) =
      (show S.functions U from (pairingOperator hY₁ h₁).app U x) *
        (show S.functions U from (pairingOperator hY₂ h₂).app U y) := by
  refine (TwistSection.bijective_ofFunction (n := 0) Even.zero hY).1 (TwistSection.ext_of_union hY₁
    hY₂ h fun {T k₁ k₂} φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂ => ?_)
  refine (pullTo_pairingOperator hY h₀ _ φ hU).trans (Eq.trans ?_
    (map_mul (φ.base.pullTo hU).toAlgHom _ _).symm)
  have hb {k' : ℕ} {Y' : OddFamily S} {i : Isometry (.id S) Y' Y} {φ' : Y'.Frame T k'}
      {e : Fin k' → Fin (k₁ + k₂)} (h : φ'.IsImage i e φ) (h' : φ'.IsOver U) (a : S.functions U) :
      φ.base.pullTo hU a = φ'.base.pullTo h' a :=
    congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) (Hom.pullTo_congr h.1 _ _)
  refine Eq.trans ?_ (congrArg₂ (· * ·) ((hb e₁ hU₁ _).trans (pullTo_pairingOperator hY₁ h₁ x φ₁
    hU₁)) ((hb e₂ hU₂ _).trans (pullTo_pairingOperator hY₂ h₂ y φ₂ hU₂))).symm
  rw [isProduct_twistMul hY hY₁ hY₂ n h x y φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂, hv φ₁ φ₂ φ e₁ e₂]
  have hp : (-1) ^ (n.natAbs * k₁) * (T.functions ⊤).parity (v₁.coeff φ₁) = v₁.coeff φ₁ :=
    congrArg (fun v : Y₁.TwistSection n => v.coeff φ₁) h₁
  rw [mul_assoc, ← mul_assoc _ (v₁.coeff φ₁), iterate_parity_mul hp, mul_assoc, mul_assoc]

theorem pairingOperator_twistOne (h : IsEmpty Y.total.space) {v : Y.TwistSection n}
    (h₀ : v.parity = v) (hv : ∀ {T : Supermanifold.{u}} (φ : Y.Frame T 0), v.coeff φ = 1) :
    (pairingOperator hY h₀).app ⊤ (Y.twistOne n hY h) = (1 : S.functions ⊤) :=
  eq_of_pullTo_eq hY fun {T k} φ hφ => by
    refine (pullTo_pairingOperator hY h₀ _ φ hφ).trans
      ((congrArg₂ (· * ·) (coeff_twistOne hY n h φ) ?_).trans ((one_mul 1).trans
        (map_one (φ.base.pullTo hφ).toAlgHom).symm))
    refine eq_of_onGlobal_incl fun t => ⟨⊤, trivial, congrArg _ ?_⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_not_pos fun hk =>
      h.false ((φ.map ⟨0, hk⟩).map.toContinuousMap t)
    exact hv φ

end Supermanifold.OddFamily

end
