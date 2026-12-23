import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LevelDelay
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TwistMaps

/-!
# Division by powers

In the sheaf that belongs to the system with the value `R` at every level and multiplication by `r`
as transition maps, the restriction from the charts of the next level is divisible by `r`.

## Main definitions and results

* `WebsterWilliamson.powerDivision`: the quotient of the restriction by `r`.
* `WebsterWilliamson.transition_powerSystem`: the restriction is `r` times the quotient.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

theorem powerSystem_map_of_le {R : Type} [CommRing R] (r : R) {m n : ℕ} (h : m ≤ n) :
    (powerSystem r).map (homOfLE h).op = r ^ (n - m) • 𝟙 (.of R R) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    exact ((powerSystem r).map_id (op m)).trans ((one_smul R (𝟙 (ModuleCat.of R R))).symm.trans
      (congrArg (· • 𝟙 (ModuleCat.of R R)) (pow_zero r).symm))
  | succ d ih =>
    have h₁ := (powerSystem r).map_comp (homOfLE (m + d).le_succ).op (homOfLE (m.le_add_right d)).op
    have h₂ : (r • 𝟙 (ModuleCat.of R R)) ≫ (r ^ d • 𝟙 (ModuleCat.of R R)) = r ^ (d + 1) • 𝟙 _ := by
      rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']
    exact h₁.trans
      ((congrArg₂ (· ≫ ·) (powerSystem_map r (m + d)) (ih (m.le_add_right d))).trans h₂)

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (r : R) (u : Rˣ) (Z : Set (SemiInvariant S))

theorem valueMap_powerSystem {p q : Chart S F} (f : p ⟶ q) (x : (powerSystem r).obj (op q.level)) :
    valueMap (powerSystem r) (scalarAut _ u) f x =
      ((u ^ f.power : Rˣ).1 * r ^ (q.level - p.level)) • (show R from x) := by
  refine (valueMap_scalarAut u f x).trans ?_
  have h := congr($(powerSystem_map_of_le r f.level_le) x)
  exact (congrArg ((u ^ f.power : Rˣ).1 • ·) h).trans (smul_smul ..)

theorem valueMap_levelMap_powerSystem {p q : Chart S F} (f : p ⟶ q) (x : R) :
    valueMap (powerSystem r) (scalarAut _ u) (Chart.levelMap f (Nat.succ_le_succ f.level_le)) x =
      valueMap (powerSystem r) (scalarAut _ u) f x := by
  refine (valueMap_powerSystem r u (Chart.levelMap f (Nat.succ_le_succ f.level_le)) x).trans
    (Eq.trans ?_ (valueMap_powerSystem r u f x).symm)
  rw [Chart.power_levelMap]
  exact congrArg (fun n ↦ ((u ^ f.power : Rˣ).1 * r ^ n) • x) (Nat.succ_sub_succ ..)

theorem locusMap_levelMap {p q : Chart S F} (f : p ⟶ q) {m n : ℕ} (h : m ≤ n) (P : p.locus Z) :
    Chart.locusMap Z (Chart.levelMap f h) P = Chart.locusMap Z f P :=
  Subtype.ext (congrArg (fun a : q.ring →ₐ[k] p.ring ↦ P.1.comap a.toRingHom)
    (Chart.algHom_levelMap f h))

theorem locusMap_raise {p : Chart S F} (P : p.locus Z) :
    Chart.locusMap Z (p.raise p.level.le_succ) P = P :=
  locusMap_levelMap Z (𝟙 p) p.level.le_succ P

theorem valueMap_raise_powerSystem (p : Chart S F) (x : R) :
    valueMap (powerSystem r) (scalarAut _ u) (p.raise p.level.le_succ) x = r • x := by
  refine (valueMap_powerSystem r u (p.raise p.level.le_succ) x).trans (congrArg (· • x) ?_)
  have h : (p.raise p.level.le_succ).power = 0 := Chart.power_levelMap (𝟙 p) p.level.le_succ
  have h' : (p.atLevel (p.level + 1)).level - p.level = 1 := Nat.add_sub_cancel_left ..
  rw [h, h', zpow_zero, Units.val_one, one_mul, pow_one]

/-- The quotient of the restriction from the charts of the next level by `r`. -/
def powerDivision : ((nextLevel S F).sheafPushforwardContinuous _ _ _).obj
    (locallyConstantSheaf F (powerSystem r) (scalarAut _ u) Z) ⟶
      locallyConstantSheaf F (powerSystem r) (scalarAut _ u) Z :=
  ObjectProperty.homMk
    { app p := ModuleCat.ofHom (LinearMap.id : LocallyConstant (p.unop.locus Z) R →ₗ[R] _)
      naturality p _ f := ModuleCat.hom_ext (LinearMap.ext
        fun (s : LocallyConstant (p.unop.locus Z) R) ↦ LocallyConstant.ext fun P ↦
          (valueMap_levelMap_powerSystem r u f.unop _).trans
            (congrArg (fun Q ↦ valueMap (powerSystem r) (scalarAut _ u) f.unop (s Q))
              (locusMap_levelMap Z f.unop (Nat.succ_le_succ f.unop.level_le) P))) }

theorem transition_powerSystem : transition (toNextLevel S F)
    (locallyConstantSheaf F (powerSystem r) (scalarAut _ u) Z) = r • powerDivision r u Z :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext
    fun (s : LocallyConstant (p.unop.locus Z) R) ↦ LocallyConstant.ext fun P ↦
      (valueMap_raise_powerSystem r u p.unop _).trans
        (congrArg (fun Q ↦ r • s Q) (locusMap_raise Z P)))))

end WebsterWilliamson
