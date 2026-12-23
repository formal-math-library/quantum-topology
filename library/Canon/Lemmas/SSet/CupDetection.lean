import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.SSet.StableRange

/-!
# Products with a class of degree one detect the cohomology of the cocycles

Let `R` be a commutative ring and `A` an `R`-module.  The product of the tautological classes of
degrees `1` and `n` is a map `K(A, n) × K(R, 1) ⟶ K(A, n + 1)`.  It detects the cohomology of
`K(A, n + 1)` in the degrees up to `2 n + 1`, since the structure map of the Eilenberg–MacLane
spectrum factors through it.

## Main definitions and results

* `SSet.cocycleSpace.cupMap R A n`: the map `K(A, n) × K(R, 1) ⟶ K(A, n + 1)`.
* `SSet.cocycleSpace.exists_coboundary_eq_of_cupMap`: a cocycle of degree `m + 1 ≤ 2 n + 1` whose
  pullback along it is a coboundary is a coboundary.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite AlgebraicTopology

namespace SSet.cocycleSpace

section Maps

variable (R : Type) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A] (n : ℕ)

/-- The cup product of the tautological classes of degrees `1` and `n`. -/
def cupGen : (cocycleSpace A n ⊗ cocycleSpace (ULift.{u} R) 1 : SSet.{u}) _⦋n + 1⦌ → A :=
  cochainCupAux (LinearMap.lsmul R A) 1 n (n + 1) (fun p => (gen p.2).down) fun p => gen p.1

/-- The cup product of the tautological classes is a cocycle. -/
theorem coboundary_cupGen : coboundary (cupGen R A n) = 0 := by
  let X : SSet.{u} := cocycleSpace A n ⊗ cocycleSpace (ULift.{u} R) 1
  have h₁ : (fun t : X _⦋1 + 1⦌ => ∑ i : Fin (1 + 2), (-1 : ℤ) ^ (i : ℕ) •
      (gen (X.δ i t).2).down) = 0 := funext fun t => by
    refine Eq.trans ?_ (congrArg AddEquiv.ulift
      (congrFun (coboundary_gen (A := ULift.{u} R) (n := 1)) t.2))
    rw [coboundary, _root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul AddEquiv.ulift _ _).symm
  have h₂ : (fun t : X _⦋n + 1⦌ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • gen (X.δ i t).1) = 0 :=
    funext fun t => congrFun (coboundary_gen (A := A) (n := n)) t.1
  have key (N : ℕ) (h : 1 + n = N) : coboundary (X := X) (cochainCupAux (LinearMap.lsmul R A) 1 n N
      (fun p => (gen p.2).down) fun p => gen p.1) = 0 := by
    subst h
    funext s
    refine (cochainCupAux_leibniz _ 1 n _ _ s).trans ?_
    rw [h₁, h₂]
    simp
  exact key _ (add_comm _ _)

/-- The map that classifies the cup product of the tautological classes. -/
def cupMap : cocycleSpace A n ⊗ cocycleSpace (ULift.{u} R) 1 ⟶ cocycleSpace A (n + 1) :=
  lift (cupGen R A n) (coboundary_cupGen R A n)

/-- The class of `cupMap` is the cup product of the tautological classes. -/
theorem pullCochain_cupMap : pullCochain (cupMap R A n) gen =
    cochainCupAux (S := cocycleSpace A n ⊗ cocycleSpace (ULift.{u} R) 1) (LinearMap.lsmul R A)
      1 n (n + 1) (fun p => (gen p.2).down) fun p => gen p.1 :=
  pullCochain_lift _ _

/-- The cochain of the interval that is `1` at the end `1` and `0` at the end `0`. -/
def endCochain : (Δ[1] : SSet.{u}) _⦋0⦌ → ULift.{u} R := fun τ => if τ 0 = 1 then 1 else 0

/-- The interval as a loop in `K(R, 1)`, with the class `1`. -/
def loopMap : Δ[1] ⟶ cocycleSpace (ULift.{u} R) 1 :=
  lift (coboundary (endCochain R)) (coboundary_coboundary _)

end Maps

variable (R : Type) [CommRing R]

/-- The class of the loop on an edge of the interval. -/
theorem gen_loopMap (τ : (Δ[1] : SSet.{u}) _⦋1⦌) : (gen ((loopMap R).app _ τ)).down =
    (if τ 1 = 1 then 1 else 0) - if τ 0 = 1 then 1 else 0 := by
  have h := congrFun (pullCochain_lift (coboundary (endCochain.{u} R)) (coboundary_coboundary _)) τ
  rw [coboundary, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_one_smul, ← sub_eq_add_neg] at h
  refine (congrArg ULift.down h).trans ?_
  change (if τ 1 = 1 then (1 : ULift.{u} R) else 0).down -
    (if τ 0 = 1 then (1 : ULift.{u} R) else 0).down = _
  congr 1 <;> split_ifs <;> rfl

/-- The loop is closed. -/
theorem ι₀_whiskerLeft_loopMap (Y : SSet.{u}) : ι₀ ≫ Y ◁ loopMap R = ι₁ ≫ Y ◁ loopMap R := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [Category.assoc, Category.assoc, whiskerLeft_snd]
  refine hom_ext (funext fun y => ULift.down_injective ?_)
  change (gen ((loopMap R).app _ (ι₀.app _ y).2)).down =
    (gen ((loopMap R).app _ (ι₁.app _ y).2)).down
  rw [gen_loopMap, gen_loopMap]
  simp

variable {A : Type u} [AddCommGroup A]

/-- The cone of a cochain, on a simplex of the cylinder whose first vertex lies over the end `1`,
is the cochain, and it is zero on the others. -/
theorem coneCochain_eq_ite {X : SSet.{u}} {m : ℕ} (e : X _⦋m⦌ → A)
    (p : (X ⊗ Δ[1] : SSet.{u}) _⦋m⦌) : coneCochain e p = if p.2 0 = 1 then e p.1 else 0 :=
  if_congr ⟨fun h => h 0, fun h i => le_antisymm (Fin.le_last _)
    (h.symm.le.trans (stdSimplex.monotone_apply p.2 (Fin.zero_le i)))⟩ rfl rfl

variable [Module R A] (n : ℕ)

/-- The structure map of the Eilenberg–MacLane spectrum is the product with the loop. -/
theorem whiskerLeft_loopMap_cupMap : cocycleSpace A n ◁ loopMap R ≫ cupMap R A n = σ A n := by
  refine hom_ext ?_
  rw [pullCochain_comp, cupMap, pullCochain_lift, pullCochain_σ]
  funext p
  have hb : (cocycleSpace A n).map (backFace n (n + 1)).op p.1 = (cocycleSpace A n).δ 0 p.1 := by
    refine congrArg (fun θ => (cocycleSpace A n).map (Quiver.Hom.op θ) p.1)
      (simplexHom_ext_val _ (SimplexCategory.δ 0) fun i => ?_)
    rw [backFace_val]
    change n + 1 - (n - i.val) = (Fin.succAbove 0 i).val
    rw [Fin.succAbove_zero, Fin.val_succ]
    have := i.2
    change i.val < n + 1 at this
    omega
  have hL : pullCochain (cocycleSpace A n ◁ loopMap R) (cupGen R A n) p =
      ((if p.2 1 = 1 then 1 else 0) - if p.2 0 = 1 then 1 else 0 : R) •
        gen ((cocycleSpace A n).δ 0 p.1) := by
    have e : (gen ((cocycleSpace (ULift.{u} R) 1).map (frontFace 1 (n + 1)).op
        ((loopMap R).app _ p.2))).down =
          (if p.2 1 = 1 then 1 else 0) - if p.2 0 = 1 then 1 else 0 := by
      rw [← NatTrans.naturality_apply, gen_loopMap]
      have h1 : ((Δ[1] : SSet.{u}).map (frontFace 1 (n + 1)).op p.2) 1 = p.2 1 :=
        congrArg p.2 (Fin.ext (by
          change min 1 (n + 1) = 1 % (n + 1 + 1)
          rw [Nat.mod_eq_of_lt (by omega)]
          omega))
      rw [h1]
      rfl
    rw [← hb, ← e]
    rfl
  have h₀ : coneCochain gen ((cocycleSpace A n ⊗ Δ[1] : SSet.{u}).δ 0 p) =
      if p.2 1 = 1 then gen ((cocycleSpace A n).δ 0 p.1) else 0 := coneCochain_eq_ite _ _
  have hs (j : Fin (n + 1)) : coneCochain gen ((cocycleSpace A n ⊗ Δ[1] : SSet.{u}).δ j.succ p) =
      if p.2 0 = 1 then gen ((cocycleSpace A n).δ j.succ p.1) else 0 := coneCochain_eq_ite _ _
  have h := congrFun (coboundary_gen (A := A) (n := n)) p.1
  rw [coboundary, Fin.sum_univ_succ] at h ⊢
  rw [hL, h₀]
  simp only [hs]
  by_cases h0 : p.2 0 = 1
  · have h1 : p.2 1 = 1 := le_antisymm (Fin.le_last _)
      (h0.symm.le.trans (stdSimplex.monotone_apply p.2 (Fin.zero_le 1)))
    simp only [h0, h1, if_true]
    rw [h]
    simp
  · by_cases h1 : p.2 1 = 1 <;> simp [h0, h1]

variable {R n} {M : Type u} [AddCommGroup M]

/-- **Products with a class of degree one detect the cohomology of `K(A, n + 1)` in the stable
range**: if the pullback of a cocycle of degree `m + 1 ≤ 2 n + 1` along `cupMap` is a coboundary,
then the cocycle is a coboundary. -/
theorem exists_coboundary_eq_of_cupMap {m : ℕ} (hm : m ≤ 2 * n)
    {c : (cocycleSpace A (n + 1)) _⦋m + 1⦌ → M} (hc : coboundary c = 0)
    {b : (cocycleSpace A n ⊗ cocycleSpace (ULift.{u} R) 1 : SSet.{u}) _⦋m⦌ → M}
    (hb : coboundary b = pullCochain (cupMap R A n) c) : ∃ e, coboundary e = c :=
  exists_coboundary_eq_of_σ hm hc (b := pullCochain (cocycleSpace A n ◁ loopMap R) b)
    (by rw [coboundary_pullCochain, hb, ← pullCochain_comp, whiskerLeft_loopMap_cupMap])
    (by rw [← pullCochain_comp, ← pullCochain_comp, ι₀_whiskerLeft_loopMap])

end SSet.cocycleSpace
